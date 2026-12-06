module

public import ShallowSobolev.GridDiagonal

/-! # Rank loss for the heavy cells at a fixed carrier

The indices used for the rank projection form a box of side proportional
to the carrier frequency. Grouping the heavy centers and integrating the
actual projection polynomials costs one inverse offset interval and h
inverse powers of the carrier per heavy cell.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus

namespace ShallowSobolev

def gridBoxIndex (d m : ℕ) : Fin ((m+1)^d) ≃ (Fin d → Fin (m+1)) :=
  Fintype.equivOfCardEq (by simp)

def gridBoxFrequency (d m : ℕ) (j : Fin ((m+1)^d)) (i : Fin d) : ℤ := (gridBoxIndex d m j i).val

theorem gridBoxFrequency_injective (d m : ℕ) : Function.Injective (gridBoxFrequency d m) := by
  intro i j hij; apply (gridBoxIndex d m).injective
  funext r; apply Fin.ext
  have h : ((gridBoxIndex d m i r).val:ℤ)=(gridBoxIndex d m j r).val := congrFun hij r
  exact_mod_cast h

theorem gridBoxFrequency_width (d m : ℕ) (i j : Fin ((m+1)^d)) :
    (∑ r, ((gridBoxFrequency d m i-gridBoxFrequency d m j) r).natAbs)≤d*m := by
  calc
    _ ≤ ∑ _ : Fin d, m := by
      apply sum_le_sum; intro r _
      have hi := (gridBoxIndex d m i r).isLt
      have hj := (gridBoxIndex d m j r).isLt
      change ((↑(gridBoxIndex d m i r).val:ℤ)-↑(gridBoxIndex d m j r).val).natAbs≤m
      omega
    _ = _ := by simp

theorem gridBoxFrequency_length (d m : ℕ) (i : Fin ((m+1)^d)) :
    ‖latticePoint 1 (gridBoxFrequency d m i)‖≤d*m := by
  let x := latticePoint 1 (gridBoxFrequency d m i)
  have hs : ‖x‖^2≤(d:ℝ)*(m:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply le_trans (sum_le_sum (g := fun _ ↦ (m:ℝ)^2) ?_) (by simp)
    intro r _
    have hl := Nat.lt_succ_iff.mp (gridBoxIndex d m i r).isLt
    change (((gridBoxIndex d m i r).val:ℝ)/1)^2≤(m:ℝ)^2
    rw [div_one]; gcongr
  change ‖x‖≤_
  have h : (d:ℝ)≤(d:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by norm_num) d : d≤d^2)
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ))
  nlinarith [norm_nonneg x,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) m)]

def gridCenter {h K V : ℕ} (C : GridCell h K V) : UnitAddTorus (Fin (h+1)) :=
  angleOffset (fun i ↦ (offsetCenter (C.1 i):UnitAddCircle)) (offsetCenter C.2)

def heavyCells {h K V : ℕ} [NeZero K] [NeZero V] (N : GridCell h K V → ℕ) (t : ℝ) :
    Finset (GridCell h K V) := univ.filter (fun C ↦ t < (N C:ℝ))

def heavyGroup {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q))) (z : ZMod Q) :=
  H.filter (fun C ↦ gridClass D Q C.2=z)

def groupCenters {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (H : Finset (GridCell h K (D*Q))) (z : ZMod Q) (j : Fin (heavyGroup H z).card) : UnitAddTorus (Fin (h+1)) :=
  gridCenter (((heavyGroup H z).equivFin.symm j).val)

def gridMask {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (m R : ℕ)
    (H : Finset (GridCell h K (D*Q))) (z : ZMod Q) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  nodePolynomial (gridBoxFrequency (h+1) m) (groupCenters H z) x^R

theorem heavyGroup_count {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q))) :
    ∑ z : ZMod Q, (heavyGroup H z).card=H.card := by
  simp only [heavyGroup,card_filter]; rw [sum_comm]; simp

theorem gridMask_bounds {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (m R : ℕ)
    (H : Finset (GridCell h K (D*Q))) (z : ZMod Q) (x : UnitAddTorus (Fin (h+1))) :
    0≤gridMask m R H z x ∧ gridMask m R H z x≤1 := by
  have hb := nodePolynomial_bounds (gridBoxFrequency (h+1) m) (groupCenters H z) (by positivity) x
  exact ⟨pow_nonneg hb.1 _,pow_le_one₀ hb.1 hb.2⟩

theorem gridMask_center {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (m R : ℕ) (hR : 0<R)
    (H : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (hC : C∈H) :
    gridMask m R H (gridClass D Q C.2) (gridCenter C)=0 := by
  let z := gridClass D Q C.2
  have hc : C∈heavyGroup H z := mem_filter.mpr ⟨hC,rfl⟩
  let j := (heavyGroup H z).equivFin ⟨C,hc⟩
  have he : groupCenters H z j=gridCenter C := by simp only [j,groupCenters,Equiv.symm_apply_apply]
  change nodePolynomial _ (groupCenters H z) _^R=0
  rw [← he,nodePolynomial_vanishes,zero_pow hR.ne']

def boxDenominator (d R : ℕ) := 100*d*(R+1)

theorem box_resolution {h q D R : ℕ} (hq : 0<q) (hD : 4*q≤D) :
    let A := boxDenominator (h+1) R
    let m := q/A
    R*((h+1)*m)<D ∧ q≤A*(m+1) ∧ 50*(R*((h+1)*m))≤q := by
  let A := boxDenominator (h+1) R
  let m := q/A
  have hA : 0<A := by dsimp [A,boxDenominator]; positivity
  have hh : 50*(R*((h+1)*m)) ≤ q := by
    apply le_trans _ (Nat.mul_div_le q A)
    change 50*(R*((h+1)*m))≤A*m
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right; dsimp [A,boxDenominator]; nlinarith
  change R*((h+1)*m)<D ∧ q≤A*(m+1) ∧ _
  exact ⟨by omega,(Nat.lt_mul_div_succ q hA).le,hh⟩

/-- The diagonal rank loss, summed over all groups at one frequency.
Its constant depends only on h and R. -/
theorem heavy_grid_diagonal {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (hQ : 3≤Q)
    (q R : ℕ) (hq : 0<q) (hd : 4*q≤D) (hd' : D≤8*q) (H : Finset (GridCell h K (D*Q))) :
    let A := boxDenominator (h+1) R
    let m := q/A
    (∑ z : ZMod Q, ∫ x, groupedWindow D Q z (x (Fin.last h))*(1-gridMask m R H z x) ∂torusMeasure (h+1)) ≤
      (8*R*(A:ℝ)^(h+1))*H.card/(((D*Q:ℕ):ℝ)*(q:ℝ)^h) := by
  let A := boxDenominator (h+1) R
  let m := q/A
  let M := (m+1)^(h+1)
  have hm : 0<M := by dsimp [M]; positivity
  obtain ⟨hr,hqA,_⟩ := box_resolution (R := R) hq hd
  have hg (z : ZMod Q) := heavy_group_rank hQ z (gridBoxFrequency (h+1) m)
    (gridBoxFrequency_injective ..) (groupCenters H z) hm (gridBoxFrequency_width (h+1) m) R hr
  calc
    _ ≤ ∑ z : ZMod Q, (Q:ℝ)⁻¹*((R:ℝ)*((heavyGroup H z).card:ℝ)/M) := by
      apply sum_le_sum; intro z _
      apply (hg z).trans_eq; ring
    _ = (Q:ℝ)⁻¹*((R:ℝ)*H.card/M) := by
      rw [← mul_sum,← sum_div,← mul_sum,← Nat.cast_sum,heavyGroup_count]
    _ ≤ _ := by
      have hQ' : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
      have hD' : (0:ℝ)<D := by exact_mod_cast NeZero.pos D
      have hq' : (0:ℝ)<q := by exact_mod_cast hq
      have hM' : (0:ℝ)<M := by exact_mod_cast hm
      have hp : (q:ℝ)^(h+1)≤(A:ℝ)^(h+1)*M := by
        have H := Nat.pow_le_pow_left hqA (h+1)
        rw [mul_pow] at H
        exact_mod_cast H
      have hd'' : (D:ℝ)≤8*q := by exact_mod_cast hd'
      have hc : (D:ℝ)*(q:ℝ)^h ≤ 8*((A:ℝ)^(h+1)*M) := by
        apply (mul_le_mul_of_nonneg_right hd'' (by positivity : 0≤(q:ℝ)^h)).trans
        rw [mul_assoc,← pow_succ']; exact mul_le_mul_of_nonneg_left hp (by norm_num)
      push_cast
      rw [le_div_iff₀ (by positivity)]
      field_simp [hQ'.ne',hM'.ne']
      nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0≤(R:ℝ)*H.card)]

end ShallowSobolev
