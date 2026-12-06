module

public import ShallowSobolev.ModulatedTest
public import ShallowSobolev.Radon

/-! # The lower bound from one carrier on a frequency box

A single normalized carrier is chosen before the network. Subtracting the
modulated spatial test for the polynomial deficit cancels the values at all
the nodes, at a cost controlled by the squared deficit on the torus.
-/

@[expose] public noncomputable section

open MeasureTheory UnitAddTorus Finset
open scoped ENNReal Real InnerProductSpace

namespace ShallowSobolev

private theorem box_frequencies (d m : ℕ) :
    ∃ freq : Fin (m^d) → Fin d → ℤ, Function.Injective freq ∧
      ∀ i j, (∑ r, ((freq i - freq j) r).natAbs) ≤ d*m := by
  let e : Fin (m^d) ≃ (Fin d → Fin m) := Fintype.equivOfCardEq (by simp)
  let freq (i : Fin (m^d)) (r : Fin d) : ℤ := (e i r).val
  refine ⟨freq, fun i j he ↦ e.injective (funext fun r ↦ Fin.ext ?_), fun i j ↦ ?_⟩
  · have hx : ((e i r).val:ℤ) = (e j r).val := congrFun he r
    exact_mod_cast hx
  · calc
      _ ≤ ∑ _r : Fin d, m := by
        apply sum_le_sum
        intro r _
        change ((↑(e i r).val : ℤ) - (e j r).val).natAbs ≤ m
        have hi := (e i r).isLt
        have hj := (e j r).isLt
        omega
      _ = _ := by simp

private theorem deficit_spectrum {d M B : ℕ} (freq : Fin M → Fin d → ℤ)
    (hbox : ∀ i j, (∑ r, ((freq i - freq j) r).natAbs) ≤ B)
    (V : C(UnitAddTorus (Fin d),ℝ)) (hV : HasDifferenceSpectrum freq V) :
    ∃ (n : Option (Fin M × Fin M) → Fin d → ℤ) (c : Option (Fin M × Fin M) → ℂ),
      (∀ x, (((1 - V) x:ℝ):ℂ) = ∑ j, c j * mFourier (n j) x) ∧
      ∀ j, (∑ r, (n j r).natAbs) ≤ B := by
  obtain ⟨a,ha⟩ := hV
  let n (j : Option (Fin M × Fin M)) : Fin d → ℤ := j.elim 0 (fun ij ↦ freq ij.1 - freq ij.2)
  let c (j : Option (Fin M × Fin M)) : ℂ := j.elim 1 (fun ij ↦ -a ij.1 ij.2)
  refine ⟨n,c,fun x ↦ ?_, fun j ↦ ?_⟩
  · simp [n,c,Fintype.sum_option,Fintype.sum_prod_type, ha, sub_eq_add_neg, mFourier_zero]
  · cases j with
    | none => simp [n]
    | some ij => exact hbox ij.1 ij.2

/-- The carrier and all spatial corrections in the one-frequency argument
exist on the actual unit ball, with uniform constants. -/
theorem oneFrequencyLift (h k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    OneFrequencyLift (h+1) k s := by
  classical
  let p := k+1
  let M := 2*p+h
  let t := (M:ℝ)/2
  obtain ⟨N,hN⟩ := exists_nat_ge (s+(M:ℝ))
  let L := M+N+1
  have hpL : p ≤ L := by dsimp [L,M]; omega
  have hML : M ≤ L := by dsimp [L]; omega
  have hNL : N ≤ L := by dsimp [L]; omega
  have hNr : 2*s+M ≤ 2*(N:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hNM : M ≤ 2*N := by
    exact_mod_cast (show (M:ℝ) ≤ ↑(2*N) by push_cast; linarith)
  have hwin : (h:ℝ)/2+(k+1:ℕ) < L+1/2 := by
    dsimp only [L,M,p]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) h,Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨A,B,hA,hB,Hbase⟩ := singleFrequencyCarrier hk hs hwin hML hNL hNr
  obtain ⟨C,hC,Htest⟩ := modulated_spatial_test h k L N hk hwin hpL hNL hNM
  let K := 2*((h+1)+2*L+4)+p
  have hK : 0 < K := by dsimp [K]; omega
  have ht : (k:ℝ) + (↑(h+1:ℕ)+1)/2 = t := by dsimp [t,M,p]; push_cast; ring
  unfold OneFrequencyLift
  dsimp only
  rw [ht]
  refine ⟨A,B,C,(K:ℝ),hA,hB,hC,by exact_mod_cast hK, fun m hm ↦ ?_⟩
  let q := 2*((h+1)*m+2*L+4)+p
  have hq : 2*L+4 ≤ q := by dsimp [q]; omega
  have hpar : (q+p)%2=0 := by dsimp [q]; omega
  have hqpos : 0 < q := by omega
  have hqK : q ≤ K*m := by
    have hc := Nat.mul_le_mul_left (2*(2*L+4)+p) hm
    dsimp [q,K]; nlinarith
  obtain ⟨freq,hinj,hbox⟩ := box_frequencies (h+1) m
  obtain ⟨Z,F,hext,hlo,hSob,hpoly,hridge⟩ := Hbase q hq hpar
  let D := C(UnitAddTorus (Fin (h+1)), ℝ)
  let R (V : D) (Y : Target (h+1)) : Prop :=
    ‖Y‖ ≤ C * (q:ℝ)^t * Real.sqrt (∫ x, (1-V x)^2 ∂torusMeasure (h+1)) ∧
    (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, Y⟫_ℝ = 0) ∧
    ∀ (u : UnitNormal h) (b : ℝ), |b| ≤ 1 → ⟪ridgeProfile k u b, Y⟫_ℝ =
      lastAngularWindow u * ((-1:ℝ)^(k+1) * k.factorial * offsetCarrier L q b) *
      orbitAverage ((1-V : D) : _ → ℝ) (nodeAngles u.val b)
  have hR (V : D) (hV : HasDifferenceSpectrum freq V) : ∃ Y, R V Y := by
    obtain ⟨n,c,he,hdegree⟩ := deficit_spectrum freq hbox V hV
    exact Htest q hqpos hpar n c (1-V) he (fun j ↦ by have := hdegree j; dsimp [q]; omega)
  let Y (V : D) := if he : HasDifferenceSpectrum freq V then (hR V he).choose else 0
  let lift (V : D) := Z-Y V
  have hY (V : D) (he : HasDifferenceSpectrum freq V) : R V (Y V) := by
    simpa only [Y,dite_eq_left he] using (hR V he).choose_spec
  have hYone : Y 1 = 0 := by
    by_cases he : HasDifferenceSpectrum freq 1
    · have hb := (hY 1 he).1
      change ‖Y 1‖ ≤ C * (q:ℝ)^t * Real.sqrt (∫ _x : UnitAddTorus (Fin (h+1)), ((1:ℝ)-1)^2 ∂torusMeasure (h+1)) at hb
      simpa using hb
    · simp [Y,he]
  have hlone : lift 1 = Z := by simp [lift,hYone]
  refine ⟨q,freq,lift,F,hqpos,by exact_mod_cast hqK,hinj,hlone.symm ▸ hext, ?_, ?_, ?_, ?_, ?_⟩
  · exact hSob
  · rwa [hlone]
  · intro V he
    simpa only [hlone,lift,sub_sub_cancel] using (hY V he).1
  · intro V he w b
    exact (inner_sub_right ..).trans (by rw [hpoly, (hY V he).2.1, sub_zero])
  · intro V he w b hw hb hn
    let u : UnitNormal h := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
    have hzero := orbitAverage_zero_of_nodes w b V hn
    have hdef : orbitAverage ((1-V : D) : _ → ℝ) (nodeAngles w b) = 1 := by
      change orbitAverage ((fun _ ↦ (1:ℝ)) - (V : _ → ℝ)) _ = 1
      rw [orbitAverage_sub, orbitAverage_one, hzero, sub_zero]
    change ⟪ridgeProfile k u b,Z-Y V⟫_ℝ = 0
    rw [inner_sub_right, hridge u, (hY V he).2.2 u b hb.le, hdef, mul_one, sub_self]

end ShallowSobolev
