module

public import ShallowSobolev.BandPairing
public import ShallowSobolev.AveragedComparison

/-! # The signed response after summing all carrier bands -/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

/-- The larger frequencies in a column have geometrically summable weights.
The leakage at the smaller frequencies can be summed using their number. -/
theorem carrier_table_lower (I : Finset ℕ) (γ e loss : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    {r D U : ℝ} (hr : 2≤r) (hγ : ∀ i∈I, 1≤γ i)
    (hsep : ∀ i∈I, ∀ j∈I, i < j → r*γ i≤γ j) (he : ∀ j∈I, 0≤e j) (hU : 0≤U)
    (hdiag : ∀ j∈I, D-loss j-e j≤a j j)
    (hlo : ∀ i∈I, ∀ j∈I, i < j → (-e j) ≤a i j) (hhi : ∀ i∈I, ∀ j∈I, j < i → (-U) ≤a i j) :
    (I.card:ℝ)*D-(∑ j∈I, loss j)-(I.card:ℝ)*(∑ j∈I, γ j*e j)-(I.card:ℝ)*(2*U/r)≤
      ∑ j∈I, γ j*∑ i∈I, (γ i)⁻¹*a i j := by
  classical
  have hp (i) (hi : i∈I) := zero_lt_one.trans_le (hγ i hi)
  have hrp : 0<r := by linarith
  have hiw (i) (hi : i∈I) : (γ i)⁻¹≤1 := inv_le_one_of_one_le₀ (hγ i hi)
  have col (j) (hj : j∈I) : D-loss j-(I.card:ℝ)*(γ j*e j)-2*U/r≤γ j*∑ i∈I, (γ i)⁻¹*a i j := by
    let S := I.filter (fun i ↦ j < i)
    have hmem {i : ℕ} (hi : i∈S) : i∈I ∧ j < i := mem_filter.mp hi
    have H : (∑ i∈S, (γ i)⁻¹)≤2*(r*γ j)⁻¹ := by
      apply geometric_sum_le (ι := OrderDual ℕ) _ _ (inv_nonneg.mpr (mul_nonneg hrp.le (hp j hj).le))
      · intro i hi
        exact inv_anti₀ (mul_pos hrp (hp j hj)) (hsep j hj i (hmem hi).1 (hmem hi).2)
      · intro u hu v hv hvu
        have hu' := (hmem hu).1
        have hv' := (hmem hv).1
        rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (hp u hu') (hp v hv'),one_mul]
        exact (mul_le_mul_of_nonneg_right hr (hp v hv').le).trans (hsep v hv' u hu' hvu)
    have htail : (∑ i∈I, if j < i then (γ j*(γ i)⁻¹)*U else 0)≤2*U/r := by
      rw [← sum_filter,← sum_mul,← mul_sum]
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (hp j hj).le) hU).trans_eq
      field_simp [(hp j hj).ne',hrp.ne']
    have hpoint (i) (hi : i∈I) :
        (if i=j then D-loss j else 0)-γ j*e j-(if j < i then γ j*(γ i)⁻¹*U else 0)≤γ j*((γ i)⁻¹*a i j) := by
      rcases lt_trichotomy i j with hij|rfl|hij
      · rw [ite_eq_right hij.ne,ite_eq_right hij.not_gt,sub_zero,zero_sub,← mul_neg]
        apply mul_le_mul_of_nonneg_left _ (hp j hj).le
        calc
          -e j ≤ (γ i)⁻¹*(-e j) := by nlinarith [mul_le_mul_of_nonneg_right (hiw i hi) (he j hj)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hlo i hi j hj hij) (inv_pos.mpr (hp i hi)).le
      · rw [ite_eq_left rfl,ite_eq_right (lt_irrefl _),sub_zero,← mul_assoc,mul_inv_cancel₀ (hp i hi).ne',one_mul]
        linarith [hdiag i hi,mul_le_mul_of_nonneg_right (hγ i hi) (he i hi)]
      · rw [ite_eq_right hij.ne',ite_eq_left hij,zero_sub]
        have hh := mul_le_mul_of_nonneg_left (hhi i hi j hj hij) (mul_nonneg (hp j hj).le (inv_pos.mpr (hp i hi)).le)
        nlinarith [mul_nonneg (hp j hj).le (he j hj)]
    have ht := sum_le_sum hpoint
    simp only [sum_sub_distrib,sum_ite_eq',ite_eq_left hj,sum_const,nsmul_eq_mul,← mul_sum] at ht
    linarith
  have H := sum_le_sum col
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] using H

theorem frozen_family_response {h K V : ℕ} [NeZero K] [NeZero V] (k R t : ℕ) (I : Finset ℕ)
    (q : ℕ → ℕ) (G : ∀ j, OffsetGrouping V (q j)) (F : ℕ → Finset (GridCell h K V))
    (κ : GridCell h K V → ℝ → ℝ) (W : GridCell h K V → C(UnitAddCircle,ℂ))
    (hW : ∀ C y, W C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ)) {A : ℝ} (hA : 0≤A)
    (hs : ∀ C, tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1)
    (hb : ∀ C u, |κ C u|≤A) (ζ : Space h) {r H c : ℝ} (hr : 2≤r) (hc : 0≤c) (Y : ℕ → ℝ) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    let γ := fun j ↦ (q j:ℝ)^β
    let D := diagonalMass h L
    let E := carrierSize h
    let rank := E*(8*R*(boxDenominator (h+1) R:ℝ)^(h+1))
    (∀ j∈I, 2*L+1<q j ∧ q j%2=(k+1)%2 ∧ (q j+4*L+2:ℕ)≤H ∧ 1≤γ j) →
    (∀ i∈I, ∀ j∈I, i < j → 50*(q i+4*L+2)<49*q j ∧ r*γ i≤γ j) →
    (∀ j∈I, 0≤Y j ∧ ∀ T, (∀ v∈T, |(v (Fin.last h):ℝ)|≤H) → weightedSpectrum T t ((G j).correction (F j) R W ζ)≤Y j) →
    (c*(Real.sqrt I.card)⁻¹)*((I.card:ℝ)*D-rank*(∑ j∈I, ((F j).card:ℝ)/((V:ℝ)*(q j:ℝ)^h))-
      (I.card:ℝ)*(E*∑ j∈I, γ j*Y j)-(I.card:ℝ)*(2*(E*(1+2*A))/r)) ≤
      radialMap k I q c (signedReal k (frozenFamily I q G F R γ W ζ)) := by
  intro L β γ D E rank hq hsep hY
  let M j := (G j).main (F j) R ζ
  let Z j := (G j).correction (F j) R W ζ
  let f (i j : ℕ) := carrierMap h k L (q i) (signedReal k (M j-Z j))
  let loss j := rank*(((F j).card:ℝ)/((V:ℝ)*(q j:ℝ)^h))
  have hsize : 0≤E := (carrierSize_pos h).le
  have hlow (i) (hi : i∈I) (j) (hj : j∈I) := low_carrier_response k L (q i) t (Z j) (hq i hi).2.2.1 (hY j hj).2
  have hrow (i j) : f i j=carrierMap h k L (q i) (signedReal k (M j))-carrierMap h k L (q i) (signedReal k (Z j)) := by simp only [f,map_sub]
  have HT := carrier_table_lower I γ (fun j ↦ E*Y j) loss f hr (fun i hi ↦ (hq i hi).2.2.2)
    (fun i hi j hj hij ↦ (hsep i hi j hj hij).2) (fun j hj ↦ mul_nonneg hsize (hY j hj).1)
    (show 0≤E*(1+2*A) by positivity) (D := D) (fun j hj ↦ by
      have hd := (G j).masked_diagonal (F j) k R (hq j hj).2.1 (hq j hj).1 ζ
      have hh : |carrierMap h k L (q j) (signedReal k (M j))-D|≤loss j :=
        hd.trans_eq (by dsimp only [loss,rank,E]; ring)
      rw [hrow]
      linarith [(abs_le.mp hh).1,(abs_le.mp (hlow j hj j hj)).2]) (fun i hi j hj hij ↦ by
      rw [hrow,(G j).main_before (F j) k L (q i) R (by have := (hq j hj).1; omega) (hsep i hi j hj hij).1 ζ,zero_sub]
      linarith [(abs_le.mp (hlow i hi j hj)).2]) (fun i _ j _ _ ↦ (abs_le.mp ((G j).band_response_bound (F j) k L (q i) R κ W hW hA hs hb ζ)).1)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left HT (mul_nonneg hc (inv_nonneg.mpr (Real.sqrt_nonneg (I.card:ℝ))))).trans_eq ?_)
  · have hloss : (∑ j∈I, loss j)=rank*(∑ j∈I, ((F j).card:ℝ)/((V:ℝ)*(q j:ℝ)^h)) := by rw [mul_sum]
    have hem : (∑ j∈I, γ j*(E*Y j))=E*∑ j∈I, γ j*Y j := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    rw [hloss,hem]
  · have hx (X : C(UnitAddTorus (Fin (h+1)),ℝ)) : radialMap k I q c X=(c*(Real.sqrt I.card)⁻¹)*∑ i∈I, (γ i)⁻¹*carrierMap h k L (q i) X := by
      simp only [radialMap,_root_.smul_apply,_root_.sum_apply,smul_eq_mul]; rfl
    rw [hx]; congr 1
    simp only [frozenFamily,map_sum,map_smul,smul_eq_mul,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    dsimp only [f,M,Z,L,γ,β]; ring

end ShallowSobolev
