module

public import ShallowSobolev.AtomicInterpolation
public import ShallowSobolev.NodeFlatness

/-! # The spectrum of the heavy-cell polynomial

Taking the R-th power adds R copies of the original difference spectrum.
The cardinality bound counts distinct lattice points. In particular its
exponent in the carrier frequency is independent of R.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus

namespace ShallowSobolev

private theorem polynomial_product {d : ℕ} (S T : Finset (Fin d → ℤ))
    (a b : (Fin d → ℤ) → ℂ) :
    ∃ c : (Fin d → ℤ) → ℂ, ∀ x, torusPolynomial ((S ×ˢ T).image (fun w ↦ w.1+w.2)) c x =
      torusPolynomial S a x*torusPolynomial T b x := by
  obtain ⟨c,hc⟩ := poly_spectrum (S ×ˢ T) (fun w ↦ w.1+w.2) (fun w ↦ a w.1*b w.2)
  refine ⟨c,fun x ↦ ?_⟩
  rw [hc,torusPolynomial_apply,torusPolynomial_apply,sum_product,Finset.sum_mul]
  apply sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply sum_congr rfl; intro j _
  rw [mFourier_add]; ring

private theorem absSize_add {d : ℕ} (i j : Fin d → ℤ) :
    (∑ r, ((i+j) r).natAbs) ≤ (∑ r, (i r).natAbs)+(∑ r, (j r).natAbs) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun r _ ↦ Int.natAbs_add_le ..

private theorem spectrum_card {d B : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : ∀ v ∈ S, (∑ r, (v r).natAbs)≤B) : S.card≤(2*B+1)^d := by
  classical
  let W : Finset ℤ := Icc (-(B:ℤ)) (B:ℤ)
  have hs : S ⊆ Fintype.piFinset (fun _ : Fin d ↦ W) := by
    intro v hv
    apply Fintype.mem_piFinset.mpr; intro i
    have h := (single_le_sum (fun (r : Fin d) _ ↦ Nat.zero_le (v r).natAbs) (mem_univ i)).trans (hS v hv)
    apply mem_Icc.mpr; omega
  have hW : W.card=2*B+1 := by simp [W,Int.card_Icc]; omega
  simpa only [Fintype.card_piFinset,hW,prod_const,card_univ,Fintype.card_fin] using card_le_card hs

theorem node_power_spectrum {d M N B : ℕ} (f : Fin M → Fin d → ℤ) (y : Fin N → UnitAddTorus (Fin d))
    (hM : 0<M) (hb : ∀ i j, (∑ r, ((f i-f j) r).natAbs)≤B) (R : ℕ) :
    ∃ (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ),
      (∀ x, torusPolynomial S a x=(nodePolynomial f y x:ℂ)^R) ∧
      (∀ v ∈ S, (∑ r, (v r).natAbs)≤R*B) ∧ S.card≤(2*(R*B)+1)^d ∧ ∀ v ∈ S, ‖a v‖≤1 := by
  classical
  let U := (univ : Finset (Fin M × Fin M)).image (fun w ↦ f w.1-f w.2)
  obtain ⟨b,hb'⟩ := node_spectrum f y
  have H (R : ℕ) : ∃ (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ),
      (∀ x, torusPolynomial S a x=(nodePolynomial f y x:ℂ)^R) ∧
      ∀ v ∈ S, (∑ r, (v r).natAbs)≤R*B := by
    induction R with
    | zero => exact ⟨{0},fun _ ↦ 1,by simp [torusPolynomial_apply,mFourier_zero],by simp⟩
    | succ R ih =>
      obtain ⟨S,a,he,hs⟩ := ih
      obtain ⟨c,hc⟩ := polynomial_product S U a b
      refine ⟨(S ×ˢ U).image (fun w ↦ w.1+w.2),c,fun x ↦ ?_,fun v hv ↦ ?_⟩
      · rw [hc,he,hb',pow_succ]
      · obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hv
        obtain ⟨hi,hj⟩ := mem_product.mp hij
        obtain ⟨⟨t,w⟩,_,rfl⟩ := mem_image.mp hj
        exact (absSize_add ..).trans ((Nat.add_le_add (hs _ hi) (hb t w)).trans_eq (Nat.succ_mul R B).symm)
  obtain ⟨S,a,he,hs⟩ := H R
  refine ⟨S,a,he,hs,spectrum_card hs,fun v hv ↦ ?_⟩
  let μ := torusMeasure d
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  have hsum : ∑ v ∈ S, ‖a v‖^2 ≤ 1 := by
    rw [← torusPolynomial_energy]
    apply le_trans _ (show (∫ _ : UnitAddTorus (Fin d), (1:ℝ) ∂μ)=1 by simp).le
    apply integral_mono (((torusPolynomial S a).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const 1)
    intro x
    have H := nodePolynomial_bounds f y hM x
    change ‖torusPolynomial S a x‖^2≤1
    simp only [he,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H.1]
    exact pow_le_one₀ (pow_nonneg H.1 _) (pow_le_one₀ H.1 H.2)
  have hv' := (single_le_sum (fun i _ ↦ sq_nonneg ‖a i‖) hv).trans hsum
  nlinarith [norm_nonneg (a v)]

end ShallowSobolev
