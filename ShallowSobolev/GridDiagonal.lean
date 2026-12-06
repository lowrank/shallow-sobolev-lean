module

public import ShallowSobolev.GridSpectrum
public import ShallowSobolev.GridFourier
import Mathlib.MeasureTheory.Integral.Pi

/-! # Averaging the heavy-cell correction on the diagonal

The grouped window sees only the constant offset coefficient of a
polynomial of offset degree less than the group spacing. This gives
the factor D/V in the integrated rank deficit.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus

namespace ShallowSobolev

private theorem window_integral_mode {D Q : ℕ} [NeZero D] [NeZero Q] (hQ : 3≤Q)
    (z : ZMod Q) (m : ℤ) (hm : m.natAbs<D) :
    (∫ y, (groupedWindow D Q z y:ℂ)*fourier m y ∂AddCircle.haarAddCircle) =
      (Q:ℂ)⁻¹*∫ y : UnitAddCircle, fourier m y ∂AddCircle.haarAddCircle := by
  by_cases h : m=0
  · subst m
    simp only [fourier_zero,mul_one,integral_const,probReal_univ,one_smul,
      integral_complex_ofReal,groupedWindow_mean D Q hQ,Complex.ofReal_inv,Complex.ofReal_natCast]
  · have hn : ¬(D:ℤ) ∣ -m := by
      rw [Int.dvd_neg]
      intro hd
      have := Int.natAbs_le_of_dvd_ne_zero hd h
      simpa using (not_le_of_gt hm this)
    have hzero := groupedWindow_fourier_zero D Q z hn
    have hmean : (∫ y : UnitAddCircle, fourier m y ∂AddCircle.haarAddCircle)=0 := by
      have H := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) 0 m
      simpa only [fourierLp,ContinuousMap.inner_toLp,fourier_zero,ContinuousMap.one_apply,map_one,
        mul_one,ite_eq_right (Ne.symm h)] using H
    rw [hmean,mul_zero]
    simpa only [fourierCoeff,neg_neg,smul_eq_mul,mul_comm] using hzero

private theorem weighted_mode {h D Q : ℕ} [NeZero D] [NeZero Q] (hQ : 3≤Q) (z : ZMod Q)
    (v : Fin (h+1) → ℤ) (hv : (v (Fin.last h)).natAbs<D) :
    (∫ x, (groupedWindow D Q z (x (Fin.last h)):ℂ)*mFourier v x ∂torusMeasure (h+1))=
      (Q:ℂ)⁻¹*∫ x, mFourier v x ∂torusMeasure (h+1) := by
  classical
  let W (i : Fin (h+1)) (t : UnitAddCircle) : ℂ := if i=Fin.last h then groupedWindow D Q z t else 1
  let χ (i : Fin (h+1)) (t : UnitAddCircle) : ℂ := fourier (v i) t
  have he (x : UnitAddTorus (Fin (h+1))) : (groupedWindow D Q z (x (Fin.last h)):ℂ)*mFourier v x =
      ∏ i, W i (x i)*χ i (x i) := by
    rw [prod_mul_distrib]
    simp only [W,Fin.prod_univ_castSucc,Fin.castSucc_ne_last,ite_false,ite_true,
      prod_const_one,one_mul]
    congr 1
    exact Fin.prod_univ_castSucc _
  simp only [he]
  rw [torusMeasure,integral_fintype_prod_eq_prod (fun i t ↦ W i t*χ i t)]
  change _ = (Q:ℂ)⁻¹*(∫ x, ∏ i, χ i (x i) ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle))
  rw [integral_fintype_prod_eq_prod χ,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp only [W,Fin.castSucc_ne_last,ite_false,ite_true,one_mul,χ]
  rw [window_integral_mode hQ z _ hv]; ring

theorem grouped_polynomial_mean {h D Q : ℕ} [NeZero D] [NeZero Q] (hQ : 3≤Q) (z : ZMod Q)
    (S : Finset (Fin (h+1) → ℤ)) (a : (Fin (h+1) → ℤ) → ℂ) (hs : ∀ v ∈ S, (v (Fin.last h)).natAbs<D) :
    (∫ x, (groupedWindow D Q z (x (Fin.last h)):ℂ)*torusPolynomial S a x ∂torusMeasure (h+1)) =
      (Q:ℂ)⁻¹*∫ x, torusPolynomial S a x ∂torusMeasure (h+1) := by
  let μ := torusMeasure (h+1)
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let w (x : UnitAddTorus (Fin (h+1))) : ℂ := groupedWindow D Q z (x (Fin.last h))
  have hw : Continuous w := Complex.continuous_ofReal.comp ((groupedWindow D Q z).continuous.comp (continuous_apply _))
  let χ := fun (v : Fin (h+1) → ℤ) ↦ mFourier v
  have hf (v) : Integrable (fun x ↦ a v*χ v x) μ :=
    (continuous_const.mul (χ v).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (v) : Integrable (fun x ↦ a v*(w x*χ v x)) μ :=
    (continuous_const.mul (hw.mul (χ v).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [torusPolynomial_apply,Finset.mul_sum,mul_left_comm (↑(groupedWindow D Q z _) : ℂ) (a _)]
  rw [integral_finsetSum _ (fun v _ ↦ hg v),integral_finsetSum _ (fun v _ ↦ hf v),Finset.mul_sum]
  apply sum_congr rfl; intro v hv
  rw [integral_const_mul,integral_const_mul,weighted_mode hQ z v (hs v hv)]; ring

/-- The mean rank loss of the actual powered projection, including the
factor from the periodic group. The bound is uniform over repeated centers. -/
theorem heavy_group_rank {h M N B D Q : ℕ} [NeZero D] [NeZero Q] (hQ : 3≤Q)
    (z : ZMod Q) (f : Fin M → Fin (h+1) → ℤ) (hf : Function.Injective f) (y : Fin N → UnitAddTorus (Fin (h+1)))
    (hM : 0<M) (hb : ∀ i j, (∑ r, ((f i-f j) r).natAbs)≤B) (R : ℕ) (hr : R*B<D) :
    (∫ x, groupedWindow D Q z (x (Fin.last h))*(1-nodePolynomial f y x^R) ∂torusMeasure (h+1))
      ≤ (Q:ℝ)⁻¹*(R*((N:ℝ)/M)) := by
  obtain ⟨S,a,he,hs,_,_⟩ := node_power_spectrum f y hM hb R
  have hw := grouped_polynomial_mean hQ z S a (fun v hv ↦
    (single_le_sum (fun (r : Fin (h+1)) _ ↦ Nat.zero_le (v r).natAbs) (mem_univ (Fin.last h))).trans_lt ((hs v hv).trans_lt hr))
  let μ := torusMeasure (h+1)
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let W (x : UnitAddTorus (Fin (h+1))) := groupedWindow D Q z (x (Fin.last h))
  let P (x : UnitAddTorus (Fin (h+1))) := nodePolynomial f y x^R
  have hw' : (∫ x, W x*P x ∂μ)=(Q:ℝ)⁻¹*∫ x, P x ∂μ := by
    apply Complex.ofReal_injective
    simp only [he,← Complex.ofReal_pow,← Complex.ofReal_mul,integral_complex_ofReal,
      ← Complex.ofReal_natCast,← Complex.ofReal_inv] at hw
    simpa only [Complex.ofReal_mul] using hw
  have h1 : (∫ x, W x ∂μ)=(Q:ℝ)⁻¹*(∫ _ : UnitAddTorus (Fin (h+1)), (1:ℝ) ∂μ) := by
    have H := weighted_mode (h := h) (D := D) hQ z 0 (by simpa using NeZero.pos D)
    simp only [mFourier_zero,ContinuousMap.one_apply,mul_one,integral_complex_ofReal,
      integral_const,probReal_univ,one_smul,← Complex.ofReal_natCast,← Complex.ofReal_inv] at H
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using Complex.ofReal_injective H
  have hcW : Continuous W := (groupedWindow D Q z).continuous.comp (continuous_apply _)
  have hcP : Continuous P := (nodePolynomial_continuous f y).pow R
  change (∫ x, W x*(1-P x) ∂μ)≤_
  simp only [mul_sub,mul_one]
  rw [integral_sub (μ := μ) (f := W) (g := fun x ↦ W x*P x) (hcW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hcW.mul hcP).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),h1,hw',← mul_sub,
    ← integral_sub (μ := μ) (f := fun _ ↦ (1:ℝ)) (g := P) (integrable_const _) (hcP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact mul_le_mul_of_nonneg_left (nodePolynomial_power_deficit f hf y hM R) (by positivity)

end ShallowSobolev
