module

public import ShallowSobolev.CarrierFunctional
public import ShallowSobolev.ConeSummability
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The critical target functional on a full test spectrum

Only the two offset windows around a given carrier can contribute.
The carrier is bounded in the Haar L² norm, so the finite Fourier sums
give the same support restriction for every continuous test.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus Filter
open scoped Real Topology ENNReal

namespace ShallowSobolev

private theorem carrier_integrable {h : ℕ} (k L r : ℕ) (v : C(UnitAddTorus (Fin (h+1)),ℝ)) :
    Integrable (fun t : criticalParameters h ↦ lastAngularWindow t.1*offsetCarrier (2*L) r t.2*
      signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2)) (criticalParameterMeasure h) := by
  have hl : Continuous (lastAngularWindow (h := h)) := ((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2
  exact parameter_integrable (((hl.comp continuous_fst).mul ((offsetCarrier_continuous ..).comp continuous_snd)).mul
    ((signedOrbitAverage_continuous v.continuous).comp (continuous_parameter_angles h)))

def carrierMap (h k L r : ℕ) : C(UnitAddTorus (Fin (h+1)),ℝ) →L[ℝ] ℝ :=
  let f : C(UnitAddTorus (Fin (h+1)),ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun v ↦ carrierFunctional k L r v
    map_add' := by
      intro u v; unfold carrierFunctional
      rw [← mul_add,← integral_add (carrier_integrable k L r u) (carrier_integrable k L r v)]
      congr 1; apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
      simp only [signedOrbitAverage,ContinuousMap.add_apply,smul_add,sum_add_distrib,mul_add]
    map_smul' := by
      intro c v; unfold carrierFunctional
      simp only [RingHom.id_apply,smul_eq_mul]
      rw [mul_left_comm c]
      congr 1; rw [← integral_const_mul]; apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
      simp only [signedOrbitAverage,ContinuousMap.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ c (v _),← mul_sum]; ring }
  f.mkContinuous ((2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)) (by
    intro v
    have H := carrierFunctional_abs_le k L r (v : UnitAddTorus (Fin (h+1)) → ℝ) v.continuous
    change |carrierFunctional k L r v|≤_
    apply H.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
    have hi (x : UnitAddTorus (Fin (h+1))) : |v x|≤‖v‖ := v.norm_coe_le_norm x
    simpa only [integral_const,probReal_univ,one_smul] using (integral_mono
      (v.continuous.abs.integrable_of_hasCompactSupport (μ := torusMeasure (h+1)) (HasCompactSupport.of_compactSpace _))
      (integrable_const _) hi))

attribute [local instance] normalizedCircle normalizedCircleProbability

def realPart {d : ℕ} : C(UnitAddTorus (Fin d),ℂ) →L[ℝ] C(UnitAddTorus (Fin d),ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ _ Complex.reCLM

private theorem carrier_l2_limit {h : ℕ} (k L r : ℕ) (U : C(UnitAddTorus (Fin (h+1)),ℂ)) :
    Tendsto (fun S ↦ (carrierMap h k L r) (realPolynomial S (mFourierCoeff U))) atTop
      (𝓝 ((carrierMap h k L r) (realPart U))) := by
  let P (S : Finset (Fin (h+1) → ℤ)) := torusPolynomial S (mFourierCoeff U)
  let H := carrierMap h k L r
  let E := (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)
  let μ := torusMeasure (h+1)
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let T := ContinuousMap.toLp (α := UnitAddTorus (Fin (h+1))) (E := ℂ) 2 μ ℂ
  have hT : Tendsto (fun S ↦ T (P S)) atTop (𝓝 (T U)) := by
    have HH := hasSum_mFourier_series_L2 (U.toLp 2 volume ℂ)
    simp only [mFourierCoeff_toLp] at HH
    change Tendsto (fun S ↦ T (∑ i∈S, mFourierCoeff U i • mFourier i)) _ _
    simp only [map_sum,map_smul]; exact HH
  have H₀ (W : C(UnitAddTorus (Fin (h+1)),ℂ)) : |H (realPart W)|≤E*‖T W‖ := by
    apply (carrierFunctional_abs_le k L r (realPart W) (realPart W).continuous).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hi := integral_mono (μ := μ) (((realPart W).continuous.abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (W.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun x ↦ Complex.abs_re_le_norm (W x))
    apply hi.trans
    rw [integral_norm_eq_lintegral_enorm W.continuous.aestronglyMeasurable,← eLpNorm_one_eq_lintegral_enorm W.continuous.aestronglyMeasurable,
      Lp.norm_def,eLpNorm_congr_ae (W.coeFn_toLp (p := 2) (𝕜 := ℂ) μ)]
    exact ENNReal.toReal_mono ((W.continuous.memLp_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace W)).eLpNorm_ne_top)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞)≤2))
  have he (S) : realPolynomial S (mFourierCoeff U)=realPart (P S) := by ext x; exact realPolynomial_apply ..
  simp only [he]; apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have HH : Tendsto (fun S ↦ E*‖T (P S)-T U‖) atTop (𝓝 (E*0)) := tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hT)
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (by simpa only [mul_zero] using HH)
  intro S
  change |H (realPart (P S))-H (realPart U)|≤E*‖T (P S)-T U‖
  rw [← map_sub,← map_sub,← map_sub]; exact H₀ _

theorem carrier_spectral_bound_continuous {h : ℕ} (k L r : ℕ) (U : C(UnitAddTorus (Fin (h+1)),ℂ))
    {B : ℝ}
    (hB : ∀ S : Finset (Fin (h+1) → ℤ),
      (∀ v ∈ S, (v (Fin.last h)).natAbs≤r+4*L+2 ∧ r≤(v (Fin.last h)).natAbs+4*L+2) →
      (∑ v ∈ S, ‖mFourierCoeff U v‖)≤B) :
    |carrierFunctional k L r (fun x ↦ (U x).re)|≤((2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1))*B := by
  classical
  let E := (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)
  let H := carrierMap h k L r
  let W (v : Fin (h+1) → ℤ) := (v (Fin.last h)).natAbs≤r+4*L+2 ∧ r≤(v (Fin.last h)).natAbs+4*L+2
  have ht := (carrier_l2_limit k L r U).abs
  apply le_of_tendsto ht
  apply Filter.Eventually.of_forall; intro S
  change |H (realPolynomial S (mFourierCoeff U))|≤E*B
  rw [realPolynomial,map_sum]
  have hz (v : Fin (h+1) → ℤ) (hv : ¬W v) : H (realFourierMode v (mFourierCoeff U v))=0 := by
    exact carrierFunctional_mode_zero k L r v _ (by dsimp [W] at hv; omega)
  rw [← sum_filter_of_ne (p := W) (fun v _ h ↦ by_contra (fun hn ↦ h (hz v hn)))]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hB (S.filter W) (fun v hv ↦ (mem_filter.mp hv).2)) (by dsimp [E]; positivity))
  rw [mul_sum]
  apply sum_le_sum; intro v _
  let f := realFourierMode v (mFourierCoeff U v)
  apply (carrierFunctional_abs_le k L r f f.continuous).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
  have hf (x : UnitAddTorus (Fin (h+1))) : |f x|≤‖mFourierCoeff U v‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by simp [mFourier,fourier_apply,norm_prod])
  simpa only [integral_const,probReal_univ,one_smul] using (integral_mono
    (f.continuous.abs.integrable_of_hasCompactSupport (μ := torusMeasure (h+1)) (HasCompactSupport.of_compactSpace _))
    (integrable_const _) hf)

theorem carrier_spectral_bound {h : ℕ} (k L r : ℕ) (U : C(UnitAddTorus (Fin (h+1)),ℂ))
    (_hU : Summable (mFourierCoeff U)) {B : ℝ}
    (hB : ∀ S : Finset (Fin (h+1) → ℤ),
      (∀ v ∈ S, (v (Fin.last h)).natAbs≤r+4*L+2 ∧ r≤(v (Fin.last h)).natAbs+4*L+2) →
      (∑ v ∈ S, ‖mFourierCoeff U v‖)≤B) :
    |carrierFunctional k L r (fun x ↦ (U x).re)|≤((2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1))*B :=
  carrier_spectral_bound_continuous k L r U hB

end ShallowSobolev
