module

public import ShallowSobolev.RadialPolynomial
public import ShallowSobolev.RadonNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Fourier inversion of a spherical ridge average -/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Set
open scoped InnerProductSpace Real ENNReal

namespace ShallowSobolev

def radialSpectrum (h : ℕ) (A : ℝ → ℂ) (ξ : Space (h+1)) : ℂ :=
  ((‖ξ‖^h:ℝ)⁻¹) • (A ‖ξ‖ + A (-‖ξ‖))

private theorem polar_norm {h : ℕ} (z : PolarDomain h) : ‖polarPoint z‖ = z.2.val := by
  simp [polarPoint,norm_smul,mem_sphere_zero_iff_norm.mp z.1.property,abs_of_pos z.2.property]

theorem radialSpectrum_integrable (h : ℕ) {A : ℝ → ℂ} (hA : Integrable A) :
    Integrable (radialSpectrum h A) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hA
  apply (integrable_fun_norm_addHaar (volume : Measure (Space (h+1))) (f := fun r ↦ (r^h)⁻¹ • (A r + A (-r)))).mpr
  apply (hA.add hn).integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  simp [show r ≠ 0 from hr.out.ne']

private def phaseAverage {h : ℕ} (x : Space (h+1)) (r : ℝ) : ℂ :=
  ∫ u : UnitNormal h, (Real.fourierChar (r*⟪x,u.val⟫_ℝ):ℂ) ∂(volume : Measure (Space (h+1))).toSphere

private theorem phaseAverage_even {h : ℕ} (x : Space (h+1)) (r : ℝ) :
    phaseAverage x (-r) = phaseAverage x r := by
  let e := LinearIsometryEquiv.neg ℝ (E := Space (h+1))
  let μ := (volume : Measure (Space (h+1))).toSphere
  let F (u : UnitNormal h) : ℂ := Real.fourierChar (r*⟪x,u.val⟫_ℝ)
  have hF : Continuous F := by unfold F; fun_prop
  have H := integral_map (sphereRotation_preserves e).aemeasurable (hF.aestronglyMeasurable (μ := μ.map (sphereRotation e)))
  rw [(sphereRotation_preserves e).map_eq] at H
  change _ = ∫ u, F u ∂μ
  rw [H]
  unfold phaseAverage
  apply integral_congr_ae
  exact .of_forall fun u ↦ by simp [F,e,sphereRotation]

private theorem angular_phase_integral {h : ℕ} (x : Space (h+1)) {A : ℝ → ℂ}
    {ν : Measure ℝ} [SFinite ν] (hc : Continuous A) (hi : Integrable A ν) :
    (∫ u : UnitNormal h, (∫ r, (Real.fourierChar (r*⟪x,u.val⟫_ℝ):ℂ)*A r ∂ν)
       ∂(volume : Measure (Space (h+1))).toSphere) =
      ∫ r, phaseAverage x r * A r ∂ν := by
  let μ := (volume : Measure (Space (h+1))).toSphere
  let H (u : UnitNormal h) (r : ℝ) : ℂ := (Real.fourierChar (r*⟪x,u.val⟫_ℝ):ℂ)*A r
  have hC : Continuous (Function.uncurry H) := by dsimp [Function.uncurry,H]; fun_prop
  have hI : Integrable (Function.uncurry H) (μ.prod ν) := by
    apply (hi.norm.comp_snd (μ := μ)).mono' hC.aestronglyMeasurable
    exact .of_forall fun y ↦ by simp [H,Function.uncurry]
  change (∫ u, (∫ r, H u r ∂ν) ∂μ) = _
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  exact .of_forall fun r ↦ integral_mul_const ..

private theorem polar_ray_integral (h : ℕ) (B : ℝ → ℂ) :
    (∫ r : Ioi (0:ℝ), B r.val ∂Measure.volumeIoiPow h) = ∫ r in Ioi (0:ℝ), r^h • B r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦ Real.toNNReal (r^h) • B r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The inverse Fourier transform of the radial spectrum is the spherical
average of the one-dimensional inverse transform at the ridge coordinate. -/
theorem radialSpectrum_inverse (h : ℕ) {A : ℝ → ℂ} (hA : Integrable A) (hc : Continuous A) (x : Space (h+1)) :
    𝓕⁻ (radialSpectrum h A) x =
      ∫ u : UnitNormal h, 𝓕⁻ A ⟪x,u.val⟫_ℝ ∂(volume : Measure (Space (h+1))).toSphere := by
  let μ := (volume : Measure (Space (h+1))).toSphere
  let E (u : UnitNormal h) (r : ℝ) : ℂ := Real.fourierChar (r*⟪x,u.val⟫_ℝ)
  let G := radialSpectrum h A
  let V (ξ : Space (h+1)) := (Real.fourierChar ⟪ξ,x⟫_ℝ:ℂ) * G ξ
  let B (r : ℝ) := A r+A (-r)
  have hB : Integrable B := hA.add ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hA)
  have hBC : Continuous B := hc.add (hc.comp continuous_neg)
  have hV : Integrable V := by
    apply (radialSpectrum_integrable h hA).norm.mono'
    · dsimp [V,G,radialSpectrum]; fun_prop
    · exact .of_forall fun ξ ↦ by simp [V,G]
  have hV' : Integrable (fun z : PolarDomain h ↦ V (polarPoint z)) (polarMeasure h) :=
    (polarPoint_preserves h).integrable_comp_of_integrable hV
  have hleft : 𝓕⁻ G x = ∫ r in Ioi (0:ℝ), phaseAverage x r * B r := by
    rw [Real.fourierInv_eq]
    change (∫ ξ, V ξ) = _
    rw [← (polarPoint_preserves h).integral_comp (polarPoint_embedding h),show polarMeasure h = μ.prod _ from rfl,integral_prod _ hV']
    rw [← angular_phase_integral x hBC hB.integrableOn]
    apply integral_congr_ae
    refine .of_forall fun u ↦ ?_
    let T (r : ℝ) := E u r * ((r^h)⁻¹ • B r)
    have he (r : Ioi (0:ℝ)) : V (polarPoint (u,r)) = T r.val := by
      simp only [V,G,radialSpectrum,polar_norm,T,B,E]
      rw [polarPoint,real_inner_smul_left,real_inner_comm]
    simp only [he]
    rw [polar_ray_integral]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only [T]
    rw [← mul_smul_comm,smul_smul,mul_inv_cancel₀ (pow_ne_zero h hr.out.ne'),one_smul]
  rw [hleft]
  have hreal (u : UnitNormal h) : 𝓕⁻ A ⟪x,u.val⟫_ℝ = ∫ r, E u r*A r := by
    rw [Real.fourierInv_eq]; simp only [E,Real.inner_apply, mul_comm _ (⟪x,u.val⟫_ℝ),Circle.smul_def,smul_eq_mul]
  simp only [hreal]
  change _ = ∫ u, (∫ r, (Real.fourierChar (r*⟪x,u.val⟫_ℝ):ℂ)*A r) ∂μ
  rw [angular_phase_integral x hc hA]
  let F (r : ℝ) := phaseAverage x r * A r
  have him : Integrable F := by
    have hphi : Continuous (phaseAverage x) := by
      apply continuous_of_dominated (bound := fun _ ↦ (1:ℝ))
      · intro r; apply Continuous.aestronglyMeasurable; fun_prop
      · intro r; exact .of_forall (fun _ ↦ by simp)
      · exact integrable_const _
      · exact .of_forall (fun u ↦ by fun_prop)
    have hb r : ‖phaseAverage x r‖ ≤ μ.real univ :=
      (norm_integral_le_integral_norm _).trans_eq (by simp [μ])
    exact ((hA.norm.const_mul (μ.real univ))).mono' (hphi.mul hc).aestronglyMeasurable
      (.of_forall (fun r ↦ by dsimp only [F]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb r) (norm_nonneg _)))
  change _ = ∫ r, F r
  have hneg := integral_comp_neg_Ioi (0:ℝ) F
  rw [neg_zero] at hneg
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) him,compl_Ioi,← hneg]
  have hm : Integrable (fun r ↦ F (-r)) := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable him
  rw [← integral_add him.integrableOn hm.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp [F,B,phaseAverage_even,mul_add]

end ShallowSobolev
