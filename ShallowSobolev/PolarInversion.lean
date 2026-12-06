module

public import ShallowSobolev.FourierSlice

/-! # Polar Fourier inversion in the full space

Fourier transformation followed by polar coordinates preserves the Hilbert norm.
Prescribing the data on positive rays determines a unique whole-space density.
Compact support of the inverse imposes additional conditions on the data.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set FourierTransform
open scoped InnerProductSpace ENNReal SchwartzMap

namespace ShallowSobolev

abbrev PolarDomain (h : ℕ) := UnitNormal h × Ioi (0 : ℝ)

def polarMeasure (h : ℕ) : Measure (PolarDomain h) :=
  (volume : Measure (Space (h + 1))).toSphere.prod (Measure.volumeIoiPow h)

def polarPoint {h : ℕ} (z : PolarDomain h) : Space (h + 1) :=
  z.2.1 • (z.1 : Space (h + 1))

private theorem polarPoint_eq (h : ℕ) : polarPoint (h := h) =
    Subtype.val ∘ (homeomorphUnitSphereProd (Space (h + 1))).symm := by
  funext z
  simp [polarPoint, homeomorphUnitSphereProd_symm_apply_coe]

theorem polarPoint_embedding (h : ℕ) : MeasurableEmbedding (polarPoint (h := h)) := by
  rw [polarPoint_eq]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp
    (homeomorphUnitSphereProd (Space (h + 1))).symm.measurableEmbedding

theorem polarPoint_preserves (h : ℕ) : MeasurePreserving polarPoint (polarMeasure h)
    (volume : Measure (Space (h + 1))) := by
  let E := Space (h + 1)
  have hs : MeasurePreserving (Subtype.val : (({0}ᶜ : Set E)) → E)
      (volume.comap Subtype.val) volume := by
    simpa only [restrict_compl_singleton] using
      (measurePreserving_subtype_coe (μa := (volume : Measure E)) (measurableSet_singleton (0 : E)).compl)
  have hr := volume.measurePreserving_homeomorphUnitSphereProd (E := E)
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv hr
  rw [polarPoint_eq]
  apply hs.comp
  simpa [E, polarMeasure] using hp

abbrev PolarL2 (h : ℕ) := Lp ℂ 2 (polarMeasure h)

/-- The ordinary Fourier transform as a function of direction and positive radial frequency. -/
def polarFourier (h : ℕ) : Extension (h + 1) →ₗᵢ[ℂ] PolarL2 h :=
  (Lp.compMeasurePreservingₗᵢ ℂ polarPoint (polarPoint_preserves h)).comp
    (Lp.fourierTransformₗᵢ (Space (h + 1)) ℂ).toLinearIsometry

theorem polarFourier_ae {h : ℕ} (F : Extension (h + 1)) :
    polarFourier h F =ᵐ[polarMeasure h] fun z ↦ (𝓕 F : Extension (h + 1)) (polarPoint z) :=
  Lp.coeFn_compMeasurePreserving _ (polarPoint_preserves h)

private def cartesianData {h : ℕ} (a : PolarL2 h) : Space (h + 1) → ℂ :=
  Function.extend (polarPoint (h := h)) (a : PolarDomain h → ℂ) 0

private theorem cartesianData_apply {h : ℕ} (a : PolarL2 h) (z : PolarDomain h) :
    cartesianData a (polarPoint z) = a z :=
  (polarPoint_embedding h).injective.extend_apply _ _ _

private theorem cartesianData_mem {h : ℕ} (a : PolarL2 h) : MemLp (cartesianData a) 2 volume := by
  rw [← (polarPoint_preserves h).map_eq, (polarPoint_embedding h).memLp_map_measure_iff]
  simpa only [Function.comp_def, cartesianData_apply] using Lp.memLp a

theorem polarFourier_surjective (h : ℕ) : Function.Surjective (polarFourier h) := by
  intro a
  let g := (cartesianData_mem a).toLp (cartesianData a)
  refine ⟨𝓕⁻ g, Lp.ext ?_⟩
  have ha := (polarPoint_preserves h).quasiMeasurePreserving.ae (cartesianData_mem a).coeFn_toLp
  filter_upwards [polarFourier_ae (𝓕⁻ g), ha] with z hz hg
  rw [hz, fourier_fourierInv_eq]
  exact hg.trans (cartesianData_apply a z)

/-- Whole-space inversion from all positive-ray Fourier data, with the exact norm. -/
def polarFourierEquiv (h : ℕ) : Extension (h + 1) ≃ₗᵢ[ℂ] PolarL2 h :=
  LinearIsometryEquiv.ofSurjective (polarFourier h) (polarFourier_surjective h)

theorem polar_inverse_globalNorm {h : ℕ} (s : ℝ) (a : PolarL2 h) :
    globalNorm s ((polarFourierEquiv h).symm a) =
      eLpNorm (fun z : PolarDomain h ↦ ((1 + (z.2.1) ^ 2) ^ (s / 2) : ℝ) • a z)
        2 (polarMeasure h) := by
  let F := (polarFourierEquiv h).symm a
  have he : polarFourier h F = a := (polarFourierEquiv h).apply_symm_apply a
  have ha := polarFourier_ae F
  rw [he] at ha
  change eLpNorm (fun ξ : Space (h + 1) ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (𝓕 F : Extension _) ξ)
    2 volume = _
  have hp (g : Space (h + 1) → ℂ) : eLpNorm g 2 volume =
      eLpNorm (g ∘ polarPoint) 2 (polarMeasure h) := by
    rw [← (polarPoint_preserves h).map_eq, (polarPoint_embedding h).eLpNorm_map_measure]
  rw [hp]
  apply eLpNorm_congr_ae
  filter_upwards [ha] with z hz
  have hi : ‖polarPoint z‖ = z.2.1 := by
    simp only [polarPoint, norm_smul, mem_sphere_zero_iff_norm.mp z.1.property, mul_one,
      Real.norm_eq_abs, abs_of_pos z.2.property]
  simp only [Function.comp_apply, hi, hz]

/-- Plancherel's identity in terms of the actual hyperplane integrals. The radial measure
has density r to the power h, where the spatial dimension is h + 1. -/
theorem radon_slice_plancherel {h : ℕ} (f : 𝓢(Space (h + 1), ℂ)) :
    (∫ z : PolarDomain h, ‖𝓕 (radonProfile z.1 f) z.2.1‖ ^ 2 ∂polarMeasure h) =
      ∫ x : Space (h + 1), ‖f x‖ ^ 2 := by
  have he (z : PolarDomain h) :
      𝓕 (radonProfile z.1 f) z.2.1 = (𝓕 f) (polarPoint z) := by
    rw [radon_fourier_slice z.1 f.integrable]
    rfl
  simp only [he]
  exact ((polarPoint_preserves h).integral_comp (polarPoint_embedding h)
    (fun x ↦ ‖(𝓕 f) x‖ ^ 2)).trans f.integral_norm_sq_fourier

end ShallowSobolev
