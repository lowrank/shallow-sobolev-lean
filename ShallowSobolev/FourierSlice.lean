module

public import ShallowSobolev.Problem
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Radon profiles and the Fourier slice identity on Euclidean space

An orthogonal reflection takes the first coordinate vector to the prescribed unit
normal. In this frame the offset is the first coordinate and the transverse
integral is ordinary Lebesgue integration. The polar measure uses the
unnormalized surface measure associated to Euclidean volume.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set FourierTransform
open scoped InnerProductSpace SchwartzMap

namespace ShallowSobolev

abbrev UnitNormal (h : ℕ) := sphere (0 : Space (h + 1)) 1

def referenceNormal (h : ℕ) : Space (h + 1) := EuclideanSpace.single 0 1

theorem referenceNormal_norm (h : ℕ) : ‖referenceNormal h‖ = 1 := by
  simp [referenceNormal, EuclideanSpace.single]

def normalFrame {h : ℕ} (u : UnitNormal h) : Space (h + 1) ≃ₗᵢ[ℝ] Space (h + 1) :=
  (ℝ ∙ (referenceNormal h - (u : Space (h + 1))))ᗮ.reflection

theorem normalFrame_normal {h : ℕ} (u : UnitNormal h) :
    normalFrame u (referenceNormal h) = (u : Space (h + 1)) := by
  apply Submodule.reflection_sub
  rw [referenceNormal_norm, mem_sphere_zero_iff_norm.mp u.property]

def sliceChart {h : ℕ} (u : UnitNormal h) : ℝ × (Fin h → ℝ) ≃ᵐ Space (h + 1) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h + 1) ↦ ℝ) 0).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (h + 1) → ℝ))).trans (normalFrame u).toMeasurableEquiv

theorem sliceChart_preserves {h : ℕ} (u : UnitNormal h) :
    MeasurePreserving (sliceChart u) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h + 1) ↦ ℝ) 0
  exact (normalFrame u).measurePreserving.comp ((PiLp.volume_preserving_toLp _).comp
    (MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ 0)))

theorem sliceChart_offset {h : ℕ} (u : UnitNormal h) (z : ℝ × (Fin h → ℝ)) :
    ⟪sliceChart u z, (u : Space (h + 1))⟫_ℝ = z.1 := by
  let w : Space (h + 1) := WithLp.toLp 2 ((0 : Fin (h + 1)).insertNth z.1 z.2)
  change ⟪normalFrame u w, (u : Space (h + 1))⟫_ℝ = z.1
  rw [← normalFrame_normal u, (normalFrame u).inner_map_map, referenceNormal,
    EuclideanSpace.inner_single_right]
  simp [w]

/-- Integration over the hyperplane with normal u and signed offset b. -/
def radonProfile {h : ℕ} (u : UnitNormal h) (f : Space (h + 1) → ℂ) (b : ℝ) : ℂ :=
  ∫ y : Fin h → ℝ, f (sliceChart u (b, y))

theorem radonProfile_integrable {h : ℕ} (u : UnitNormal h) {f : Space (h + 1) → ℂ}
    (hf : Integrable f) : Integrable (radonProfile u f) :=
  ((sliceChart_preserves u).integrable_comp_of_integrable hf).integral_prod_left

/-- Offset pairings, including polynomial moments and truncated powers. -/
theorem radonProfile_pairing {h : ℕ} (u : UnitNormal h) (K : ℝ → ℂ) (f : Space (h + 1) → ℂ)
    (hK : Integrable (fun x ↦ K ⟪x, (u : Space (h + 1))⟫_ℝ * f x)) :
    (∫ b, K b * radonProfile u f b) = ∫ x, K ⟪x, (u : Space (h + 1))⟫_ℝ * f x := by
  let F (x : Space (h + 1)) := K ⟪x, (u : Space (h + 1))⟫_ℝ * f x
  have hi : Integrable (fun x ↦ F (sliceChart u x)) (volume.prod volume) :=
    (sliceChart_preserves u).integrable_comp_of_integrable hK
  calc
    _ = ∫ x : ℝ × (Fin h → ℝ), F (sliceChart u x) := by
      rw [show volume = (volume : Measure ℝ).prod (volume : Measure (Fin h → ℝ)) from rfl,
        integral_prod _ hi]
      apply integral_congr_ae
      refine .of_forall fun b ↦ ?_
      simp only [F, sliceChart_offset, radonProfile, integral_const_mul]
    _ = _ := (sliceChart_preserves u).integral_comp' F

/-- The one-dimensional offset transform is a slice of the spatial Fourier transform.
The identity holds at every real frequency for every integrable density. -/
theorem radon_fourier_slice {h : ℕ} (u : UnitNormal h) {f : Space (h + 1) → ℂ}
    (hf : Integrable f) (τ : ℝ) :
    𝓕 (radonProfile u f) τ = 𝓕 f (τ • (u : Space (h + 1))) := by
  let K (b : ℝ) := (Real.fourierChar (-(τ * b)) : ℂ)
  have hpt (x : Space (h + 1)) :
      Real.fourierChar (-⟪x, τ • (u : Space (h + 1))⟫_ℝ) • f x =
        K ⟪x, (u : Space (h + 1))⟫_ℝ * f x := by
    rw [real_inner_smul_right, Circle.smul_def, smul_eq_mul]
  have hi := (Real.fourierIntegral_convergent_iff (τ • (u : Space (h + 1)))).mpr hf
  simp only [hpt] at hi
  rw [Real.fourier_eq, Real.fourier_eq]
  simp only [Real.inner_apply, hpt, Circle.smul_def, smul_eq_mul]
  simpa only [K, mul_comm τ] using radonProfile_pairing u K f hi

/-- A density supported in the closed unit ball has zero profile on every
hyperplane whose offset has modulus greater than one. -/
theorem radonProfile_support {h : ℕ} (u : UnitNormal h) {f : Space (h + 1) → ℂ}
    (hf : ∀ x, 1 < ‖x‖ → f x = 0) {b : ℝ} (hb : 1 < |b|) : radonProfile u f b = 0 := by
  apply integral_eq_zero_of_ae
  refine .of_forall fun y ↦ hf _ (hb.trans_le ?_)
  have he := abs_real_inner_le_norm (sliceChart u (b, y)) (u : Space (h + 1))
  simpa only [sliceChart_offset, mem_sphere_zero_iff_norm.mp u.property, mul_one] using he

end ShallowSobolev
