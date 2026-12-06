module

public import ShallowSobolev.PolarInversion
public import ShallowSobolev.Hyperplanes

/-! # Testing a neuron by a ball-supported density

For every real L² test on the unit ball, its pairing with a neuron is a
one-dimensional truncated-power moment of its hyperplane integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set FourierTransform
open scoped InnerProductSpace

namespace ShallowSobolev

/-- The complex-valued zero extension of a real test on the unit ball. -/
def zeroExtendedTest {d : ℕ} (z : Target d) : Space d → ℂ :=
  (ball 0 1).indicator (fun x ↦ (z x : ℂ))

theorem ball_radon_pairing {h : ℕ} (u : UnitNormal h) {K : ℝ → ℝ} {g z : Target (h + 1)}
    (hg : g =ᵐ[ballVolume (h + 1)] fun x ↦ K ⟪x, (u : Space (h + 1))⟫_ℝ) :
    ∫ b : ℝ, (K b : ℂ) * radonProfile u (zeroExtendedTest z) b = (⟪g, z⟫_ℝ : ℂ) := by
  let H (x : Space (h + 1)) := K ⟪x, (u : Space (h + 1))⟫_ℝ * z x
  have hp : (fun x ↦ ⟪g x, z x⟫_ℝ) =ᵐ[ballVolume (h + 1)] H := by
    filter_upwards [hg] with x hx
    simp only [Real.inner_apply, hx, H]
  have hi := (L2.integrable_inner (𝕜 := ℝ) g z).congr hp
  have hc : (fun x ↦ (K ⟪x, (u : Space (h + 1))⟫_ℝ : ℂ) * zeroExtendedTest z x) =
      (ball (0 : Space (h + 1)) 1).indicator (fun x ↦ (H x : ℂ)) := by
    funext x
    by_cases hx : x ∈ ball (0 : Space (h + 1)) 1 <;> simp [zeroExtendedTest, H, hx]
  have hI : Integrable (fun x ↦ (K ⟪x, (u : Space (h + 1))⟫_ℝ : ℂ) * zeroExtendedTest z x) := by
    rw [hc, integrable_indicator_iff measurableSet_ball]
    exact hi.ofReal
  rw [radonProfile_pairing u _ _ hI, hc, integral_indicator measurableSet_ball,
    integral_complex_ofReal, MeasureTheory.L2.inner_def, integral_congr_ae hp]
  rfl

theorem ridgeProfile_radon {h k : ℕ} (u : UnitNormal h) (b : ℝ) (z : Target (h + 1)) :
    ∫ t : ℝ, ((max (t - b) 0 ^ k : ℝ) : ℂ) * radonProfile u (zeroExtendedTest z) t =
      (⟪ridgeProfile k u b, z⟫_ℝ : ℂ) := by
  apply ball_radon_pairing
  filter_upwards [ridgeProfile_ae k (u : Space (h + 1)) b] with x hx
  rw [hx, real_inner_comm]

theorem powerProfile_radon {h k : ℕ} (u : UnitNormal h) (b : ℝ) (z : Target (h + 1)) :
    ∫ t : ℝ, (((t + b) ^ k : ℝ) : ℂ) * radonProfile u (zeroExtendedTest z) t =
      (⟪powerProfile k u b, z⟫_ℝ : ℂ) := by
  apply ball_radon_pairing
  filter_upwards [powerProfile_ae k (u : Space (h + 1)) b] with x hx
  rw [hx, real_inner_comm]

end ShallowSobolev
