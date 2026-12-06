module

public import ShallowSobolev.PolarInversion

/-! # The Sobolev norm of a supported Radon inverse

On the intersection of L¹ and L² the integral and Hilbert-space Fourier
transforms coincide. This gives the exact polar norm identity for the compact
finite-regularity densities constructed for the cone tests.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap InnerProductSpace ENNReal Real

namespace ShallowSobolev

theorem fourier_L2_eq_integral_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] (𝓕 f : E → ℂ) := by
  let F := h₂.toLp f
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro g hg hc
  let φ : 𝓢(E, ℂ) :=
    (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hD := congrArg (fun T : 𝓢'(E,ℂ) ↦ T φ) (Lp.fourier_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hD
  have he : (∫ x, 𝓕 φ x • F x) = ∫ x, (𝓕 φ x) • f x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [show F x = f x from hx]
  have hswap : (∫ x, (𝓕 φ) x • f x) = ∫ x, φ x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner φ.integrable h₁
  simpa [φ, Complex.real_smul] using hD.symm.trans (he.trans hswap)

theorem fourierInv_L2_eq_integral_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (𝓕⁻ (h₂.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] (𝓕⁻ f : E → ℂ) := by
  let F := h₂.toLp f
  have hcont : Continuous (𝓕⁻ f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner.neg h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ F)).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro g hg hc
  let φ : 𝓢(E, ℂ) :=
    (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hD := congrArg (fun T : 𝓢'(E,ℂ) ↦ T φ) (Lp.fourierInv_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hD
  have he : (∫ x, 𝓕⁻ φ x • F x) = ∫ x, (𝓕⁻ φ x) • f x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [show F x = f x from hx]
  have hswap : (∫ x, (𝓕⁻ φ) x • f x) = ∫ x, φ x • 𝓕⁻ f x := by
    have hf : (-(innerₗ E)).flip = -(innerₗ E) := by ext x y; exact congrArg Neg.neg (real_inner_comm x y)
    have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ E)) (μ := volume) (ν := volume)
      Real.continuous_fourierChar (show Continuous (fun z : E × E ↦ -⟪z.1,z.2⟫_ℝ) from continuous_inner.neg) (φ.integrable (μ := volume)) h₁
    rw [hf] at H
    simpa only [SchwartzMap.fourierInv_coe] using! H
  simpa [φ, Complex.real_smul] using hD.symm.trans (he.trans hswap)

/-- Polar Fourier data of every integrable L² spatial density can be read from
its actual hyperplane profiles. -/
theorem polarFourier_eq_radon_ae {h : ℕ} {f : Space (h+1) → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    polarFourier h (h₂.toLp f) =ᵐ[polarMeasure h] fun z ↦ 𝓕 (radonProfile z.1 f) z.2.1 := by
  have he := (polarPoint_preserves h).quasiMeasurePreserving.ae (fourier_L2_eq_integral_ae h₁ h₂)
  filter_upwards [polarFourier_ae (h₂.toLp f), he] with z hz ht
  rw [hz, radon_fourier_slice z.1 h₁]
  exact ht

/-- The weighted polar norm identity holds for finite-regularity inverses and
all real orders, allowing an infinite norm on either side. -/
theorem globalNorm_radon {h : ℕ} {f : Space (h+1) → ℂ} (s : ℝ)
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    globalNorm s (h₂.toLp f) =
      eLpNorm (fun z : PolarDomain h ↦ ((1 + (z.2.1) ^ 2) ^ (s / 2) : ℝ) •
        𝓕 (radonProfile z.1 f) z.2.1) 2 (polarMeasure h) := by
  have he := polar_inverse_globalNorm s (polarFourierEquiv h (h₂.toLp f))
  rw [(polarFourierEquiv h).symm_apply_apply] at he
  rw [he]
  apply eLpNorm_congr_ae
  filter_upwards [polarFourier_eq_radon_ae h₁ h₂] with z hz
  exact congrArg (fun x : ℂ ↦ ((1 + (z.2.1)^2) ^ (s/2) : ℝ) • x) hz

end ShallowSobolev
