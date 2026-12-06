module

public import ShallowSobolev.OffsetFourier

/-! # The integral of the offset energies of a ball test

The radial Jacobian is incorporated explicitly, so the one-dimensional Fourier
estimates can be integrated over the normals of the hyperplanes.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Set
open scoped ENNReal Real

namespace ShallowSobolev

theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ)^2 = ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
  norm_num [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Exact squared Sobolev norm in terms of ordinary, one-dimensional integrals
over positive rays, with the radial Jacobian r^h. -/
theorem globalNorm_sq_radon {h : ℕ} {f : Space (h+1) → ℂ} (s : ℝ)
    (hf : Integrable f) (hm : MemLp f 2 volume) :
    (globalNorm s (hm.toLp f))^2 = ∫⁻ u : UnitNormal h, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal ((1+r^2)^s * |r|^h * ‖𝓕 (radonProfile u f) r‖^2)
      ∂(volume : Measure ℝ) ∂(volume : Measure (Space (h+1))).toSphere := by
  have hfc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hf
  let G (z : PolarDomain h) : ℂ := ((1+z.2.1^2)^(s/2):ℝ) • (𝓕 f) (polarPoint z)
  have hG : Continuous G := by
    unfold G
    apply Continuous.fun_smul
    · apply Continuous.rpow_const (continuous_const.add ((continuous_subtype_val.comp continuous_snd).pow 2))
      intro z; left; exact (by positivity : 0 < 1 + z.2.1^2).ne'
    · exact hfc.comp ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))
  have hz (z : PolarDomain h) : ‖G z‖^2 =
      (1+z.2.1^2)^s * ‖𝓕 (radonProfile z.1 f) z.2.1‖^2 := by
    rw [radon_fourier_slice _ hf]
    have hh : 0 ≤ 1+z.2.1^2 := by positivity
    simp only [G, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hh _), mul_pow]
    congr 1
    rw [← Real.rpow_mul_natCast hh]
    norm_num
  rw [globalNorm_radon s hf hm]
  have hfun : (fun z : PolarDomain h ↦ ((1+z.2.1^2)^(s/2):ℝ) • 𝓕 (radonProfile z.1 f) z.2.1) = G := by
    funext z
    rw [radon_fourier_slice _ hf]; rfl
  have hgMeas : Measurable (fun z : PolarDomain h ↦ ENNReal.ofReal (‖G z‖^2)) := by fun_prop
  rw [hfun, eLpNorm_two_sq hG.aestronglyMeasurable, polarMeasure,
    lintegral_prod (μ := (volume : Measure (Space (h+1))).toSphere) (ν := Measure.volumeIoiPow h) _ hgMeas.aemeasurable]
  apply lintegral_congr
  intro u
  have hgr : Measurable (fun r : Ioi (0:ℝ) ↦ ENNReal.ofReal (‖G (u,r)‖^2)) :=
    ENNReal.measurable_ofReal.comp ((hG.comp (continuous_const.prodMk continuous_id)).norm.pow 2).measurable
  have hw : Measurable (fun r : Ioi (0:ℝ) ↦ ENNReal.ofReal (r.1^h)) := by fun_prop
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul (volume.comap Subtype.val) hw hgr,
    ← lintegral_subtype_comap measurableSet_Ioi]
  apply lintegral_congr
  intro r
  change ENNReal.ofReal (r.1^h) * ENNReal.ofReal (‖G (u,r)‖^2) = _
  rw [hz, abs_of_pos r.property, ← ENNReal.ofReal_mul (pow_nonneg r.property.le h)]
  congr 1
  ring

theorem fourier_line_scale (c : ℂ) (g : ℝ → ℂ) (r : ℝ) :
    𝓕 (fun b ↦ c * g b) r = c * 𝓕 g r := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by simp [Circle.smul_def, smul_eq_mul, mul_left_comm]

/-- For separated data the spatial Sobolev norm factors into the angular
mass and the weighted Fourier integral over one half of the offset line. -/
theorem globalNorm_sq_separated {h p : ℕ} (s : ℝ) {f : Space (h+1) → ℂ}
    {A : UnitNormal h → ℝ} (hA : Continuous A) {v : ℝ → ℝ} (hv : ContDiff ℝ p v)
    (hc : HasCompactSupport v) (hf : Integrable f) (hm : MemLp f 2 volume)
    (hdata : ∀ u b, radonProfile u f b = (A u:ℂ) * (((deriv^[p]) v b : ℝ) : ℂ)) :
    (globalNorm s (hm.toLp f))^2 =
      ENNReal.ofReal ((2*Real.pi)^(2*p) * ∫ u : UnitNormal h, (A u)^2
        ∂(volume : Measure (Space (h+1))).toSphere) *
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal ((1+r^2)^s * |r|^(2*p+h) *
        ‖𝓕 (fun b : ℝ ↦ (v b : ℂ)) r‖^2) := by
  let M := (2*Real.pi)^(2*p)
  let H (r : ℝ) := (1+r^2)^s * |r|^(2*p+h) * ‖𝓕 (fun b : ℝ ↦ (v b : ℂ)) r‖^2
  have hM : 0 ≤ M := by unfold M; positivity
  have he (u : UnitNormal h) (r : ℝ) :
      (1+r^2)^s * |r|^h * ‖𝓕 (radonProfile u f) r‖^2 = M * (A u)^2 * H r := by
    rw [funext (hdata u), fourier_line_scale, norm_mul, offset_derivative_fourier_norm p hv hc r]
    simp only [H, M, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs (A u), pow_add, Nat.mul_comm 2 p, pow_mul]
    ring_nf
    rw [show (2:ℝ)^(p*2) = 4^p by rw [Nat.mul_comm, pow_mul]; norm_num]
  rw [globalNorm_sq_radon s hf hm]
  have hI : Integrable (fun u ↦ (A u)^2) (volume : Measure (Space (h+1))).toSphere :=
    (hA.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc' (u : UnitNormal h) : 0 ≤ M * (A u)^2 := mul_nonneg hM (sq_nonneg _)
  simp only [he, ENNReal.ofReal_mul (hc' _)]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_mul_const _ (by fun_prop : Measurable fun u ↦ ENNReal.ofReal (M*(A u)^2))]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul M) (ae_of_all _ hc'), integral_const_mul]

end ShallowSobolev
