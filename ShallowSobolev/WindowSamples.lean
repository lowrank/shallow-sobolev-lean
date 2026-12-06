module

public import ShallowSobolev.Problem
public import ShallowSobolev.RidgeBudget
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Sampling a localized Sobolev extension

The Fourier coefficients of a cutoff extension are scalar products with modulated
copies of the cutoff. Plancherel translates its Schwartz transform in frequency.
-/

@[expose] public noncomputable section

open MeasureTheory Finset FourierTransform
open scoped SchwartzMap ContDiff InnerProductSpace ComplexConjugate ENNReal

namespace ShallowSobolev

/-- Physical Fourier frequency for a period of length `T`. -/
def latticePoint {d : ℕ} (T : ℝ) (l : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i ↦ (l i : ℝ) / T)

def spatialBump (d : ℕ) : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩

def spatialWave {d : ℕ} (v x : Space d) : ℂ :=
  Complex.exp ((2 * Real.pi * ⟪x, v⟫_ℝ : ℝ) * Complex.I)

/-- The cutoff times a Fourier character, as a whole-space Schwartz function. -/
def cutoffMode {d : ℕ} (v : Space d) : 𝓢(Space d, ℂ) :=
  let f (x : Space d) := (spatialBump d x : ℂ) * spatialWave v x
  have hc : HasCompactSupport f :=
    ((spatialBump d).hasCompactSupport.comp_left (g := Complex.ofReal) rfl).mul_right
  have hs : ContDiff ℝ ∞ f := by
    apply (Complex.ofRealCLM.contDiff.comp (spatialBump d).contDiff).mul
    exact ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul contDiff_const).cexp
  hc.toSchwartzMap hs

theorem cutoffMode_on_ball {d : ℕ} (v : Space d) {x : Space d} (hx : x ∈ Metric.ball 0 1) :
    cutoffMode v x = spatialWave v x := by
  change (spatialBump d x : ℂ) * _ = _
  rw [(spatialBump d).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  simp

theorem cutoffMode_fourier {d : ℕ} (v ξ : Space d) :
    𝓕 (cutoffMode v) ξ = 𝓕 (cutoffMode (0 : Space d)) (ξ - v) := by
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq]
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_sub_right]
  change Complex.exp _ * ((spatialBump d x : ℂ) * spatialWave v x) =
    Complex.exp _ * ((spatialBump d x : ℂ) * spatialWave 0 x)
  simp only [spatialWave, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]
  rw [mul_left_comm, ← Complex.exp_add, mul_comm (Complex.exp _)]
  congr 2
  push_cast
  ring

/-- Lattice samples of a translated polynomially decaying envelope, uniformly in
the point of translation. -/
theorem lattice_envelope_sum {d : ℕ} {T : ℝ} (hT : 1 ≤ T) (ξ : Space d)
    (S : Finset (Fin d → ℤ)) :
    ∑ l ∈ S, ((1 + ‖ξ - latticePoint T l‖) ^ (2 * d))⁻¹ ≤
      ((2 + T) ^ d) ^ 2 * 4 ^ d := by
  classical
  have hT₀ : 0 < T := by linarith
  let q (i : Fin d) := ⌊T * ξ i⌋
  have hw (l : Fin d → ℤ) : slopeWeight 1 (l - q) ≤
      (2 + T) ^ d * (1 + ‖ξ - latticePoint T l‖) ^ d := by
    have hcoord (i : Fin d) : 1 + |((l i - q i : ℤ) : ℝ)| ≤
        (2 + T) * (1 + ‖ξ - latticePoint T l‖) := by
      have hfloor := Int.floor_le (T * ξ i)
      have hfloor' := Int.lt_floor_add_one (T * ξ i)
      have hd := PiLp.norm_apply_le (ξ - latticePoint T l) i
      change |ξ i - (l i : ℝ) / T| ≤ ‖ξ - latticePoint T l‖ at hd
      have h' := mul_le_mul_of_nonneg_left hd hT₀.le
      have he : |T * ξ i - (l i : ℝ)| = T * |ξ i - (l i : ℝ) / T| := by
        calc
          _ = |T * (ξ i - (l i : ℝ) / T)| := by congr 1; field_simp
          _ = _ := by rw [abs_mul, abs_of_pos hT₀]
      rw [← he] at h'
      have hh := abs_sub_le (l i : ℝ) (T * ξ i) (q i : ℝ)
      rw [abs_sub_comm (l i : ℝ) (T * ξ i), abs_of_nonneg (sub_nonneg.mpr hfloor)] at hh
      push_cast
      dsimp only [q] at *
      nlinarith [norm_nonneg (ξ - latticePoint T l)]
    simp only [slopeWeight, div_one, Pi.sub_apply]
    calc
      _ ≤ ∏ _ : Fin d, (2 + T) * (1 + ‖ξ - latticePoint T l‖) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hcoord i)
      _ = _ := by simp [mul_pow]
  have hpt (l : Fin d → ℤ) : ((1 + ‖ξ - latticePoint T l‖) ^ (2 * d))⁻¹ ≤
      ((2 + T) ^ d) ^ 2 * (slopeWeight 1 (l - q) ^ 2)⁻¹ := by
    have hw₀ := zero_lt_one.trans_le (slopeWeight_one_le (by norm_num : (0:ℝ) < 1) (l - q))
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ ((2 + T) ^ d * (1 + ‖ξ - latticePoint T l‖) ^ d) ^ 2 :=
        pow_le_pow_left₀ hw₀.le (hw l) _
      _ = _ := by ring
  have hi : Function.Injective (fun l : Fin d → ℤ ↦ l - q) := fun _ _ e ↦ sub_left_inj.mp e
  have hh := slopeWeight_mass (h := d) (R := 1) le_rfl (S.image fun l ↦ l - q)
  rw [sum_image hi.injOn, mul_one] at hh
  calc
    _ ≤ ∑ l ∈ S, ((2 + T) ^ d) ^ 2 * (slopeWeight 1 (l - q) ^ 2)⁻¹ :=
      sum_le_sum fun l _ ↦ hpt l
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

def sobolevWeight {d : ℕ} (s : ℝ) (x : Space d) := (1 + ‖x‖ ^ 2) ^ (s / 2)

/-- Transfer of the Sobolev weight across a frequency difference. -/
theorem sobolevWeight_shift {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x y : Space d) :
    sobolevWeight s y ≤ 2 ^ (s / 2) * sobolevWeight s x * (1 + ‖x - y‖) ^ ⌈s⌉₊ := by
  have hd : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hy : 0 ≤ ‖y‖ := norm_nonneg _
  have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hj : 1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖x - y‖) ^ 2 := by
    have h₁ := pow_le_pow_left₀ hy hd 2
    nlinarith [sq_nonneg (‖x‖ - ‖x - y‖), sq_nonneg (‖x‖ * ‖x - y‖),
      mul_nonneg (sq_nonneg ‖x‖) hxy]
  have hw := Real.rpow_le_rpow (by positivity) hj (show 0 ≤ s / 2 by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, show 2 * (s / 2) = s by ring] at hw
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil s)


/-- An integrable envelope with uniformly summable lattice translates. -/
def sampleEnvelope {d : ℕ} (x : Space d) : ℝ := ((1 + ‖x‖) ^ (2 * d + 2))⁻¹

private theorem sampleEnvelope_pos {d : ℕ} (x : Space d) : 0 < sampleEnvelope x := by
  dsimp [sampleEnvelope]
  positivity

private theorem sampleEnvelope_le_one {d : ℕ} (x : Space d) : sampleEnvelope x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

private theorem sampleEnvelope_continuous (d : ℕ) : Continuous (sampleEnvelope (d := d)) := by
  unfold sampleEnvelope
  apply Continuous.inv₀ (f := fun x : Space d ↦ (1 + ‖x‖) ^ (2 * d + 2))
  · fun_prop
  · intro x
    positivity

private theorem sampleEnvelope_integrable (d : ℕ) : Integrable (sampleEnvelope (d := d)) := by
  have hd : (Module.finrank ℝ (Space d) : ℝ) < (2 * d + 2 : ℕ) := by simp; linarith
  have h := integrable_one_add_norm (μ := (volume : Measure (Space d))) hd
  exact h.congr (.of_forall fun x ↦ by
    change (1 + ‖x‖) ^ (-(↑(2 * d + 2 : ℕ) : ℝ)) = _
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rfl)

private theorem sampleEnvelope_sum {d : ℕ} {T : ℝ} (hT : 1 ≤ T) (ξ : Space d)
    (S : Finset (Fin d → ℤ)) : ∑ l ∈ S, sampleEnvelope (ξ - latticePoint T l) ≤
      ((2 + T) ^ d) ^ 2 * 4 ^ d := by
  apply (sum_le_sum (fun l (_ : l ∈ S) ↦ ?_)).trans (lattice_envelope_sum hT ξ S)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)

private theorem kernel_square_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K U : X → ℝ} (hK : Integrable K μ) (hK0 : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hU : AEStronglyMeasurable U μ) (hU0 : ∀ x, 0 ≤ U x)
    (hUsq : Integrable (fun x ↦ U x ^ 2) μ) {I : ℝ} (hI : 0 < I) (hKI : ∫ x, K x ∂μ ≤ I) :
    Integrable (fun x ↦ K x * U x) μ ∧ Integrable (fun x ↦ K x * U x ^ 2) μ ∧
      (∫ x, K x * U x ∂μ) ^ 2 ≤ I * ∫ x, K x * U x ^ 2 ∂μ := by
  have h2 : Integrable (fun x ↦ K x * U x ^ 2) μ := by
    apply hUsq.mono' (hK.1.mul (hU.pow 2))
    exact .of_forall fun x ↦ by
      change ‖K x * U x ^ 2‖ ≤ U x ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (hK0 x) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hK1 x)
  have h1 : Integrable (fun x ↦ K x * U x) μ := by
    apply (hK.add h2).mono' (hK.1.mul hU)
    exact .of_forall fun x ↦ by
      change ‖K x * U x‖ ≤ K x + K x * U x ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (hK0 x) (hU0 x))]
      change K x * U x ≤ K x + K x * U x ^ 2
      nlinarith [mul_nonneg (hK0 x) (sq_nonneg (U x - 1 / 2)), hK0 x]
  refine ⟨h1, h2, ?_⟩
  let A := ∫ x, K x * U x ∂μ
  have ht (t : ℝ) : 2 * t * A ≤ (∫ x, K x * U x ^ 2 ∂μ) + t ^ 2 * I := by
    have h := integral_mono (h1.const_mul (2 * t)) (h2.add (hK.const_mul (t ^ 2)))
      (fun x ↦ show 2 * t * (K x * U x) ≤ K x * U x ^ 2 + t ^ 2 * K x by
        nlinarith [mul_nonneg (hK0 x) (sq_nonneg (U x - t))])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add h2 (hK.const_mul _), integral_const_mul] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hKI (sq_nonneg t)) _)
  have hh := ht (A / I)
  field_simp at hh
  change A ^ 2 ≤ _
  nlinarith

private theorem weighted_cutoff_bound (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ξ : Space d, sobolevWeight s v * ‖𝓕 (cutoffMode v) ξ‖ ≤
      C * (sampleEnvelope (ξ - v) * sobolevWeight s ξ) := by
  let b := 2 * d + 2
  let a := ⌈s⌉₊
  let ψ := 𝓕 (cutoffMode (0 : Space d))
  let D := 2 ^ (a + b) * (Finset.Iic (a + b, 0)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ
  have hD (x : Space d) : (1 + ‖x‖) ^ (a + b) * ‖ψ x‖ ≤ D := by
    simpa only [D, norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (a + b, 0))
        (k := a + b) (n := 0) le_rfl le_rfl ψ x
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  refine ⟨2 ^ (s / 2) * (D + 1), by positivity, fun v ξ ↦ ?_⟩
  let x := ξ - v
  have hd : (1 + ‖x‖) ^ a * ‖ψ x‖ ≤ (D + 1) * sampleEnvelope x := by
    change _ ≤ (D + 1) * ((1 + ‖x‖) ^ b)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h := hD x
    rw [pow_add] at h
    nlinarith
  rw [cutoffMode_fourier]
  calc
    _ ≤ (2 ^ (s / 2) * sobolevWeight s ξ * (1 + ‖x‖) ^ a) * ‖ψ x‖ :=
      mul_le_mul_of_nonneg_right (sobolevWeight_shift hs ξ v) (norm_nonneg _)
    _ = (2 ^ (s / 2) * sobolevWeight s ξ) * ((1 + ‖x‖) ^ a * ‖ψ x‖) := by ring
    _ ≤ (2 ^ (s / 2) * sobolevWeight s ξ) * ((D + 1) * sampleEnvelope x) := by
      apply mul_le_mul_of_nonneg_left hd
      dsimp [sobolevWeight]; positivity
    _ = _ := by ring


/-- Unnormalized Fourier sample of the cutoff times the extension. -/
def windowSample {d : ℕ} (F : Extension d) (v : Space d) : ℂ :=
  ⟪(cutoffMode v).toLp 2, F⟫_ℂ

/-- Weighted Bessel estimate for the cutoff samples of an arbitrary whole-space
Sobolev extension. The constant is independent of the extension. -/
theorem window_sample_energy (d : ℕ) {s T : ℝ} (hs : 0 ≤ s) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Extension d, globalNorm s F ≠ ⊤ →
      (Summable fun l : Fin d → ℤ ↦
        (sobolevWeight s (latticePoint T l) * ‖windowSample F (latticePoint T l)‖) ^ 2) ∧
      (∑' l : Fin d → ℤ,
        (sobolevWeight s (latticePoint T l) * ‖windowSample F (latticePoint T l)‖) ^ 2) ≤
          C * (globalNorm s F).toReal ^ 2 := by
  obtain ⟨D, hD, hd⟩ := weighted_cutoff_bound d hs
  let I := 1 + ∫ x : Space d, sampleEnvelope x
  have hI : 0 < I := lt_add_of_pos_of_le zero_lt_one
    (integral_nonneg fun x : Space d ↦ (sampleEnvelope_pos x).le)
  let B := ((2 + T) ^ d) ^ 2 * 4 ^ d
  have hT₀ : 0 < T := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨D ^ 2 * I * B, by positivity, fun F hF ↦ ?_⟩
  let Z : Extension d := 𝓕 F
  let f (ξ : Space d) := sobolevWeight s ξ • Z ξ
  let U (ξ : Space d) := ‖f ξ‖
  have hw (x : Space d) : 0 ≤ sobolevWeight s x := by dsimp [sobolevWeight]; positivity
  have hmem : MemLp f 2 volume := lt_top_iff_ne_top.mpr hF
  have hmeas := hmem.aestronglyMeasurable
  have hUsq : Integrable (fun x ↦ U x ^ 2) volume := hmem.norm.integrable_sq
  have hnorm : (∫ x, U x ^ 2) = (globalNorm s F).toReal ^ 2 := by
    let u := hmem.norm.toLp U
    calc
      _ = ⟪u, u⟫_ℝ := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hmem.norm.coeFn_toLp] with x hx
        simp only [u, hx, U, Real.inner_apply, sq]
      _ = _ := by
        rw [real_inner_self_eq_norm_sq, Lp.norm_toLp, eLpNorm_norm f hmeas]
        rfl
  let K (v ξ : Space d) := sampleEnvelope (ξ - v)
  have hK (v : Space d) : Integrable (K v) volume :=
    (measurePreserving_sub_right volume v).integrable_comp_of_integrable (sampleEnvelope_integrable d)
  have hKI (v : Space d) : ∫ ξ, K v ξ ≤ I := by
    dsimp only [K, I]
    rw [integral_sub_right_eq_self]
    linarith
  have hschur (v : Space d) := kernel_square_bound (hK v) (fun ξ ↦ (sampleEnvelope_pos _).le)
    (fun ξ ↦ sampleEnvelope_le_one _) hmeas.norm (fun x ↦ norm_nonneg (f x)) hUsq hI (hKI v)
  have hpoint (v : Space d) :
      (sobolevWeight s v * ‖windowSample F v‖) ^ 2 ≤ D ^ 2 * I * ∫ ξ, K v ξ * U ξ ^ 2 := by
    let W := 𝓕 ((cutoffMode v).toLp 2)
    have hW : W =ᵐ[volume] fun ξ ↦ 𝓕 (cutoffMode v) ξ := by
      dsimp only [W]
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 (cutoffMode v)).coeFn_toLp 2 volume
    have hpair : windowSample F v = ∫ ξ, ⟪W ξ, Z ξ⟫_ℂ := by
      change ⟪(cutoffMode v).toLp 2, F⟫_ℂ = ⟪W, Z⟫_ℂ
      exact (Lp.inner_fourier_eq _ _).symm
    have hmain : sobolevWeight s v * ‖windowSample F v‖ ≤ D * ∫ ξ, K v ξ * U ξ := by
      rw [hpair]
      apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hw v)).trans
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_mono_ae (((MeasureTheory.L2.integrable_inner W Z).norm).const_mul _)
        ((hschur v).1.const_mul _)
      filter_upwards [hW] with ξ he
      simp only [he, RCLike.inner_apply', norm_mul, RCLike.norm_conj, f, norm_smul,
        Real.norm_of_nonneg (hw _)]
      have H := mul_le_mul_of_nonneg_right (hd v ξ) (norm_nonneg (Z ξ))
      simpa only [mul_assoc, K] using H
    calc
      _ ≤ (D * ∫ ξ, K v ξ * U ξ) ^ 2 := pow_le_pow_left₀ (mul_nonneg (hw v) (norm_nonneg _)) hmain 2
      _ ≤ _ := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (hschur v).2.2 (sq_nonneg _)
  have hfinite (S : Finset (Fin d → ℤ)) :
      (∑ l ∈ S, (sobolevWeight s (latticePoint T l) * ‖windowSample F (latticePoint T l)‖) ^ 2) ≤
        D ^ 2 * I * B * (globalNorm s F).toReal ^ 2 := by
    have hb' : (∑ l ∈ S, ∫ ξ, K (latticePoint T l) ξ * U ξ ^ 2) ≤ B * ∫ ξ, U ξ ^ 2 := by
      rw [← integral_finsetSum _ (fun l _ ↦ (hschur (latticePoint T l)).2.1), ← integral_const_mul]
      apply integral_mono (integrable_finsetSum _ fun l _ ↦ (hschur (latticePoint T l)).2.1)
        (hUsq.const_mul _)
      intro ξ
      change (∑ l ∈ S, K (latticePoint T l) ξ * U ξ ^ 2) ≤ B * U ξ ^ 2
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sampleEnvelope_sum hT ξ S) (sq_nonneg _)
    apply (sum_le_sum fun l (_ : l ∈ S) ↦ hpoint (latticePoint T l)).trans
    rw [← mul_sum, mul_assoc (D ^ 2 * I), ← hnorm]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  exact ⟨summable_of_sum_le (fun l ↦ sq_nonneg _) hfinite,
    Real.tsum_le_of_sum_le (fun l ↦ sq_nonneg _) hfinite⟩

end ShallowSobolev
