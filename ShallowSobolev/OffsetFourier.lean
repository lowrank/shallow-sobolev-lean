module

public import ShallowSobolev.OffsetBernstein
public import ShallowSobolev.RadonNorm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Fractional Fourier estimates for the offset window

Plancherel and the derivative estimate bound the low and high frequencies of a
windowed polynomial. Splitting at its degree retains the fractional exponent.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Real Polynomial
open scoped ENNReal InnerProductSpace

namespace ShallowSobolev

theorem fourier_plancherel_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    (∫ x, ‖(𝓕 f) x‖^2) = ∫ x, ‖f x‖^2 := by
  have hnorm (g : Lp ℂ 2 (volume : Measure E)) : (∫ x, ‖g x‖^2) = ‖g‖^2 := by
    apply Complex.ofReal_injective
    calc
      _ = ∫ x, ⟪g x, g x⟫_ℂ := by simp only [← integral_complex_ofReal, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      _ = _ := by simpa only [Complex.ofReal_pow] using! (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g)
  let F := h₂.toLp f
  calc
    _ = ∫ x, ‖(𝓕 F : Lp ℂ 2 volume) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [fourier_L2_eq_integral_ae hf h₂] with x hx using by rw [← hx]
    _ = ‖F‖^2 := by rw [hnorm, Lp.norm_fourier_eq]
    _ = _ := by
      rw [← hnorm]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx using by rw [← hx]

theorem compact_iterated_deriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem iterated_deriv_complexify {f : ℝ → ℝ} (n : ℕ) (hf : ContDiff ℝ n f) :
    iteratedDeriv n (fun x ↦ (f x : ℂ)) = fun x ↦ (((deriv^[n]) f x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (hf.of_le (by exact_mod_cast Nat.le_succ n)), Function.iterate_succ_apply']
    funext x
    have h := (hf.differentiable_iteratedDeriv' n x).hasDerivAt.ofReal_comp.deriv
    simpa only [iteratedDeriv_eq_iterate] using h

/-- The exact squared Fourier moment of a compactly supported real function. -/
theorem offset_fourier_moment {f : ℝ → ℝ} (n : ℕ) (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    let F (x : ℝ) : ℂ := f x
    Integrable (fun ξ : ℝ ↦ ((2*π*|ξ|)^n * ‖(𝓕 F) ξ‖)^2) ∧
    (∫ ξ : ℝ, ((2*π*|ξ|)^n * ‖(𝓕 F) ξ‖)^2) = ∫ x, ((deriv^[n]) f x)^2 := by
  let F (x : ℝ) : ℂ := f x
  have hd : ContDiff ℝ n F := Complex.ofRealCLM.contDiff.comp hf
  have hk : HasCompactSupport F := hc.comp_left (g := Complex.ofRealCLM) rfl
  have hd' (j : ℕ) (hj : j ≤ n) : Continuous (iteratedDeriv j F) :=
    hd.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hi (j : ℕ) (hj : j ≤ n) : Integrable (iteratedDeriv j F) :=
    (hd' j hj).integrable_of_hasCompactSupport (compact_iterated_deriv hk j)
  have hm := (hd' n le_rfl).memLp_of_hasCompactSupport (μ := volume) (p := 2) (compact_iterated_deriv hk n)
  have he (ξ : ℝ) : ‖𝓕 (iteratedDeriv n F) ξ‖ = (2*π*|ξ|)^n * ‖(𝓕 F) ξ‖ := by
    rw [Real.fourier_iteratedDeriv hd (fun j hj ↦ hi j (by exact_mod_cast hj)) le_rfl, norm_smul, norm_pow]
    simp [abs_of_nonneg pi_nonneg]
  have hreal (x : ℝ) : ‖iteratedDeriv n F x‖ ^ 2 = ((deriv^[n]) f x)^2 := by
    rw [show iteratedDeriv n F = _ from iterated_deriv_complexify n hf]
    simp [Real.norm_eq_abs]
  dsimp only
  have hae := fourier_L2_eq_integral_ae (hi n le_rfl) hm
  have hmem := (Lp.memLp (𝓕 (hm.toLp _))).ae_eq hae
  refine ⟨?_, ?_⟩
  · simpa only [he] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  · simpa only [he, hreal] using fourier_plancherel_sq (hi n le_rfl) hm

/-- Pointwise derivative multiplier for a compactly supported offset. -/
theorem offset_derivative_fourier_norm {f : ℝ → ℝ} (n : ℕ) (hf : ContDiff ℝ n f) (hc : HasCompactSupport f)
    (ξ : ℝ) :
    ‖𝓕 (fun b : ℝ ↦ (((deriv^[n]) f b : ℝ) : ℂ)) ξ‖ =
      (2*π*|ξ|)^n * ‖𝓕 (fun b : ℝ ↦ (f b : ℂ)) ξ‖ := by
  let F (x : ℝ) : ℂ := f x
  have hd : ContDiff ℝ n F := Complex.ofRealCLM.contDiff.comp hf
  have hk : HasCompactSupport F := hc.comp_left (g := Complex.ofRealCLM) rfl
  have hi (j : ℕ) (hj : j ≤ n) : Integrable (iteratedDeriv j F) :=
    (hd.continuous_iteratedDeriv j (by exact_mod_cast hj)).integrable_of_hasCompactSupport (compact_iterated_deriv hk j)
  rw [← iterated_deriv_complexify n hf, Real.fourier_iteratedDeriv hd (fun j hj ↦ hi j (by exact_mod_cast hj)) le_rfl,
    norm_smul, norm_pow]
  simp [F, abs_of_nonneg pi_nonneg]

private theorem split_weight {a q : ℝ} {N : ℕ} (ha : 0 ≤ a) (hN : a ≤ 2*(N:ℝ)) (hq : 1 ≤ q) (x : ℝ) :
    (1+|x|)^a ≤ (2*q)^a * (1+(|x|/q)^(2*N)) := by
  have hpos := zero_lt_one.trans_le hq
  have ht : 0 ≤ (|x|/q)^(2*N) := by positivity
  by_cases hx : |x| ≤ q
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1+|x| ≤ 2*q) ha).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  · have hh : 1 ≤ |x|/q := (one_le_div hpos).mpr (le_of_not_ge hx)
    have he : (|x|/q)^a ≤ (|x|/q)^(2*N) := by
      rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hh
      simpa using hN
    have hv : 1+|x| ≤ 2*q*(|x|/q) := by field_simp; nlinarith
    calc
      _ ≤ (2*q*(|x|/q))^a := Real.rpow_le_rpow (by positivity) hv ha
      _ = (2*q)^a * (|x|/q)^a := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem compact_fourier_band {f : ℝ → ℝ} (N : ℕ) {a q : ℝ} (ha : 0 ≤ a)
    (hN : a ≤ 2*(N:ℝ)) (hq : 1 ≤ q) (hf : ContDiff ℝ N f) (hc : HasCompactSupport f) :
    let F (x : ℝ) : ℂ := f x
    Integrable (fun ξ : ℝ ↦ (1+|ξ|)^a * ‖(𝓕 F) ξ‖^2) ∧
    (∫ ξ : ℝ, (1+|ξ|)^a * ‖(𝓕 F) ξ‖^2) ≤
      (2*q)^a * ((∫ x, f x ^ 2) + (q^(2*N))⁻¹ * ∫ x, ((deriv^[N]) f x)^2) := by
  let F (x : ℝ) : ℂ := f x
  let W (ξ : ℝ) := ‖(𝓕 F) ξ‖^2
  let D (ξ : ℝ) := ((2*π*|ξ|)^N * ‖(𝓕 F) ξ‖)^2
  let M := (2*q)^a
  let U (ξ : ℝ) := (1+|ξ|)^a * W ξ
  have hp := zero_lt_one.trans_le hq
  have hM : 0 ≤ M := by unfold M; positivity
  have hF : Integrable F := (Complex.continuous_ofReal.comp hf.continuous).integrable_of_hasCompactSupport
    (hc.comp_left (g := Complex.ofRealCLM) rfl)
  have hcont : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hF
  have hu : Continuous U :=
    ((continuous_const.add continuous_abs).rpow_const (fun ξ ↦ Or.inr ha)).mul (hcont.norm.pow 2)
  obtain ⟨hWi, hWe⟩ := offset_fourier_moment 0 (hf.of_le zero_le) hc
  simp only [pow_zero, one_mul, Function.iterate_zero_apply] at hWi hWe
  obtain ⟨hDi, hDe⟩ := offset_fourier_moment N hf hc
  have hdom (ξ : ℝ) : U ξ ≤ M * (W ξ + (q^(2*N))⁻¹ * D ξ) := by
    have hb : |ξ| ≤ 2*π*|ξ| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
    have hd : |ξ|^(2*N) * W ξ ≤ D ξ := by
      dsimp only [D, W]
      rw [mul_pow, ← pow_mul, Nat.mul_comm N 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb _) (sq_nonneg _)
    calc
      _ ≤ M * (1+(|ξ|/q)^(2*N)) * W ξ :=
        mul_le_mul_of_nonneg_right (split_weight ha hN hq ξ) (sq_nonneg _)
      _ = M * (W ξ + (q^(2*N))⁻¹ * (|ξ|^(2*N)*W ξ)) := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
  have hI : Integrable (fun ξ ↦ M * (W ξ + (q^(2*N))⁻¹ * D ξ)) :=
    (hWi.add (hDi.const_mul _)).const_mul _
  have hUi : Integrable U := hI.mono' hu.aestronglyMeasurable (.of_forall fun ξ ↦ by
    rw [Real.norm_of_nonneg (show 0 ≤ U ξ by dsimp [U,W]; positivity)]; exact hdom ξ)
  refine ⟨hUi, (integral_mono hUi hI hdom).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hWi (hDi.const_mul _), integral_const_mul, hDe, hWe]

/-- A real offset polynomial of degree at most Q, with a sufficiently high fixed
window, has fractional squared Fourier energy bounded by C (Q+1)^a times
its angular squared norm. The constant is uniform in Q and in the polynomial. -/
theorem weightedOffset_fourier_band (N : ℕ) {σ a : ℝ} (hσ : (N:ℝ) < σ)
    (ha : 0 ≤ a) (hN : a ≤ 2*(N:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (P : ℝ[X]), P.natDegree ≤ Q →
      let F (x : ℝ) : ℂ := weightedOffset σ P x
      Integrable (fun ξ : ℝ ↦ (1+|ξ|)^a * ‖(𝓕 F) ξ‖^2) ∧
      (∫ ξ : ℝ, (1+|ξ|)^a * ‖(𝓕 F) ξ‖^2) ≤ C * ((Q:ℝ)+1)^a * angleEnergy P := by
  let A := 2 * ((1+2*(N:ℝ))^2 + (2*σ)^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨(2:ℝ)^a * (1+A^N), by positivity, fun Q P hP ↦ ?_⟩
  let q : ℝ := Q+1
  let f := weightedOffset σ P
  have hq : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) Q]
  have hpos := zero_lt_one.trans_le hq
  have hσ' := lt_of_le_of_lt (Nat.cast_nonneg N) hσ
  have hf : ContDiff ℝ N f := ((contDiff_positivePower N hσ).comp
    (contDiff_const.sub (contDiff_id.pow 2))).mul (by exact_mod_cast P.contDiff_aeval (R := ℝ) N)
  obtain ⟨hi, he⟩ := compact_fourier_band N ha hN hq hf (compact_weightedOffset hσ' P)
  have hE : 0 ≤ angleEnergy P := intervalIntegral.integral_nonneg pi_pos.le (fun _ _ ↦ sq_nonneg _)
  have h₀ : (∫ x, (f x)^2) ≤ angleEnergy P := by
    simpa [f] using weightedOffset_band_derivatives hP 0 hσ'
  have hder := weightedOffset_band_derivatives hP N (sub_pos.mpr hσ)
  rw [sub_add_cancel] at hder
  have h₁ : (∫ x, ((deriv^[N]) f x)^2) ≤ q^(2*N) * (A^N * angleEnergy P) := by
    have hdeg : ((Q + 2*N : ℕ) : ℝ) ≤ (1+2*(N:ℝ))*q := by
      push_cast
      dsimp [q]; nlinarith only [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]
    have hσq : 2*σ ≤ 2*σ*q := le_mul_of_one_le_right (by positivity) hq
    have hb : 2 * (((Q+2*N : ℕ) : ℝ)^2 + (2*σ)^2) ≤ A*q^2 := by
      calc
        _ ≤ 2 * (((1+2*(N:ℝ))*q)^2 + (2*σ*q)^2) := by gcongr
        _ = _ := by dsimp [A]; ring
    apply hder.trans
    calc
      _ ≤ (A*q^2)^N * angleEnergy P :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb N) hE
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have hscaled := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (q^(2*N))⁻¹)
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ hpos.ne')] at hscaled
  refine ⟨hi, he.trans ?_⟩
  calc
    _ ≤ (2*q)^a * (angleEnergy P + A^N * angleEnergy P) :=
      mul_le_mul_of_nonneg_left (add_le_add h₀ hscaled) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hpos.le]; dsimp only [q]; ring

end ShallowSobolev
