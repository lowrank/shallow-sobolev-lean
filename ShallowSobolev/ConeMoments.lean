module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Offset moments of the Chebyshev carrier

After the substitution b = cos t the Jacobian contributes one power of sin t.
The remaining weight is a polynomial in cos t. Its degree and parity determine
exactly which moments vanish before Radon inversion.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real

namespace ShallowSobolev

private theorem cosine_moment_zero (j m : ℕ) (hm : j < m ∨ j % 2 ≠ m % 2) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ j * Real.cos (m * t) = 0 := by
  induction j generalizing m with
  | zero =>
    have hpos : m ≠ 0 := by omega
    have hr : (m : ℝ) ≠ 0 := by exact_mod_cast hpos
    simp only [pow_zero, one_mul, intervalIntegral.integral_comp_mul_left Real.cos hr,
      integral_cos, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, sub_zero, smul_zero]
  | succ j ih =>
    cases m with
    | zero =>
      have h := ih 1 (by omega)
      simpa [pow_succ] using h
    | succ m =>
      have h₁ := ih m (by omega)
      have h₂ := ih (m + 2) (by omega)
      have htr (t : ℝ) :
          Real.cos t ^ (j + 1) * Real.cos ((m + 1 : ℕ) * t) =
            (Real.cos t ^ j * Real.cos (m * t) + Real.cos t ^ j * Real.cos ((m + 2 : ℕ) * t)) / 2 := by
        have hh := Real.two_mul_cos_mul_cos (((m : ℝ) + 1) * t) t
        rw [show ((m : ℝ) + 1) * t - t = m * t by ring,
          show ((m : ℝ) + 1) * t + t = (m + 2) * t by ring] at hh
        push_cast
        rw [pow_succ, ← mul_add, ← hh]
        ring
      simp only [htr, intervalIntegral.integral_div]
      rw [intervalIntegral.integral_add]
      · rw [h₁, h₂]
        norm_num
      all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem windowed_cosine_moment (j L m : ℕ) (hm : j + 2 * L < m ∨ j % 2 ≠ m % 2) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ j * (1 - Real.cos t ^ 2) ^ L *
      Real.cos (m * t) = 0 := by
  induction L generalizing j with
  | zero => simpa only [pow_zero, mul_one] using cosine_moment_zero j m (by simpa using hm)
  | succ L ih =>
    have h₁ := ih j (by omega)
    have h₂ := ih (j+2) (by omega)
    have ht (t : ℝ) : Real.cos t ^ j * (1 - Real.cos t ^ 2) ^ (L+1) * Real.cos (m * t) =
        Real.cos t ^ j * (1 - Real.cos t ^ 2) ^ L * Real.cos (m * t) -
        Real.cos t ^ (j+2) * (1 - Real.cos t ^ 2) ^ L * Real.cos (m * t) := by
      rw [pow_succ, pow_add]
      ring
    simp only [ht]
    rw [intervalIntegral.integral_sub]
    · rw [h₁, h₂, sub_self]
    all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The offset part of a symmetrized carrier at frequency m, extended by zero. -/
def offsetCarrier (L m : ℕ) (b : ℝ) : ℝ :=
  Real.sqrt (1 - b ^ 2) ^ (2 * L + 1) * Real.cos (m * Real.arccos b)

theorem offsetCarrier_continuous (L m : ℕ) : Continuous (offsetCarrier L m) := by
  unfold offsetCarrier
  fun_prop

theorem offsetCarrier_zero {L m : ℕ} {b : ℝ} (hb : 1 ≤ |b|) : offsetCarrier L m b = 0 := by
  have hs : 1 - b ^ 2 ≤ 0 := by
    have hh := pow_le_pow_left₀ zero_le_one hb 2
    rw [sq_abs, one_pow] at hh
    linarith
  simp [offsetCarrier, Real.sqrt_eq_zero_of_nonpos hs]

theorem offsetCarrier_moment (j L m : ℕ) (hm : j + 2 * L + 2 < m ∨ j % 2 ≠ m % 2) :
    ∫ b in (-1 : ℝ)..1, b ^ j * offsetCarrier L m b = 0 := by
  let g (b : ℝ) := b ^ j * offsetCarrier L m b
  have hg : Continuous g := (continuous_id.pow j).mul (offsetCarrier_continuous L m)
  have hc := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi) (fun t _ ↦ Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn hg
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hc
  have eqn : (∫ t in (0 : ℝ)..Real.pi, (g ∘ Real.cos) t * -Real.sin t) =
      -(∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ j * (1 - Real.cos t ^ 2) ^ (L+1) * Real.cos (m * t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have hy := Real.sin_nonneg_of_mem_Icc ht
    have hsq : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    simp only [Function.comp_apply, g, offsetCarrier, Real.arccos_cos ht.1 ht.2, hsq,
      Real.sqrt_sq hy]
    ring
  have hz := windowed_cosine_moment j (L + 1) m (by omega)
  rw [hz, neg_zero] at eqn
  change (∫ b in (-1 : ℝ)..1, g b) = 0
  linarith

theorem offsetCarrier_line_moment (j L m : ℕ) (hm : j + 2 * L + 2 < m ∨ j % 2 ≠ m % 2) :
    ∫ b : ℝ, b ^ j * offsetCarrier L m b = 0 := by
  have hh (b : ℝ) (hb : b ∉ Ioc (-1 : ℝ) 1) : b ^ j * offsetCarrier L m b = 0 := by
    rw [offsetCarrier_zero (by
      rcases le_or_gt b (-1) with h | h
      · exact (show 1 ≤ -b by linarith).trans (neg_le_abs b)
      · exact (le_of_not_ge fun h' ↦ hb ⟨h, h'⟩).trans (le_abs_self b)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact offsetCarrier_moment j L m hm

end ShallowSobolev
