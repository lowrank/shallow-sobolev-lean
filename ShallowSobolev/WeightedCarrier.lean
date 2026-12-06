module

public import ShallowSobolev.ConeInversion

/-! # Supported angular Chebyshev tests

The window ensures that offset differentiation produces no boundary terms.
Low moments and parity place each angular monomial times the differentiated
carrier in the range of the Radon transform on the closed unit ball.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped InnerProductSpace

namespace ShallowSobolev

theorem offsetCarrier_eq_weightedOffset (L m : ℕ) :
    offsetCarrier L m = weightedOffset (L + 1 / 2) (Polynomial.Chebyshev.T ℝ (m : ℤ)) := by
  funext b
  by_cases hb : |b| < 1
  · have hh := abs_lt.mp hb
    have hx : 0 < 1 - b ^ 2 := by
      nlinarith [mul_pos (by linarith : 0 < 1 - b) (by linarith : 0 < 1 + b)]
    have hcos := Polynomial.Chebyshev.T_real_cos (Real.arccos b) (m : ℤ)
    rw [Real.cos_arccos hh.1.le hh.2.le, Int.cast_natCast] at hcos
    simp only [offsetCarrier, weightedOffset, positivePower, max_eq_left hx.le, hcos]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le]
    congr 2
    push_cast
    ring
  · have hh := pow_le_pow_left₀ zero_le_one (le_of_not_gt hb) 2
    rw [sq_abs, one_pow] at hh
    rw [offsetCarrier_zero (le_of_not_gt hb)]
    rw [weightedOffset, positivePower, max_eq_right (by linarith : 1 - b ^ 2 ≤ 0),
      Real.zero_rpow (by positivity), zero_mul]

theorem offsetCarrier_parity (L m : ℕ) (b : ℝ) :
    offsetCarrier L m (-b) = (-1 : ℝ) ^ m * offsetCarrier L m b := by
  simp only [offsetCarrier, neg_sq, Real.arccos_neg, mul_sub, Real.cos_nat_mul_pi_sub]
  ring

private theorem weightedOffset_differential_parity {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ)
    (e : ℝ) (he : ∀ b, weightedOffset (s + 1) P (-b) = e * weightedOffset (s + 1) P b) (b : ℝ) :
    weightedOffset s (offsetDifferential s P) (-b) = -e * weightedOffset s (offsetDifferential s P) b := by
  have h := hasDerivAt_weightedOffset hs P
  have hneg := (h (-b)).comp b (hasDerivAt_neg b)
  change HasDerivAt (fun x ↦ weightedOffset (s+1) P (-x))
    (weightedOffset s (offsetDifferential s P) (-b) * (-1)) b at hneg
  rw [funext he] at hneg
  have hd := hneg.unique ((h b).const_mul e)
  linarith

private theorem weightedOffset_differential_moments {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ)
    (N : ℕ) (hm : ∀ j < N, ∫ b : ℝ, b ^ j * weightedOffset (s + 1) P b = 0) :
    ∀ j < N+1, ∫ b : ℝ, b ^ j * weightedOffset s (offsetDifferential s P) b = 0 := by
  intro j hj
  cases j with
  | zero =>
    simpa only [pow_zero, one_mul] using! MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_weightedOffset hs P) (integrable_weightedOffset hs _)
      (integrable_weightedOffset (by linarith) _)
  | succ j => rw [weightedOffset_primitive_moment hs P j, hm j (by omega), mul_zero]

/-- The first p moments of a compact p-th derivative vanish without a parity
condition on the undifferentiated polynomial. -/
theorem weightedOffset_derivative_moments {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) (p : ℕ) :
    ∃ Q : Polynomial ℝ, (deriv^[p]) (weightedOffset (s+p) P) = weightedOffset s Q ∧
      ∀ j < p, ∫ b : ℝ, b^j * weightedOffset s Q b = 0 := by
  induction p generalizing s with
  | zero => exact ⟨P, by simp, by omega⟩
  | succ p ih =>
    obtain ⟨Q, hd, hm⟩ := ih (show 0 < s+1 by linarith)
    refine ⟨offsetDifferential s Q, ?_, weightedOffset_differential_moments hs Q p hm⟩
    rw [Nat.cast_succ, show s + (p+1) = s+1+p by ring, Function.iterate_succ_apply', hd]
    exact funext fun b ↦ (hasDerivAt_weightedOffset hs Q b).deriv

theorem weightedOffset_derivatives {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) (p N m : ℕ)
    (hm : ∀ j < N, ∫ b : ℝ, b ^ j * weightedOffset (s + p) P b = 0)
    (hp : ∀ b, weightedOffset (s + p) P (-b) = (-1 : ℝ) ^ m * weightedOffset (s + p) P b) :
    ∃ Q : Polynomial ℝ, (deriv^[p]) (weightedOffset (s + p) P) = weightedOffset s Q ∧
      (∀ j < N + p, ∫ b : ℝ, b ^ j * weightedOffset s Q b = 0) ∧
      ∀ b, weightedOffset s Q (-b) = (-1 : ℝ) ^ (m+p) * weightedOffset s Q b := by
  induction p generalizing s with
  | zero => exact ⟨P, by simp, by simpa using hm, by simpa using hp⟩
  | succ p ih =>
    have he : s + ((p+1 : ℕ) : ℝ) = s + 1 + p := by push_cast; ring
    rw [he] at hm hp ⊢
    obtain ⟨Q, hd, hQ, hpar⟩ := ih (by linarith) hm hp
    refine ⟨offsetDifferential s Q, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hd]
      exact funext fun b ↦ (hasDerivAt_weightedOffset hs Q b).deriv
    · exact weightedOffset_differential_moments hs Q (N+p) hQ
    · intro b
      simpa only [Nat.add_succ, pow_succ, mul_neg_one] using
        weightedOffset_differential_parity hs Q _ hpar b

/-- The supported inverse exists for each angular monomial of degree N and
offset mode m in the Fourier cone, after p offset derivatives. -/
theorem supported_chebyshev_cone_mode (h L p m N : ℕ)
    (hw : (h : ℝ) / 2 + p < L + 1 / 2)
    (hcone : N + 2 * L + 2 ≤ m) (hpar : N % 2 = (m + p) % 2)
    (v : Fin N → Space (h+1)) :
    ∃ z : Space (h+1) → ℂ, Continuous z ∧ HasCompactSupport z ∧ MemLp z 2 volume ∧
      (∀ x, 1 < ‖x‖ → z x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ), radonProfile u z b =
        ((∏ i, ⟪(u : Space (h+1)), v i⟫_ℝ : ℝ) : ℂ) * (((deriv^[p]) (offsetCarrier L m) b : ℝ) : ℂ) := by
  let s := (L : ℝ) + 1 / 2 - p
  have hs : (h : ℝ) / 2 < s := by dsimp [s]; linarith
  have hs₀ := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ h / 2) hs
  let P := Polynomial.Chebyshev.T ℝ (m : ℤ)
  have he : weightedOffset (s + p) P = offsetCarrier L m := by
    rw [offsetCarrier_eq_weightedOffset, show s + p = L + 1 / 2 by dsimp [s]; ring]
  obtain ⟨Q, hd, hQ, hp⟩ := weightedOffset_derivatives hs₀ P p N m
    (fun j hj ↦ by rw [he]; exact offsetCarrier_line_moment j L m (Or.inl (by omega)))
    (fun b ↦ by rw [he]; exact offsetCarrier_parity L m b)
  rw [he] at hd
  obtain ⟨z, hz, hk, hi, hsup, hu⟩ := supported_angular_monomial_inverse h N hs Q v
    (fun j hj ↦ hQ j (by omega)) (fun b ↦ by
      rw [hp b, neg_one_pow_eq_pow_mod_two (m+p), neg_one_pow_eq_pow_mod_two N, hpar])
  exact ⟨z, hz, hk, hi, hsup, fun u b ↦ by rw [hd, hu]⟩

end ShallowSobolev
