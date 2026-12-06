module

public import ShallowSobolev.ConeMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Compact primitives of weighted offset polynomials

A polynomial times a power of the section radius has a primitive of the same
form, with one extra power, exactly when its integral vanishes. Iteration turns
the low offset moments into compact primitives for angular differentiation.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set Filter
open scoped Topology

namespace ShallowSobolev

def positivePower (s x : ℝ) : ℝ := (max x 0) ^ s

theorem continuous_positivePower {s : ℝ} (hs : 0 ≤ s) : Continuous (positivePower s) :=
  ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hs)

theorem hasDerivAt_positivePower {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (positivePower (s + 1)) ((s + 1) * positivePower s x) x := by
  apply hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun t ↦ (s + 1) * positivePower s t)
  · intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have he : positivePower (s + 1) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds h] with t ht
        simp [positivePower, max_eq_right ht.le, Real.zero_rpow (by positivity : s + 1 ≠ 0)]
      rw [show (s + 1) * positivePower s y = 0 by
        simp [positivePower, max_eq_right h.le, Real.zero_rpow hs.ne']]
      exact (hasDerivAt_const y 0).congr_of_eventuallyEq he
    · have he : positivePower (s + 1) =ᶠ[𝓝 y] fun t ↦ t ^ (s + 1) := by
        filter_upwards [lt_mem_nhds h] with t ht
        simp [positivePower, max_eq_left ht.le]
      simpa [positivePower, max_eq_left h.le] using
        (Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl hy)).congr_of_eventuallyEq he
  · exact (continuous_positivePower (by linarith)).continuousAt
  · exact (continuous_const.mul (continuous_positivePower hs.le)).continuousAt

theorem contDiff_positivePower {s : ℝ} (N : ℕ) (hs : (N : ℝ) < s) :
    ContDiff ℝ N (positivePower s) := by
  induction N generalizing s with
  | zero => exact contDiff_zero.mpr (continuous_positivePower (by simpa using hs.le))
  | succ N ih =>
    have hn : (N : ℝ) < s - 1 := by push_cast at hs; linarith
    have hp : 0 < s - 1 := lt_of_le_of_lt (Nat.cast_nonneg N) hn
    have hd (x : ℝ) : HasDerivAt (positivePower s) (s * positivePower (s - 1) x) x := by
      simpa using hasDerivAt_positivePower hp x
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (positivePower s) = (fun x ↦ s * positivePower (s - 1) x) from
      funext fun x ↦ (hd x).deriv]
    exact contDiff_const.mul (ih hn)

def weightedOffset (s : ℝ) (P : Polynomial ℝ) (b : ℝ) : ℝ :=
  positivePower s (1 - b ^ 2) * P.eval b

theorem continuous_weightedOffset {s : ℝ} (hs : 0 ≤ s) (P : Polynomial ℝ) :
    Continuous (weightedOffset s P) :=
  ((continuous_positivePower hs).comp (continuous_const.sub (continuous_id.pow 2))).mul (continuous_iff_continuousAt.mpr fun b ↦ (P.hasDerivAt b).continuousAt)

theorem compact_weightedOffset {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) :
    HasCompactSupport (weightedOffset s P) := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) isClosed_Icc
  intro x hx
  have h : 1 - x ^ 2 ≤ 0 := by
    rcases not_and_or.mp hx with hn | hn
    · nlinarith [sq_nonneg (x + 1), lt_of_not_ge hn]
    · nlinarith [sq_nonneg (x - 1), lt_of_not_ge hn]
  simp [weightedOffset, positivePower, max_eq_right h, Real.zero_rpow hs.ne']

theorem integrable_weightedOffset {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) :
    Integrable (weightedOffset s P) :=
  (continuous_weightedOffset hs.le P).integrable_of_hasCompactSupport (compact_weightedOffset hs P)

/-- Differentiating a weighted polynomial lowers the exponent and changes its polynomial. -/
def offsetDifferential (s : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  (1 - X ^ 2) * P.derivative - C (2 * (s + 1)) * X * P

theorem hasDerivAt_weightedOffset {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) (b : ℝ) :
    HasDerivAt (weightedOffset (s + 1) P) (weightedOffset s (offsetDifferential s P) b) b := by
  have hg := (hasDerivAt_positivePower hs (1 - b ^ 2)).comp b
    ((hasDerivAt_const b 1).sub (hasDerivAt_pow 2 b))
  convert (hg.mul (P.hasDerivAt b)) using 1
  · rfl
  change positivePower s (1 - b ^ 2) * (offsetDifferential s P).eval b = _
  simp only [offsetDifferential, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C,
    Function.comp_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub]
  by_cases hx : 0 < 1 - b ^ 2
  · simp only [positivePower, max_eq_left hx.le, Real.rpow_add_one hx.ne']
    ring
  · have hz := le_of_not_gt hx
    simp [positivePower, max_eq_right hz, Real.zero_rpow hs.ne',
      Real.zero_rpow (by positivity : s + 1 ≠ 0)]

private theorem offsetDifferential_add (s : ℝ) (P Q : Polynomial ℝ) :
    offsetDifferential s (P + Q) = offsetDifferential s P + offsetDifferential s Q := by
  simp only [offsetDifferential, derivative_add]
  ring

private theorem offsetDifferential_scale (s c : ℝ) (P : Polynomial ℝ) :
    offsetDifferential s (C c * P) = C c * offsetDifferential s P := by
  simp only [offsetDifferential, derivative_C_mul]
  ring

/-- Polynomial division by the weighted derivative has a constant remainder. -/
theorem weighted_polynomial_division {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, ∃ c : ℝ, P = offsetDifferential s Q + C c := by
  let D := offsetDifferential s
  have he (n : ℕ) : ∃ Q : Polynomial ℝ, ∃ c : ℝ, X ^ n = D Q + C c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        exact ⟨0, 1, by simp [D, offsetDifferential]⟩
      | succ n =>
        let a := (n : ℝ) + 2 * (s + 1)
        have ha : a ≠ 0 := by dsimp [a]; positivity
        have hd : D (X ^ n) = C (n : ℝ) * X ^ (n - 1) - C a * X ^ (n + 1) := by
          cases n with
          | zero => simp [D, offsetDifferential, a]
          | succ n =>
            dsimp only [D, offsetDifferential, a]
            rw [derivative_X_pow, map_add]
            simp only [Nat.add_one_sub_one, pow_succ]
            ring
        obtain ⟨Q, c, hq⟩ := ih (n - 1) (by omega)
        refine ⟨C a⁻¹ * (C (n : ℝ) * Q - X ^ n), a⁻¹ * n * c, ?_⟩
        have hsub (U V : Polynomial ℝ) : D (U - V) = D U - D V := by
          simp only [D, offsetDifferential, derivative_sub]
          ring
        have hscale (z : ℝ) (V : Polynomial ℝ) : D (C z * V) = C z * D V :=
          offsetDifferential_scale s z V
        rw [hscale, hsub, hscale, hd, hq, map_mul, map_mul]
        have hi : C a⁻¹ * C a = (1 : Polynomial ℝ) := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
        linear_combination (norm := ring) -(X ^ (n + 1) : Polynomial ℝ) * hi
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨U, c, hc⟩ := hP
    obtain ⟨V, e, he⟩ := hQ
    exact ⟨U + V, c + e, by rw [offsetDifferential_add, map_add, hc, he]; ring⟩
  | monomial n c =>
    obtain ⟨Q, a, ha⟩ := he n
    exact ⟨C c * Q, c * a, by rw [← C_mul_X_pow_eq_monomial, ha, offsetDifferential_scale, map_mul]; ring⟩

/-- A mean-zero weighted offset has a compact primitive with one extra power of
the section radius. -/
theorem weightedOffset_primitive {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ)
    (hm : ∫ b, weightedOffset s P b = 0) :
    ∃ Q : Polynomial ℝ, P = offsetDifferential s Q := by
  obtain ⟨Q, c, hQ⟩ := weighted_polynomial_division hs P
  have hd := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
    (hasDerivAt_weightedOffset hs Q) (integrable_weightedOffset hs _) (integrable_weightedOffset (by linarith) _)
  have he (b : ℝ) : weightedOffset s P b =
      weightedOffset s (offsetDifferential s Q) b + c * weightedOffset s 1 b := by
    simp only [hQ, weightedOffset, eval_add, eval_C, eval_one]
    ring
  simp only [he] at hm
  rw [integral_add (integrable_weightedOffset hs _) ((integrable_weightedOffset hs 1).const_mul c),
    integral_const_mul, hd, zero_add] at hm
  have hp : 0 < ∫ b, weightedOffset s 1 b := by
    apply (continuous_weightedOffset hs.le 1).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0) (compact_weightedOffset hs 1)
    · intro x
      simp only [weightedOffset, eval_one, mul_one, positivePower]
      exact Real.rpow_nonneg (le_max_right ..) _
    · simp [weightedOffset, positivePower]
  rcases mul_eq_zero.mp hm with hc | hc
  · exact ⟨Q, by simpa [hc] using hQ⟩
  · exact (hp.ne' hc).elim

theorem weightedOffset_moment_integrable {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) (j : ℕ) :
    Integrable (fun b : ℝ ↦ b ^ j * weightedOffset s P b) :=
  ((continuous_id.pow j).mul (continuous_weightedOffset hs.le P)).integrable_of_hasCompactSupport
    (compact_weightedOffset hs P).mul_left

/-- Integrating by parts transfers all the remaining zero moments to the primitive. -/
theorem weightedOffset_primitive_moment {s : ℝ} (hs : 0 < s) (Q : Polynomial ℝ) (j : ℕ) :
    (∫ b : ℝ, b ^ (j + 1) * weightedOffset s (offsetDifferential s Q) b) =
      -((j + 1 : ℕ) : ℝ) * ∫ b : ℝ, b ^ j * weightedOffset (s + 1) Q b := by
  let F := weightedOffset (s + 1) Q
  let G := weightedOffset s (offsetDifferential s Q)
  have h (b : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ (j+1) * F x)
      (((j+1 : ℕ) : ℝ) * (b ^ j * F b) + b ^ (j+1) * G b) b := by
    simpa only [Pi.mul_def, Nat.add_one_sub_one, mul_assoc, F, G] using!
      (hasDerivAt_pow (j + 1) b).mul (hasDerivAt_weightedOffset hs Q b)
  have hf := weightedOffset_moment_integrable (show 0 < s + 1 by linarith) Q j
  have hg := weightedOffset_moment_integrable hs (offsetDifferential s Q) (j + 1)
  have hz := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable h
    ((hf.const_mul ((j+1 : ℕ) : ℝ)).add hg) (weightedOffset_moment_integrable (by linarith) Q (j+1))
  change (∫ b : ℝ, ((j+1 : ℕ) : ℝ) * (b ^ j * F b) + b ^ (j+1) * G b) = 0 at hz
  rw [integral_add (hf.const_mul _) hg, integral_const_mul] at hz
  change _ = -((j + 1 : ℕ) : ℝ) * ∫ b : ℝ, b ^ j * F b
  change (∫ b : ℝ, b ^ (j+1) * G b) = _
  linarith

private theorem weightedOffset_primitive_parity {s : ℝ} (hs : 0 < s) (Q : Polynomial ℝ) (e : ℝ)
    (hp : ∀ b, weightedOffset s (offsetDifferential s Q) (-b) =
      e * weightedOffset s (offsetDifferential s Q) b) (b : ℝ) :
    weightedOffset (s + 1) Q (-b) = -e * weightedOffset (s + 1) Q b := by
  let F := weightedOffset (s + 1) Q
  let G := weightedOffset s (offsetDifferential s Q)
  have hd (x : ℝ) : HasDerivAt F (G x) x := hasDerivAt_weightedOffset hs Q x
  have hzero (x : ℝ) : HasDerivAt (fun y ↦ F (-y) + e * F y) 0 x := by
    have hneg := (hd (-x)).comp x (hasDerivAt_neg x)
    have h := hneg.add ((hd x).const_mul e)
    change HasDerivAt (fun y ↦ F (-y) + e * F y) (G (-x) * (-1) + e * G x) x at h
    simpa only [show G (-x) = e * G x from hp x, mul_neg_one, neg_add_cancel] using h
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (1 : ℝ)) (b := b) (fun x _ ↦ hzero x) (intervalIntegrable_const)
  have h₁ : F 1 = 0 := by simp [F, weightedOffset, positivePower, Real.zero_rpow (by positivity : s+1 ≠ 0)]
  have h₂ : F (-1) = 0 := by simp [F, weightedOffset, positivePower, Real.zero_rpow (by positivity : s+1 ≠ 0)]
  simp only [intervalIntegral.integral_zero, h₁, h₂, mul_zero, add_zero, sub_zero] at hc
  change F (-b) = -e * F b
  linarith

/-- A weighted polynomial of parity N whose first N moments vanish has an even
compact primitive of order N. Its weight gains exactly N powers. -/
theorem weightedOffset_even_primitive {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) (N : ℕ)
    (hm : ∀ j < N, ∫ b : ℝ, b ^ j * weightedOffset s P b = 0)
    (hp : ∀ b, weightedOffset s P (-b) = (-1 : ℝ) ^ N * weightedOffset s P b) :
    ∃ Q : Polynomial ℝ, Function.Even (weightedOffset (s + N) Q) ∧
      (deriv^[N]) (weightedOffset (s + N) Q) = weightedOffset s P := by
  induction N generalizing s P with
  | zero =>
    exact ⟨P, fun b ↦ by simpa using hp b, by simp⟩
  | succ N ih =>
    have hmean : (∫ b, weightedOffset s P b) = 0 := by simpa using hm 0 (by omega)
    obtain ⟨Q, hQ⟩ := weightedOffset_primitive hs P hmean
    subst P
    have hnext (j : ℕ) (hj : j < N) : (∫ b : ℝ, b ^ j * weightedOffset (s + 1) Q b) = 0 := by
      have h := weightedOffset_primitive_moment hs Q j
      rw [hm (j+1) (by omega)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)))
    have hpar (b : ℝ) : weightedOffset (s + 1) Q (-b) = (-1 : ℝ) ^ N * weightedOffset (s + 1) Q b := by
      simpa only [pow_succ, mul_neg_one, neg_neg] using weightedOffset_primitive_parity hs Q _ hp b
    obtain ⟨R, he, hd⟩ := ih (by linarith) Q hnext hpar
    have heq : s + ((N + 1 : ℕ) : ℝ) = s + 1 + N := by push_cast; ring
    refine ⟨R, heq ▸ he, ?_⟩
    rw [heq, Function.iterate_succ_apply', hd]
    exact funext fun x ↦ (hasDerivAt_weightedOffset hs Q x).deriv

end ShallowSobolev
