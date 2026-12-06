module

public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Allocation of widths among dyadic Fourier bands

For the allocation in Section 2, take `a = 2 ^ d` and `b = 2 ^ (s / p)`.
At level `j ≤ J` the width is `a ^ j * b ^ (J - j)`.
-/

@[expose] public noncomputable section

namespace ShallowSobolev

open Finset

def bandWidth (a b : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ range (J + 1), a ^ j * b ^ (J - j)

theorem bandWidth_mul_sub (a b : ℝ) (J : ℕ) :
    bandWidth a b J * (a - b) = a ^ (J + 1) - b ^ (J + 1) := by
  simpa [bandWidth] using geom_sum₂_mul a b (J + 1)

theorem bandWidth_subcritical {a b : ℝ} (hb : 0 ≤ b) (h : b < a) (J : ℕ) :
    a ^ J ≤ bandWidth a b J ∧ bandWidth a b J ≤ a / (a - b) * a ^ J := by
  have ha := hb.trans h.le
  constructor
  · simpa [bandWidth] using single_le_sum
      (f := fun j ↦ a ^ j * b ^ (J - j)) (fun j _ ↦ by positivity)
      (mem_range_succ_iff.mpr (le_refl J))
  · rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h), bandWidth_mul_sub, ← pow_succ']
    exact sub_le_self _ (pow_nonneg hb _)

theorem bandWidth_critical (a : ℝ) (J : ℕ) :
    bandWidth a a J = ((J : ℝ) + 1) * a ^ J := by
  simpa [bandWidth] using geom_sum₂_self a (J + 1)

theorem bandWidth_supercritical {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (J : ℕ) :
    b ^ J ≤ bandWidth a b J ∧ bandWidth a b J ≤ b / (b - a) * b ^ J := by
  have hb := ha.trans h.le
  constructor
  · simpa [bandWidth] using single_le_sum
      (f := fun j ↦ a ^ j * b ^ (J - j)) (fun j _ ↦ by positivity)
      (show 0 ∈ range (J + 1) by simp)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h), ← pow_succ']
    have he := bandWidth_mul_sub a b J
    nlinarith [pow_nonneg ha (J + 1)]

/-- Squared errors from the retained bands and the discarded tail have the same Sobolev
prefactor. The index set can contain arbitrarily many levels above `J`. -/
theorem allocated_sq_error_le (I : Finset ℕ) (J p : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (energy : ℕ → ℝ) (henergy : ∀ j ∈ I, 0 ≤ energy j) :
    (∑ j ∈ I, energy j / (b ^ (J - j)) ^ (2 * p)) ≤
      (∑ j ∈ I, energy j * (b ^ j) ^ (2 * p)) / (b ^ J) ^ (2 * p) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  rw [Finset.sum_div]
  apply sum_le_sum
  intro j hj
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb (by omega)) _) (henergy j hj)

end ShallowSobolev
