module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-! # The heavy and light cell estimates of Section 3

In a cell containing `N` nodes take `x j = qⱼ^(d-1)` and
`α = (k + 1) - 1/2`. Summing the frequencies *before* squaring is the step that
keeps the final cost linear in the number of nodes.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace ShallowSobolev

theorem geometric_sum_le {ι : Type*} [LinearOrder ι] (I : Finset ι) (w : ι → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hw : ∀ i ∈ I, w i ≤ L)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * w i ≤ w j) :
    ∑ i ∈ I, w i ≤ 2 * L := by
  classical
  induction I using Finset.induction_on_max generalizing L with
  | empty => simpa using hL
  | insert j I hj ih =>
    have hjI : j ∉ I := fun h ↦ (lt_irrefl j) (hj j h)
    have htop := hw j (mem_insert_self ..)
    have hi (i : ι) (hi : i ∈ I) : w i ≤ L / 2 := by
      have h := hsep i (mem_insert_of_mem hi) j (mem_insert_self ..) (hj i hi)
      linarith
    have H := ih (by positivity : 0 ≤ L / 2) hi (fun i hi j hj ↦
      hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [sum_insert hjI]
    linarith

/-- Both geometric sums for a single nonempty cell, with constant two. -/
theorem two_cell_sums (I : Finset ℕ) (x : ℕ → ℝ) {α N V B : ℝ}
    (hα : 1 ≤ α) (hN : 0 < N) (hV : 0 < V) (hB : 0 < B) (hx : ∀ j ∈ I, 0 < x j)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * x i ≤ x j) :
    (∑ j ∈ I.filter (fun j ↦ B / (V * x j) < N), 1 / (V * x j)) ≤ 2 * (N / B) ∧
    (∑ j ∈ I.filter (fun j ↦ N ≤ B / (V * x j)), x j ^ α) ≤ 2 * (B / (V * N)) ^ α := by
  constructor
  · apply geometric_sum_le (ι := OrderDual ℕ) _ _ (div_nonneg hN.le hB.le)
    · intro j hj
      obtain ⟨hj, h⟩ := mem_filter.mp hj
      rw [div_le_div_iff₀ (mul_pos hV (hx j hj)) hB]
      simpa using ((div_lt_iff₀ (mul_pos hV (hx j hj))).mp h).le
    · intro i hi j hj hij
      obtain ⟨hi, _⟩ := mem_filter.mp hi
      obtain ⟨hj, _⟩ := mem_filter.mp hj
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hV (hx i hi)) (mul_pos hV (hx j hj))]
      nlinarith [mul_le_mul_of_nonneg_left (hsep j hj i hi hij) hV.le]
  · apply geometric_sum_le _ _ (Real.rpow_nonneg (by positivity) _)
    · intro j hj
      obtain ⟨hj, h⟩ := mem_filter.mp hj
      apply Real.rpow_le_rpow (hx j hj).le _ (zero_le_one.trans hα)
      rw [le_div_iff₀ (mul_pos hV hN)]
      nlinarith [(le_div_iff₀ (mul_pos hV (hx j hj))).mp h]
    · intro i hi j hj hij
      obtain ⟨hi, _⟩ := mem_filter.mp hi
      obtain ⟨hj, _⟩ := mem_filter.mp hj
      have h₂ : (2 : ℝ) ≤ 2 ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hα
      calc
        _ ≤ (2 : ℝ) ^ α * (x i) ^ α :=
          mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (hx i hi).le _)
        _ = (2 * x i) ^ α := (Real.mul_rpow (by norm_num) (hx i hi).le).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity [hx i hi]) (hsep i hi j hj hij) (by linarith)

/-- With `e = 2(k+1)-1`, the squared contribution of a light cell is proportional to `N`.
The angular volume factor is common to both sides in the note. -/
theorem light_cell_cost (e : ℕ) {N V B L : ℝ} (hN : 0 < N) (hV : 0 < V) (hB : 0 < B)
    (hL : 0 ≤ L) (h : L ≤ 2 * (B / (V * N)) ^ ((e : ℝ) / 2)) :
    V ^ e * N ^ (e + 1) * L ^ 2 ≤ 4 * B ^ e * N := by
  have hpow : ((B / (V * N)) ^ ((e : ℝ) / 2)) ^ 2 = (B / (V * N)) ^ e := by
    rw [← Real.rpow_natCast ((B / (V * N)) ^ ((e : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ e]
    congr 1
    push_cast
    ring
  calc
    _ ≤ V ^ e * N ^ (e + 1) * (2 * (B / (V * N)) ^ ((e : ℝ) / 2)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hpow, div_pow, mul_pow, pow_succ]; field_simp; norm_num

end ShallowSobolev
