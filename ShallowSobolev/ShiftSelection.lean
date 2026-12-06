module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Choosing the shifts in the sum of Fourier bands

The shift on each band can be chosen after the preceding ones. Its centered error
has nonpositive inner product with the accumulated error for at least one shift.
The deterministic means are treated by orthogonality in the ambient Fourier space.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace ShallowSobolev

variable {E Θ ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ]

private theorem centered_shifts (I : Finset ι) (e : ι → Θ → E) (h : ι → ℝ) (r : E)
    (hi : ∀ i ∈ I, Integrable (e i) μ) (hz : ∀ i ∈ I, ∫ θ, e i θ ∂μ = 0)
    (he : ∀ i ∈ I, ∀ θ, ‖e i θ‖ ≤ h i) :
    ∃ t : ι → Θ, ‖r + ∑ i ∈ I, e i (t i)‖ ^ 2 ≤ ‖r‖ ^ 2 + ∑ i ∈ I, (h i) ^ 2 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨θ, _⟩ := nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp)
    exact ⟨fun _ ↦ θ, by simp⟩
  | insert i I hnot ih =>
    have hold (j : ι) (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    have hnew : i ∈ insert i I := mem_insert_self ..
    obtain ⟨t, ht⟩ := ih (fun j hj ↦ hi j (hold j hj))
      (fun j hj ↦ hz j (hold j hj)) (fun j hj ↦ he j (hold j hj))
    let v := r + ∑ j ∈ I, e j (t j)
    let L := innerSL ℝ v
    have hm : (∫ θ, L (e i θ) ∂μ) = 0 := by
      rw [L.integral_comp_comm (hi i hnew), hz i hnew, map_zero]
    obtain ⟨θ, hθ⟩ := exists_le_integral (L.integrable_comp (hi i hnew))
    change L (e i θ) ≤ _ at hθ
    rw [hm] at hθ
    let t' := Function.update t i θ
    have ht' : (∑ j ∈ I, e j (t' j)) = ∑ j ∈ I, e j (t j) := by
      apply sum_congr rfl
      intro j hj
      rw [show t' j = t j from Function.update_of_ne (by rintro rfl; exact hnot hj) ..]
    refine ⟨t', ?_⟩
    rw [sum_insert hnot, sum_insert hnot, ht', show t' i = θ from Function.update_self ..]
    have had : r + (e i θ + ∑ j ∈ I, e j (t j)) = v + e i θ := by dsimp [v]; abel
    rw [had, norm_add_sq_real]
    change ⟪v, e i θ⟫_ℝ ≤ 0 at hθ
    change ‖v‖ ^ 2 ≤ _ at ht
    linarith [pow_le_pow_left₀ (norm_nonneg _) (he i hnew θ) 2]

omit [CompleteSpace E] in
private theorem orthogonal_means {I : Finset ι} (r : E) (b : ι → E)
    (hr : ∀ i ∈ I, ⟪r, b i⟫_ℝ = 0)
    (hb : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪b i, b j⟫_ℝ = 0) :
    ‖r + ∑ i ∈ I, b i‖ ^ 2 = ‖r‖ ^ 2 + ∑ i ∈ I, ‖b i‖ ^ 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hnot ih =>
    have hold (j : ι) (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    have hnew : i ∈ insert i I := mem_insert_self ..
    have ho : ⟪r + ∑ j ∈ I, b j, b i⟫_ℝ = 0 := by
      rw [inner_add_left, hr i hnew, zero_add, sum_inner]
      exact sum_eq_zero fun j hj ↦
        hb j (hold j hj) i hnew (by rintro rfl; exact hnot hj)
    rw [sum_insert hnot, sum_insert hnot, add_comm (b i), ← add_assoc, norm_add_sq_real,
      ho, mul_zero, add_zero, ih (fun j hj ↦ hr j (hold j hj))
        (fun j hj a ha ↦ hb j (hold j hj) a (hold a ha))]
    ring

/-- For band errors with orthogonal means, a single simultaneous choice of shifts
achieves a squared error at most the tail energy plus five times the sum of the
individual squared bounds. All estimates are in the real Hilbert norm. -/
theorem choose_band_shifts (I : Finset ι) (e : ι → Θ → E) (h : ι → ℝ) (r : E)
    (hi : ∀ i ∈ I, Integrable (e i) μ) (he : ∀ i ∈ I, ∀ θ, ‖e i θ‖ ≤ h i)
    (hr : ∀ i ∈ I, ⟪r, ∫ θ, e i θ ∂μ⟫_ℝ = 0)
    (hb : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪∫ θ, e i θ ∂μ, ∫ θ, e j θ ∂μ⟫_ℝ = 0) :
    ∃ t : ι → Θ, ‖r + ∑ i ∈ I, e i (t i)‖ ^ 2 ≤
      ‖r‖ ^ 2 + 5 * ∑ i ∈ I, (h i) ^ 2 := by
  classical
  let b (i : ι) := ∫ θ, e i θ ∂μ
  let z (i : ι) (θ : Θ) := e i θ - b i
  have hmean (i : ι) (hiI : i ∈ I) : ‖b i‖ ≤ h i := by
    apply (norm_integral_le_integral_norm _).trans
    simpa using integral_mono (hi i hiI).norm (integrable_const (h i)) (he i hiI)
  have hzi (i : ι) (hiI : i ∈ I) : Integrable (z i) μ := (hi i hiI).sub (integrable_const _)
  have hzero (i : ι) (hiI : i ∈ I) : (∫ θ, z i θ ∂μ) = 0 := by
    simp [z, integral_sub (hi i hiI) (integrable_const _), b]
  have hdist (i : ι) (hiI : i ∈ I) (θ : Θ) : ‖z i θ‖ ≤ 2 * h i := by
    apply (norm_sub_le _ _).trans
    linarith [he i hiI θ, hmean i hiI]
  obtain ⟨t, ht⟩ := centered_shifts I z (fun i ↦ 2 * h i) (r + ∑ i ∈ I, b i) hzi hzero hdist
  have hex : r + ∑ i ∈ I, b i + ∑ i ∈ I, z i (t i) = r + ∑ i ∈ I, e i (t i) := by
    rw [add_assoc, ← sum_add_distrib]
    simp only [z, add_sub_cancel]
  rw [hex, orthogonal_means r b hr hb] at ht
  have hsum := sum_le_sum (s := I) fun i hiI ↦
    pow_le_pow_left₀ (norm_nonneg _) (hmean i hiI) 2
  simp only [mul_pow, ← mul_sum] at ht
  exact ⟨t, by linarith⟩

end ShallowSobolev
