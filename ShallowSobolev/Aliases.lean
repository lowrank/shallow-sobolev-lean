module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The shifted univariate Fourier series

We work on the circle of period one with probability Haar measure. The `z = 0`
term is the original mode. The remaining terms have small norm and vanish on
averaging the shift, as required in the one-band construction.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ShallowSobolev

abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle : Measure UnitAddCircle)

def aliasCoeff (p : ℕ) (m M z : ℤ) : ℝ :=
  if z = 0 then 0 else ((m : ℝ) / (m + z * M : ℤ)) ^ p

def aliasTerm (p : ℕ) (m M z : ℤ) (θ : UnitAddCircle) : CircleL2 :=
  ((aliasCoeff p m M z : ℂ) * fourier (-z * M) θ) • fourierLp 2 (m + z * M)

theorem aliasTerm_norm (p : ℕ) (m M z : ℤ) (θ : UnitAddCircle) :
    ‖aliasTerm p m M z θ‖ = |aliasCoeff p m M z| := by
  have h := (orthonormal_fourier (T := (1 : ℝ))).1 (m + z * M)
  simp [aliasTerm, norm_smul, fourier_apply, h, Real.norm_eq_abs]

theorem aliasCoeff_bound (p : ℕ) {m M : ℤ} {R : ℝ} (hR : 0 < R) (hm : |(m : ℝ)| ≤ 2 * R)
    (hM : 4 * R ≤ M) (z : ℤ) :
    |aliasCoeff p m M z| ≤ (4 * R / M) ^ p * |1 / (z : ℝ) ^ p| := by
  have hM₀ : 0 < (M : ℝ) := by linarith
  by_cases hz : z = 0
  · simp only [aliasCoeff, hz, ite_true, abs_zero]
    positivity
  have hz₁ : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hz₀ := zero_lt_one.trans_le hz₁
  have ha := abs_sub_le (m + z * M : ℝ) 0 m
  simp only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hM₀] at ha
  have half : |(z : ℝ)| * M / 2 ≤ |(m : ℝ) + z * M| := by
    have H := le_mul_of_one_le_left hM₀.le hz₁
    linarith
  have hden : 0 < |(m : ℝ) + z * M| :=
    (div_pos (mul_pos hz₀ hM₀) (by norm_num)).trans_le half
  have hc : |(m : ℝ)| / |(m : ℝ) + z * M| ≤ (4 * R / M) / |(z : ℝ)| := by
    rw [div_div, div_le_div_iff₀ hden (mul_pos hM₀ hz₀)]
    nlinarith [mul_le_mul_of_nonneg_right hm (mul_pos hM₀ hz₀).le,
      mul_le_mul_of_nonneg_left half hR.le]
  simp only [aliasCoeff, ite_eq_right hz, Int.cast_add, Int.cast_mul, abs_pow, abs_div]
  simpa only [div_pow, abs_div, abs_one, abs_pow, div_eq_mul_inv, mul_pow, inv_pow, one_mul] using
    pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hden.le) hc p

/-- The constant here depends only on the spline order. -/
def aliasConstant (p : ℕ) : ℝ := 4 ^ p * ∑' z : ℤ, |1 / (z : ℝ) ^ p|

private theorem aliases_summable {p : ℕ} (hp : 1 < p) {m M : ℤ} {R : ℝ} (hR : 0 < R)
    (hm : |(m : ℝ)| ≤ 2 * R) (hM : 4 * R ≤ M) : Summable fun z ↦ |aliasCoeff p m M z| := by
  have h := (Real.summable_one_div_int_pow.mpr hp).abs.mul_left ((4 * R / M) ^ p)
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (aliasCoeff_bound p hR hm hM) h

theorem shifted_mode_error {p : ℕ} (hp : 1 < p) {m M : ℤ} {R : ℝ} (hR : 0 < R)
    (hm : |(m : ℝ)| ≤ 2 * R) (hM : 4 * R ≤ M) (θ : UnitAddCircle) :
    ‖∑' z : ℤ, aliasTerm p m M z θ‖ ≤ aliasConstant p * (R / M) ^ p := by
  have h := aliases_summable hp hR hm hM
  have hsum : Summable fun z ↦ ‖aliasTerm p m M z θ‖ := by simpa only [aliasTerm_norm] using h
  calc
    _ ≤ ∑' z : ℤ, ‖aliasTerm p m M z θ‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' z : ℤ, (4 * R / M) ^ p * |1 / (z : ℝ) ^ p| := by
      simp only [aliasTerm_norm]
      exact h.tsum_le_tsum (aliasCoeff_bound p hR hm hM)
        ((Real.summable_one_div_int_pow.mpr hp).abs.mul_left _)
    _ = _ := by rw [tsum_mul_left]; simp [aliasConstant, div_pow, mul_pow]; ring

private theorem mean_fourier_zero {l : ℤ} (hl : l ≠ 0) :
    (∫ θ : UnitAddCircle, fourier l θ ∂AddCircle.haarAddCircle) = 0 := by
  have he := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) l) 0
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, hl, hl.symm] using he

/-- The mean of the alias error is exactly zero as an element of the circle's `L²` space. -/
theorem shifted_mode_mean {p : ℕ} (hp : 1 < p) {m M : ℤ} {R : ℝ} (hR : 0 < R)
    (hm : |(m : ℝ)| ≤ 2 * R) (hM : 4 * R ≤ M) :
    (∫ θ : UnitAddCircle, (∑' z : ℤ, aliasTerm p m M z θ) ∂AddCircle.haarAddCircle) = 0 := by
  have hcont (z : ℤ) : Continuous (aliasTerm p m M z) := by
    unfold aliasTerm
    fun_prop
  have hi (z : ℤ) : Integrable (aliasTerm p m M z) AddCircle.haarAddCircle :=
    (hcont z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm : Summable (fun z : ℤ ↦
      ∫ θ : UnitAddCircle, ‖aliasTerm p m M z θ‖ ∂AddCircle.haarAddCircle) := by
    simpa only [aliasTerm_norm, integral_const, probReal_univ, one_smul] using
      aliases_summable hp hR hm hM
  rw [← integral_tsum_of_summable_integral_norm hi hnorm]
  have hzero (z : ℤ) : (∫ θ : UnitAddCircle, aliasTerm p m M z θ ∂AddCircle.haarAddCircle) = 0 := by
    by_cases hz : z = 0
    · simp [hz, aliasTerm, aliasCoeff]
    · have hM' : M ≠ 0 := by intro he; rw [he, Int.cast_zero] at hM; linarith
      simp only [aliasTerm, integral_smul_const, integral_const_mul,
        mean_fourier_zero (mul_ne_zero (neg_ne_zero.mpr hz) hM'), mul_zero, zero_smul]
  simp only [hzero, tsum_zero]

private theorem inner_tsum_zero (x : CircleL2) {g : ℤ → CircleL2} (hg : Summable g)
    (h : ∀ z, inner ℂ x (g z) = 0) : inner ℂ x (∑' z, g z) = 0 := by
  change (innerSL ℂ x) _ = 0
  rw [ContinuousLinearMap.map_tsum _ hg]
  simp only [innerSL_apply_apply, h, tsum_zero]

/-- Distinct frequencies of the band have disjoint sets of aliases. -/
theorem alias_frequency_ne {m b M : ℤ} {R : ℝ} (hm : |(m : ℝ)| < 2 * R)
    (hb : |(b : ℝ)| < 2 * R) (hM : 4 * R ≤ M) (hne : m ≠ b) (z w : ℤ) :
    m + z * M ≠ b + w * M := by
  intro he
  have hdiv : M ∣ m - b := ⟨w - z, by nlinarith⟩
  have habs : (M : ℝ) ≤ |(m : ℝ) - b| := by
    exact_mod_cast Int.le_abs_of_dvd (sub_ne_zero.mpr hne) hdiv
  linarith [abs_sub (m : ℝ) (b : ℝ)]

private theorem shifted_modes_orthogonal {p : ℕ} (hp : 1 < p) {m b M : ℤ} {R : ℝ}
    (hR : 0 < R) (hm : |(m : ℝ)| < 2 * R) (hb : |(b : ℝ)| < 2 * R) (hM : 4 * R ≤ M)
    (hne : m ≠ b) (θ : UnitAddCircle) :
    inner ℂ (∑' z : ℤ, aliasTerm p m M z θ) (∑' w : ℤ, aliasTerm p b M w θ) = 0 := by
  have hs {a : ℤ} (ha : |(a : ℝ)| < 2 * R) : Summable fun z ↦ aliasTerm p a M z θ := by
    apply Summable.of_norm
    simpa only [aliasTerm_norm] using aliases_summable hp hR ha.le hM
  apply inner_tsum_zero _ (hs hb)
  intro w
  apply inner_eq_zero_symm.mpr
  apply inner_tsum_zero _ (hs hm)
  intro z
  have h := (orthonormal_fourier (T := (1 : ℝ))).2 (alias_frequency_ne hm hb hM hne z w).symm
  simp only [aliasTerm, inner_smul_left, inner_smul_right, h, mul_zero]

private theorem orthogonal_sum_sq (S : Finset ℤ) (v : ℤ → CircleL2)
    (h : ∀ m ∈ S, ∀ b ∈ S, m ≠ b → inner ℂ (v m) (v b) = 0) :
    ‖∑ m ∈ S, v m‖ ^ 2 = ∑ m ∈ S, ‖v m‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    have ho : inner ℂ (v m) (∑ b ∈ S, v b) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun b hb ↦
        h m (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb) (by rintro rfl; exact hm hb)
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    simp only [← sq] at hadd
    rw [Finset.sum_insert hm, Finset.sum_insert hm, hadd, ih]
    exact fun a ha b hb ↦ h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)

/-- The uniform relative error for an entire univariate Fourier band, for every knot shift. -/
theorem shifted_band_error {p : ℕ} (hp : 1 < p) (S : Finset ℤ) (c : ℤ → ℂ) {M : ℤ}
    {R : ℝ} (hR : 0 < R) (hS : ∀ m ∈ S, |(m : ℝ)| < 2 * R) (hM : 4 * R ≤ M)
    (θ : UnitAddCircle) :
    ‖∑ m ∈ S, c m • ∑' z : ℤ, aliasTerm p m M z θ‖ ≤
      aliasConstant p * (R / M) ^ p * ‖∑ m ∈ S, c m • fourierLp (T := (1 : ℝ)) 2 m‖ := by
  let A := aliasConstant p * (R / M) ^ p
  have hA : 0 ≤ A := (norm_nonneg _).trans (shifted_mode_error hp (m := 0) hR (by
    simp only [Int.cast_zero, abs_zero]; linarith) hM θ)
  have out := orthogonal_sum_sq S (fun m ↦ c m • ∑' z : ℤ, aliasTerm p m M z θ) (by
    intro m hm b hb hne
    simp only [inner_smul_left, inner_smul_right,
      shifted_modes_orthogonal hp hR (hS m hm) (hS b hb) hM hne θ, mul_zero])
  have inp := orthogonal_sum_sq S (fun m ↦ c m • fourierLp 2 m) (by
    intro m _ b _ hne
    simp only [inner_smul_left, inner_smul_right, (orthonormal_fourier (T := (1 : ℝ))).2 hne,
      mul_zero])
  change _ ≤ A * _
  apply le_of_sq_le_sq _ (mul_nonneg hA (norm_nonneg _))
  rw [out, mul_pow, inp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have he := shifted_mode_error hp hR (hS m hm).le hM θ
  have hf := (orthonormal_fourier (T := (1 : ℝ))).1 m
  simp only [norm_smul, hf, mul_one, mul_pow]
  rw [mul_comm (A ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)

/-- The average of the entire band error over the common knot shift vanishes in normed space. -/
theorem shifted_band_mean {p : ℕ} (hp : 1 < p) (S : Finset ℤ) (c : ℤ → ℂ) {M : ℤ}
    {R : ℝ} (hR : 0 < R) (hS : ∀ m ∈ S, |(m : ℝ)| ≤ 2 * R) (hM : 4 * R ≤ M) :
    (∫ θ : UnitAddCircle, (∑ m ∈ S, c m • ∑' z : ℤ, aliasTerm p m M z θ)
      ∂AddCircle.haarAddCircle) = 0 := by
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro m hm
    rw [integral_smul, shifted_mode_mean hp hR (hS m hm) hM, smul_zero]
  · intro m hm
    have hc : Continuous (fun θ ↦ ∑' z : ℤ, aliasTerm p m M z θ) :=
      continuous_tsum (fun z ↦ by unfold aliasTerm; fun_prop)
        (aliases_summable hp hR (hS m hm) hM) (fun z θ ↦ (aliasTerm_norm _ _ _ _ _).le)
    exact (hc.const_smul (c m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end ShallowSobolev
