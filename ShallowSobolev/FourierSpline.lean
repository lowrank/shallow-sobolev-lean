module

public import ShallowSobolev.Splines
public import ShallowSobolev.Aliases
import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier coefficients of splines on a shifted grid

Taking a discrete Fourier transform of the translated Bernoulli kernels selects a
single residue class of frequencies. The real part of any band uses the same grid
of knots and can therefore be represented at a width independent of the band size.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace ShallowSobolev

private theorem fourier_on_sum (m : ℤ) (x y : UnitAddCircle) :
    fourier m (x + y) = fourier m x * fourier m y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_translate (f : UnitAddCircle → ℂ) (a : UnitAddCircle) (l : ℤ) :
    fourierCoeff (fun x ↦ f (x - a)) l = fourier (-l) a * fourierCoeff f l := by
  simp only [fourierCoeff, smul_eq_mul, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun x : UnitAddCircle ↦ fourier (-l) x * f (x - a)) a]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by simp only [add_sub_cancel_right, fourier_on_sum]; ring

def gridKnot (M : ℕ) [NeZero M] (θ : UnitAddCircle) (j : ZMod M) : UnitAddCircle :=
  θ + ZMod.toAddCircle j

theorem knot_sum (M : ℕ) [NeZero M] (θ : UnitAddCircle) (l : ℤ) :
    (∑ j : ZMod M, fourier l (gridKnot M θ j)) =
      if (M : ℤ) ∣ l then (M : ℂ) * fourier l θ else 0 := by
  have hchar (j : ZMod M) :
      fourier l (ZMod.toAddCircle j) = ZMod.stdAddChar (j * (l : ZMod M)) := by
    rw [fourier_apply, ← map_zsmul, zsmul_eq_mul, mul_comm]
    rfl
  simp only [gridKnot, fourier_on_sum, hchar, ← mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  split <;> simp [mul_comm]

def splineScale (p : ℕ) (m : ℤ) (M : ℕ) : ℂ :=
  -(2 * (Real.pi : ℂ) * Complex.I * m) ^ p / (p.factorial : ℂ) / M

def splineMode (p : ℕ) (m : ℤ) (M : ℕ) [NeZero M] (θ x : UnitAddCircle) : ℂ :=
  ∑ j : ZMod M, (splineScale p m M * fourier m (gridKnot M θ j)) *
    (periodizedBernoulli p (x - gridKnot M θ j) : ℂ)

theorem splineMode_continuous {p : ℕ} (hp : 1 < p) (m : ℤ) (M : ℕ) [NeZero M]
    (θ : UnitAddCircle) : Continuous (splineMode p m M θ) := by
  have hc := periodizedBernoulli.continuous (by omega : p ≠ 1)
  unfold splineMode
  fun_prop

/-- The exact alias coefficients, including the phase of the knot shift. -/
theorem splineMode_coeff {p : ℕ} (hp : 1 < p) (m l : ℤ) (M : ℕ) [NeZero M]
    (θ : UnitAddCircle) :
    fourierCoeff (splineMode p m M θ) l =
      if (M : ℤ) ∣ m - l then ((m : ℂ) / l) ^ p * fourier (m - l) θ else 0 := by
  let F (j : ZMod M) (x : UnitAddCircle) :=
    (splineScale p m M * fourier m (gridKnot M θ j)) *
      (periodizedBernoulli p (x - gridKnot M θ j) : ℂ)
  have hc := periodizedBernoulli.continuous (by omega : p ≠ 1)
  have hi (j) : Integrable (F j) AddCircle.haarAddCircle := by
    have hcont : Continuous (F j) := by unfold F; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : splineMode p m M θ = ∑ j : ZMod M, F j := by funext x; simp [splineMode, F]
  rw [he, fourierCoeff.sum univ F (fun j _ ↦ hi j), Finset.sum_apply]
  have hsingle (j : ZMod M) : fourierCoeff (F j) l =
      (splineScale p m M * (-(p.factorial : ℂ) / (2 * Real.pi * Complex.I * l) ^ p)) *
        fourier (m - l) (gridKnot M θ j) := by
    unfold F
    rw [fourierCoeff.const_mul, fourier_translate (fun z ↦ (periodizedBernoulli p z : ℂ))]
    change _ * (_ * fourierCoeff (Complex.ofReal ∘ periodizedBernoulli p) l) = _
    rw [fourierCoeff_bernoulli_eq (by omega : p ≠ 0), sub_eq_add_neg, fourier_add]
    ring
  simp only [hsingle, ← mul_sum, knot_sum]
  split
  · by_cases hl : l = 0
    · simp [hl, zero_pow (by omega : p ≠ 0)]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hl' : (l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl
    have hp' : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold splineScale
    simp only [mul_pow, div_pow]
    field_simp
  · simp

/-- At each spatial point the average over knot shifts reproduces the original mode. -/
theorem splineMode_shift_mean {p : ℕ} (hp : 1 < p) {m : ℤ} (hm : m ≠ 0)
    (M : ℕ) [NeZero M] (x : UnitAddCircle) :
    (∫ θ, splineMode p m M θ x ∂AddCircle.haarAddCircle) = fourier m x := by
  let f := splineMode p m M 0
  have hcov (θ : UnitAddCircle) :
      splineMode p m M θ x = fourier m θ * f (x - θ) := by
    simp only [f, splineMode, gridKnot, zero_add, fourier_on_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sub_add_eq_sub_sub]
    ring
  have hcoeff : fourierCoeff f m = 1 := by
    dsimp only [f]
    rw [splineMode_coeff hp, sub_self, ite_eq_left (dvd_zero _)]
    simp [Int.cast_ne_zero.mpr hm]
  calc
    _ = ∫ θ, fourier m θ * f (x - θ) ∂AddCircle.haarAddCircle := by simp_rw [hcov]
    _ = ∫ t, fourier m (x - t) * f t ∂AddCircle.haarAddCircle := by
      rw [← integral_sub_left_eq_self (fun t ↦ fourier m (x - t) * f t)
        AddCircle.haarAddCircle x]
      simp
    _ = fourier m x * fourierCoeff f m := by
      rw [fourierCoeff, ← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun t ↦ by
        simp only [sub_eq_add_neg, fourier_apply, zsmul_add, smul_neg, neg_smul,
          AddCircle.toCircle_add, Circle.coe_mul, smul_eq_mul, mul_assoc]
    _ = _ := by rw [hcoeff, mul_one]

def splineModeL2 {p : ℕ} (hp : 1 < p) (m : ℤ) (M : ℕ) [NeZero M]
    (θ : UnitAddCircle) : CircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
    ⟨splineMode p m M θ, splineMode_continuous hp m M θ⟩

theorem splineModeL2_series {p : ℕ} (hp : 1 < p) {m : ℤ} (hm : m ≠ 0)
    (M : ℕ) [NeZero M] (θ : UnitAddCircle) :
    splineModeL2 hp m M θ = fourierLp 2 m + ∑' z : ℤ, aliasTerm p m M z θ := by
  let S := splineModeL2 hp m M θ
  let f (l : ℤ) : CircleL2 := fourierCoeff S l • fourierLp 2 l
  let idx (z : ℤ) := m + z * M
  have hM : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hi : Function.Injective idx := fun z w h ↦
    mul_right_cancel₀ hM (add_left_cancel (show m + z * M = m + w * M from h))
  have hcoeff (l : ℤ) : fourierCoeff S l =
      if (M : ℤ) ∣ m - l then ((m : ℂ) / l) ^ p * fourier (m - l) θ else 0 := by
    rw [show fourierCoeff S l = _ from fourierCoeff_toLp _ l]
    exact splineMode_coeff hp m l M θ
  have hzero (l : ℤ) (h : l ∉ Set.range idx) : f l = 0 := by
    have hd : ¬ (M : ℤ) ∣ m - l := by
      rintro ⟨t, ht⟩
      exact h ⟨-t, by dsimp [idx]; nlinarith⟩
    simp only [f, hcoeff, ite_eq_right hd, zero_smul]
  have hs : HasSum (f ∘ idx) S := (hi.hasSum_iff hzero).mpr (hasSum_fourier_series_L2 S)
  have hmain : (f ∘ idx) 0 = fourierLp 2 m := by
    have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    simp [f, idx, hcoeff, hm']
  change S = _
  rw [← hs.tsum_eq, hs.summable.tsum_eq_add_tsum_ite 0, hmain]
  congr 1
  apply tsum_congr
  intro z
  by_cases hz : z = 0
  · simp [hz, aliasTerm, aliasCoeff]
  · have hsub : m - idx z = -z * M := by dsimp [idx]; ring
    have hdiv : (M : ℤ) ∣ -z * M := ⟨-z, mul_comm ..⟩
    simp only [ite_eq_right hz, Function.comp_apply, f, hcoeff, ite_eq_left hdiv, hsub,
      idx, aliasTerm, aliasCoeff, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_intCast]

private theorem band_series {p : ℕ} (hp : 1 < p) (S : Finset ℤ) (c : ℤ → ℂ)
    (hS : ∀ m ∈ S, m ≠ 0) (M : ℕ) [NeZero M] (θ : UnitAddCircle) :
    (∑ m ∈ S, c m • splineModeL2 hp m M θ) - (∑ m ∈ S, c m • fourierLp 2 m) =
      ∑ m ∈ S, c m • ∑' z : ℤ, aliasTerm p m M z θ := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [splineModeL2_series hp (hS m hm), smul_add, add_sub_cancel_left]

/-- The L² error of the Bernoulli spline realization of the entire univariate band. -/
theorem splineBand_error {p : ℕ} (hp : 1 < p) (S : Finset ℤ) (c : ℤ → ℂ)
    {M : ℕ} [NeZero M] {R : ℝ} (hR : 0 < R) (hS : ∀ m ∈ S, m ≠ 0 ∧ |(m : ℝ)| < 2 * R)
    (hM : 4 * R ≤ M) (θ : UnitAddCircle) :
    ‖(∑ m ∈ S, c m • splineModeL2 hp m M θ) - (∑ m ∈ S, c m • fourierLp 2 m)‖ ≤
      aliasConstant p * (R / M) ^ p * ‖∑ m ∈ S, c m • fourierLp (T := (1 : ℝ)) 2 m‖ := by
  rw [band_series hp S c (fun m hm ↦ (hS m hm).1)]
  exact_mod_cast shifted_band_error hp S c hR (fun m hm ↦ (hS m hm).2) (M := (M : ℤ))
    (by exact_mod_cast hM) θ

/-- Uniformly shifting all knots recovers the original band in mean. -/
theorem splineBand_mean {p : ℕ} (hp : 1 < p) (S : Finset ℤ) (c : ℤ → ℂ)
    {M : ℕ} [NeZero M] {R : ℝ} (hR : 0 < R) (hS : ∀ m ∈ S, m ≠ 0 ∧ |(m : ℝ)| ≤ 2 * R)
    (hM : 4 * R ≤ M) :
    (∫ θ : UnitAddCircle, ((∑ m ∈ S, c m • splineModeL2 hp m M θ) -
      (∑ m ∈ S, c m • fourierLp 2 m)) ∂AddCircle.haarAddCircle) = 0 := by
  simp only [band_series hp S c (fun m hm ↦ (hS m hm).1)]
  exact shifted_band_mean hp S c hR (fun m hm ↦ (hS m hm).2) (by exact_mod_cast hM)

/-- Taking the real part of a finite band on L periods uses exactly ML+k+1 real
neurons, including the polynomial part. -/
theorem splineBand_network {d : ℕ} (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (L : ℕ)
    (S : Finset ℤ) (c : ℤ → ℂ) (hS : ∀ m ∈ S, ¬ (M : ℤ) ∣ m)
    (θ : UnitAddCircle) (w : Space d) (b : ℝ) :
    ∃ G : Network d ((k + 1) + M * L), ∀ x : Space d, ⟪w, x⟫_ℝ + b ∈ Set.Icc 0 (L : ℝ) →
      G.eval k x = (∑ m ∈ S, c m * splineMode (k + 1) m M θ (⟪w, x⟫_ℝ + b : ℝ)).re := by
  let e := (ZMod.finEquiv M).toEquiv
  let a (i : Fin M) : ℝ := (AddCircle.equivIco 1 0 (gridKnot M θ (e i)) : ℝ)
  have ha (i) : a i ∈ Set.Icc 0 1 := by
    have h := (AddCircle.equivIco 1 0 (gridKnot M θ (e i))).property
    simpa using Set.Ico_subset_Icc_self h
  have hat (i) : (a i : UnitAddCircle) = gridKnot M θ (e i) := AddCircle.coe_equivIco
  let A (j : ZMod M) := ∑ m ∈ S, (c m * splineScale (k + 1) m M) * fourier m (gridKnot M θ j)
  have hsum : ∑ j : ZMod M, A j = 0 := by
    dsimp only [A]
    rw [sum_comm]
    apply sum_eq_zero
    intro m hm
    rw [← mul_sum, knot_sum, ite_eq_right (hS m hm), mul_zero]
  have hre : ∑ i : Fin M, (A (e i)).re = 0 := by
    rw [← Complex.re_sum, e.sum_comp A, hsum, Complex.zero_re]
  obtain ⟨G, hG⟩ := bernoulli_ridge_network k hk L w b a (fun i ↦ (A (e i)).re) ha hre
  refine ⟨G, fun x hx ↦ (hG x hx).trans ?_⟩
  let t : ℝ := ⟪w, x⟫_ℝ + b
  have H : ∑ m ∈ S, c m * splineMode (k + 1) m M θ t =
      ∑ j : ZMod M,
        A j * (periodizedBernoulli (k + 1) ((t : UnitAddCircle) - gridKnot M θ j) : ℂ) := by
    simp only [splineMode, A, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro m _
    ring
  change (∑ i : Fin M, (A (e i)).re * periodizedBernoulli (k + 1)
    ((t - a i : ℝ) : UnitAddCircle)) = (∑ m ∈ S, c m * splineMode (k + 1) m M θ t).re
  rw [H, ← e.sum_comp]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, AddCircle.coe_sub, hat]

end ShallowSobolev
