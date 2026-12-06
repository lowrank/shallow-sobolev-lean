module

public import ShallowSobolev.BandRidges
public import ShallowSobolev.RidgeBudget

/-! # Replacing the grid profiles by splines

Each retained direction uses equally spaced knots and every omitted direction keeps its
original profile as an error. The two cases have the same weighted relative error.
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

namespace ShallowSobolev

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem profile_energy (g : C(UnitAddCircle, ℂ)) :
    ∫ t, ‖g t‖ ^ 2 ∂μ = ‖ContinuousMap.toLp 2 μ ℂ g‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∫ t, g t * conj (g t) ∂μ := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact .of_forall fun t ↦ by simp only [Complex.mul_conj, Complex.sq_norm]
    _ = ⟪ContinuousMap.toLp 2 μ ℂ g, ContinuousMap.toLp 2 μ ℂ g⟫_ℂ :=
      (ContinuousMap.inner_toLp μ g g).symm
    _ = _ := by simp [inner_self_eq_norm_sq_to_K]

def splineProfile {p : ℕ} (hp : 1 < p) (M : Finset ℤ) (c : ℤ → ℂ)
    (n : ℕ) [NeZero n] (θ : UnitAddCircle) : C(UnitAddCircle, ℂ) :=
  ∑ m ∈ M, c m • ⟨splineMode p m n θ, splineMode_continuous hp m n θ⟩

/-- The spline in this direction, extended by zero to the omitted directions. -/
def retainedProfile {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ) (M : Finset ℤ)
    (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (θ : UnitAddCircle) (l : Fin h → ℤ) : C(UnitAddCircle, ℂ) :=
  if _hl : l ∈ activeSlopes h R v then
    if hn : 0 < gridKnots R v l then
      let : NeZero (gridKnots R v l) := ⟨hn.ne'⟩
      splineProfile (p := k + 1) (by omega) M (fun m ↦ gridCoefficient R N c m l)
        (gridKnots R v l) θ
    else 0
  else 0

private theorem active_knots_pos {h : ℕ} {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v)
    {l : Fin h → ℤ} (hl : l ∈ activeSlopes h R v) : 0 < gridKnots R v l := by
  have H := (mem_activeSlopes hR hv l).mp hl
  exact_mod_cast (show (0 : ℝ) < gridKnots R v l by linarith)

private theorem coeff_sum_profiles (M : Finset ℤ) (c : ℤ → ℂ) (g : ℤ → C(UnitAddCircle, ℂ))
    (b : ℤ) : fourierCoeff (∑ m ∈ M, c m • g m : C(UnitAddCircle, ℂ)) b =
      ∑ m ∈ M, c m * fourierCoeff (g m) b := by
  let f (m : ℤ) : UnitAddCircle → ℂ := c m • (g m : UnitAddCircle → ℂ)
  have hf (m : ℤ) : Continuous (f m) := continuous_const.smul (g m).continuous
  have he : (⇑(∑ m ∈ M, c m • g m : C(UnitAddCircle, ℂ))) = ∑ m ∈ M, f m := by
    ext t
    simp [f, Finset.sum_apply, ContinuousMap.sum_apply]
  rw [he, fourierCoeff.sum M f (fun m _ ↦
    (hf m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), Finset.sum_apply]
  simp only [f, fourierCoeff.const_smul, smul_eq_mul]

private theorem mode_coeff_zero {b m : ℤ} (hb : b ≠ m) :
    fourierCoeff (fourier (T := (1 : ℝ)) m) b = 0 := by
  rw [← fourierCoeff_toLp, ← fourierBasis_repr]
  change (fourierBasis.repr (fourierLp (T := (1 : ℝ)) 2 m)) b = 0
  rw [← coe_fourierBasis, HilbertBasis.repr_self]
  simp [lp.single_apply, hb]

theorem profile_error_gap {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (hm : ∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * R) (θ : UnitAddCircle)
    (l : Fin h → ℤ) (b : ℤ) (hb : |(b : ℝ)| < R) :
    fourierCoeff (gridProfile R M N c l - retainedProfile hk R v M N c θ l) b = 0 := by
  have hne (m : ℤ) (h : m ∈ M) : b ≠ m := fun e ↦ (not_le.mpr hb) (e ▸ (hm m h).1)
  have ho : fourierCoeff (gridProfile R M N c l) b = 0 := by
    rw [gridProfile, coeff_sum_profiles]
    exact sum_eq_zero fun m h ↦ by rw [mode_coeff_zero (hne m h), mul_zero]
  by_cases hl : l ∈ activeSlopes h R v
  · have hn := active_knots_pos hR hv hl
    let : NeZero (gridKnots R v l) := ⟨hn.ne'⟩
    let g := splineProfile (p := k + 1) (by omega) M (fun m ↦ gridCoefficient R N c m l)
      (gridKnots R v l) θ
    have hgood : retainedProfile hk R v M N c θ l = g := by
      simp only [retainedProfile, dite_eq_left hl, dite_eq_left hn, g]
    have hg : fourierCoeff g b = 0 := by
      dsimp only [g, splineProfile]
      rw [coeff_sum_profiles]
      apply sum_eq_zero
      intro m h
      rw [ContinuousMap.coe_mk, splineMode_coeff (by omega : 1 < k + 1), ite_eq_right, mul_zero]
      intro hdiv
      have hM := (mem_activeSlopes hR hv l).mp hl
      have hlt : |((m - b : ℤ) : ℝ)| < (gridKnots R v l : ℝ) := by
        rw [Int.cast_sub]
        linarith [abs_sub (m : ℝ) b, (hm m h).2]
      have hi : |m - b| < (gridKnots R v l : ℤ) := by exact_mod_cast hlt
      have ha : (m - b).natAbs < (gridKnots R v l : ℤ).natAbs := by
        rw [Int.natAbs_natCast]
        exact_mod_cast (show ((m - b).natAbs : ℤ) < (gridKnots R v l : ℤ) by
          simpa only [Int.natCast_natAbs] using hi)
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv ha
      exact hne m h (by omega)
    rw [hgood]
    let F := gridProfile R M N c l
    have he : (⇑(F - g) : UnitAddCircle → ℂ) = (fun t ↦ F t + (-1 : ℂ) * g t) := by
      ext t; simp [sub_eq_add_neg]
    change fourierCoeff (F - g) b = 0
    rw [he]
    change fourierCoeff ((F : UnitAddCircle → ℂ) + (-1 : ℂ) • (g : UnitAddCircle → ℂ)) b = 0
    have hcont : Continuous ((-1 : ℂ) • (g : UnitAddCircle → ℂ)) := continuous_const.smul g.continuous
    rw [fourierCoeff.add (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)), Pi.add_apply,
      fourierCoeff.const_smul, hg, smul_zero, add_zero]
    exact ho
  · simpa [retainedProfile, hl] using ho

def profileConstant (p : ℕ) : ℝ := 5 ^ p + 2 ^ p * |aliasConstant p|

theorem profileConstant_pos (p : ℕ) : 0 < profileConstant p := by
  unfold profileConstant
  positivity

/-- Relative error for every direction. The cube estimate uses this inequality with
weight exponent `3 * (k + 1)`. -/
theorem directional_spline_error {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ}
    (hR : 1 ≤ R) (hv : 1 ≤ v) (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) (hm : ∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * R)
    (θ : UnitAddCircle) (l : Fin h → ℤ) :
    (∫ t, ‖(gridProfile R M N c l - retainedProfile hk R v M N c θ l) t‖ ^ 2 ∂μ) ≤
      (profileConstant (k + 1) * (1 / v) ^ (k + 1)) ^ 2 *
        (slopeWeight R l ^ (2 * (3 * (k + 1))) * ∫ t, ‖gridProfile R M N c l t‖ ^ 2 ∂μ) := by
  let p := k + 1
  let w := slopeWeight R l
  let n := gridKnots R v l
  let F := gridProfile R M N c l
  let G := retainedProfile hk R v M N c θ l
  let T := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  have hR₀ : 0 < R := by linarith
  have hv₀ : 0 < v := by linarith
  have hw : 1 ≤ w := slopeWeight_one_le hR₀ l
  have hw₀ : 0 < w := by linarith
  have hcount : R * v / w ^ 3 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfactor : 0 ≤ profileConstant p := (profileConstant_pos _).le
  have hnrm : ‖T (F - G)‖ ≤ profileConstant p * (w ^ 3 / v) ^ p * ‖T F‖ := by
    by_cases hl : l ∈ activeSlopes h R v
    · have hn := active_knots_pos hR hv hl
      let : NeZero (gridKnots R v l) := ⟨hn.ne'⟩
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
      have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have harg : R / (n : ℝ) ≤ 2 * (w ^ 3 / v) := by
        have h1 := (div_lt_iff₀ (pow_pos hw₀ 3)).mp hcount
        rw [div_le_iff₀ hn₀]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hn₁ (pow_nonneg hw₀.le 3)]
      have hc : |aliasConstant p| * (R / (n : ℝ)) ^ p ≤
          profileConstant p * (w ^ 3 / v) ^ p := calc
        _ ≤ |aliasConstant p| * (2 * (w ^ 3 / v)) ^ p := by gcongr
        _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr; rw [profileConstant, mul_comm |aliasConstant p|]; exact le_add_of_nonneg_left (by positivity)
      have H := splineBand_error (p := p) (by dsimp [p]; omega) M
        (fun m ↦ gridCoefficient R N c m l) hR₀ (fun m hi ↦
          ⟨fun hz ↦ by simpa [hz, hR₀.not_ge] using (hm m hi).1, (hm m hi).2⟩)
        ((mem_activeSlopes hR hv l).mp hl) θ
      have hE : ‖T (F - G)‖ ≤ aliasConstant p * (R / (n : ℝ)) ^ p * ‖T F‖ := by
        rw [map_sub, norm_sub_rev]
        simpa only [T, F, G, gridProfile, retainedProfile, dite_eq_left hl, dite_eq_left hn, splineProfile,
          map_sum, map_smul, splineModeL2, fourierLp, n] using H
      exact hE.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hc) (norm_nonneg _))
    · have hbad := not_le.mp ((mem_activeSlopes hR hv l).not.mp hl)
      have hsmall : R * v ≤ 5 * R * w ^ 3 := by
        have hh := (div_lt_iff₀ (pow_pos hw₀ 3)).mp hcount
        change (n : ℝ) < 4 * R at hbad
        nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ 5 * R by linarith)
          (pow_nonneg hw₀.le 3)]
      have hvr : v ≤ 5 * w ^ 3 := (le_of_mul_le_mul_left (a := R) (by linarith) hR₀)
      have h1 : 1 ≤ 5 * (w ^ 3 / v) := by rw [← mul_div_assoc, one_le_div hv₀]; exact hvr
      have hp1 := one_le_pow₀ h1 (n := p)
      rw [mul_pow] at hp1
      have hc : 5 ^ p ≤ profileConstant p := le_add_of_nonneg_right (by positivity)
      have hG : G = 0 := by simp [G, retainedProfile, hl]
      rw [hG, sub_zero]
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact hp1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [profile_energy, profile_energy]
  change ‖T (F - G)‖ ^ 2 ≤ (profileConstant p * (1 / v) ^ p) ^ 2 * (w ^ (2 * (3 * p)) * ‖T F‖ ^ 2)
  apply (pow_le_pow_left₀ (norm_nonneg _) hnrm 2).trans_eq
  rw [div_pow, one_div, inv_pow]
  ring


/-- Original band in split coordinates. -/
def bandPolynomial {h : ℕ} (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) (x : Fin h → ℝ) (t : UnitAddCircle) : ℂ :=
  ∑ m ∈ M, ∑ ν ∈ N, c m ν * fourier m t * UnitAddTorus.mFourier ν
    (fun i ↦ (x i : UnitAddCircle))

/-- Finite complex spline sum before taking the real part. -/
def bandSpline {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ) (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) (θ : UnitAddCircle) (x : Fin h → ℝ) (t : UnitAddCircle) : ℂ :=
  ∑ l ∈ activeSlopes h R v, retainedProfile hk R v M N c θ l (t + gridOffset R l x)

/-- Relative squared error for the entire multidimensional band at every knot shift. -/
theorem one_band_spline_error (h k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (R v : ℝ), 1 ≤ R → 1 ≤ v →
    ∀ (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ),
    (∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * R) →
    (∀ ν ∈ N, ∀ i, |(ν i : ℝ)| ≤ 2 * R) → ∀ θ : UnitAddCircle,
    (∫ x in transverseCube h, ∫ t, ‖bandPolynomial M N c x t - bandSpline hk R v M N c θ x t‖ ^ 2
      ∂μ) ≤ C * (1 / v) ^ (2 * (k + 1)) * ∑ m ∈ M, ∑ ν ∈ N, ‖c m ν‖ ^ 2 := by
  let p := k + 1
  obtain ⟨C, hC, H⟩ := band_grid_energy h (3 * p)
  refine ⟨5 ^ h * profileConstant p ^ 2 * C, by have := profileConstant_pos p; positivity,
    fun R v hR hv M N c hm hν θ ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  let F := gridProfile R M N c
  let A := retainedProfile hk R v M N c θ
  let g (l : Fin h → ℤ) := F l - A l
  have hz (l) (hl : l ∉ activeSlopes h R v) : A l = 0 := by simp [A, retainedProfile, hl]
  have hg : Summable fun l ↦ ‖g l‖ := by
    have hs : Summable fun l ↦ ‖A l‖ :=
      summable_of_ne_finset_zero (s := activeSlopes h R v) fun l hl ↦ by rw [hz l hl, norm_zero]
    exact ((gridProfile_summable_norm R M N c).add hs).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun l ↦ norm_sub_le (F l) (A l))
  let e (x : Fin h → ℝ) (t : UnitAddCircle) := bandPolynomial M N c x t - bandSpline hk R v M N c θ x t
  have hrep (x) (hx : x ∈ transverseCube h) (t) :
      HasSum (fun l ↦ g l (t + gridOffset R l x)) (e x t) := by
    have hs : HasSum (fun l ↦ A l (t + gridOffset R l x)) (bandSpline hk R v M N c θ x t) :=
      hasSum_sum_of_ne_finset_zero fun l hl ↦ by simp [hz l hl]
    exact (band_grid_expansion hR₀ M N c (fun m hm' ↦
      ⟨fun hz ↦ by simpa [hz, hR₀.not_ge] using (hm m hm').1, (hm m hm').2.le⟩) t hx).sub hs
  obtain ⟨hS, hE⟩ := H R hR M N c (fun m h ↦ ⟨(hm m h).1, (hm m h).2.le⟩) hν
  let D := (profileConstant p * (1 / v) ^ p) ^ 2
  let E := ∑ m ∈ M, ∑ ν ∈ N, ‖c m ν‖ ^ 2
  have hb (L : Finset (Fin h → ℤ)) :
      (∑ l ∈ L, ∫ t, ‖g l t‖ ^ 2 ∂μ) ≤ D * (C * E) := by
    apply (sum_le_sum (s := L) fun l _ ↦ directional_spline_error hk hR hv M N c hm θ l).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (hS.sum_le_tsum _ fun l _ ↦ ?_).trans hE
    have hw := slopeWeight_one_le hR₀ l
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hw) _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have H' := ridge_synthesis_limit hR₀ g hg (profile_error_gap hk hR hv M N c hm θ) e hrep hb
  apply H'.trans_eq
  dsimp only [D, E, p]
  ring


theorem bandPolynomial_energy {h : ℕ} (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) :
    (∫ x in transverseCube h, ∫ t, ‖bandPolynomial M N c x t‖ ^ 2 ∂μ) =
      ∑ m ∈ M, ∑ ν ∈ N, ‖c m ν‖ ^ 2 := by
  let q (m : ℤ) (x : Fin h → ℝ) :=
    ∑ ν ∈ N, c m ν * UnitAddTorus.mFourier ν (fun i ↦ (x i : UnitAddCircle))
  have hp (x : Fin h → ℝ) (t : UnitAddCircle) :
      bandPolynomial M N c x t = ∑ m ∈ M, q m x * fourier m t := by
    unfold bandPolynomial q
    simp only [sum_mul]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro ν _
    ring
  have hp' (x : Fin h → ℝ) : (∫ t, ‖bandPolynomial M N c x t‖ ^ 2 ∂μ) =
      ∑ m ∈ M, ‖q m x‖ ^ 2 := by
    simp_rw [hp]
    exact integral_sq_fourier_sum _ orthonormal_fourier M (fun m ↦ q m x)
  simp_rw [hp']
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro m _
    simpa only [q, transverseSum, Int.cast_one, one_mul] using
      integral_transverse_integer N (c m) 1 one_ne_zero
  · intro m _
    apply integrableOn_transverseCube
    unfold q
    fun_prop

private theorem retained_continuous_shift {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ}
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (l : Fin h → ℤ) (t : UnitAddCircle) :
    Continuous (fun θ ↦ retainedProfile hk R v M N c θ l t) := by
  unfold retainedProfile
  split
  · split
    · have hc := periodizedBernoulli.continuous (show k + 1 ≠ 1 by omega)
      simp only [splineProfile, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, splineMode, gridKnot]
      fun_prop
    · exact continuous_const
  · exact continuous_const

private theorem bandSpline_continuous_shift {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (x : Fin h → ℝ) (t : UnitAddCircle) : Continuous (fun θ ↦ bandSpline hk R v M N c θ x t) :=
  continuous_finsetSum _ fun l _ ↦ retained_continuous_shift hk M N c l _

/-- At each point the mean of the spline sum recovers exactly the retained profiles. -/
theorem bandSpline_mean {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (hm : ∀ m ∈ M, m ≠ 0) (x : Fin h → ℝ) (t : UnitAddCircle) :
    (∫ θ, bandSpline hk R v M N c θ x t ∂μ) =
      ∑ l ∈ activeSlopes h R v, gridProfile R M N c l (t + gridOffset R l x) := by
  unfold bandSpline
  rw [integral_finsetSum _ fun l _ ↦ Continuous.integrable_of_hasCompactSupport
    (retained_continuous_shift hk M N c l _) (.of_compactSpace _)]
  apply sum_congr rfl
  intro l hl
  have hn := active_knots_pos hR hv hl
  let : NeZero (gridKnots R v l) := ⟨hn.ne'⟩
  simp only [retainedProfile, dite_eq_left hl, dite_eq_left hn, splineProfile, gridProfile,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro m h
    rw [integral_const_mul, splineMode_shift_mean (by omega) (hm m h)]
  · intro m _
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    have hc := periodizedBernoulli.continuous (show k + 1 ≠ 1 by omega)
    unfold splineMode gridKnot
    fun_prop

/-- The mean residual has only the original longitudinal frequencies. -/
theorem bandSpline_mean_support {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (hm : ∀ m ∈ M, m ≠ 0) (x : Fin h → ℝ) :
    ∃ a : ℤ → ℂ, ∀ t : UnitAddCircle,
      (∫ θ, bandPolynomial M N c x t - bandSpline hk R v M N c θ x t ∂μ) =
        ∑ m ∈ M, a m * fourier m t := by
  let A (m : ℤ) := ∑ ν ∈ N, c m ν * UnitAddTorus.mFourier ν (fun i ↦ (x i : UnitAddCircle))
  let B (m : ℤ) := ∑ l ∈ activeSlopes h R v,
    gridCoefficient R N c m l * fourier m (gridOffset R l x)
  refine ⟨fun m ↦ A m - B m, fun t ↦ ?_⟩
  have hi : Integrable (fun θ ↦ bandSpline hk R v M N c θ x t) μ :=
    (bandSpline_continuous_shift hk R v M N c x t).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub (integrable_const _) hi, bandSpline_mean hk hR hv M N c hm]
  simp only [integral_const, probReal_univ, one_smul, gridProfile, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib]
  congr 1
  · unfold bandPolynomial A
    simp only [sum_mul]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro ν _
    ring
  · rw [sum_comm]
    simp only [B, sum_mul, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro l _
    ring

end ShallowSobolev
