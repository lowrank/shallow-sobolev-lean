module

public import ShallowSobolev.PolarInversion
public import ShallowSobolev.OffsetPrimitive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Compact radial preimages of offset powers

The transverse section of a radial power is obtained by dilation of a fixed
unit cross-section. This gives explicit supported inverse data for radial
offset powers in every spatial dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace ShallowSobolev

def radialPower {d : ℕ} (a : ℝ) (x : Space d) : ℝ := (max (1 - ‖x‖ ^ 2) 0) ^ a

theorem radialPower_contDiff {d N : ℕ} {a : ℝ} (ha : (N : ℝ) < a) :
    ContDiff ℝ N (radialPower (d := d) a) :=
  (contDiff_positivePower N ha).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialPower_continuous {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Continuous (radialPower (d := d) a) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr ha.le)
  fun_prop

theorem radialPower_zero {d : ℕ} {a : ℝ} (ha : 0 < a) {x : Space d} (hx : 1 ≤ ‖x‖) :
    radialPower a x = 0 := by
  have hh := pow_le_pow_left₀ zero_le_one hx 2
  simp only [one_pow] at hh
  simp [radialPower, max_eq_right (sub_nonpos.mpr hh), Real.zero_rpow ha.ne']

theorem radialPower_compact {d : ℕ} {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (radialPower (d := d) a) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space d) 1) isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  exact radialPower_zero ha (le_of_not_ge hx)

def sectionMass (h : ℕ) (a : ℝ) : ℝ := ∫ y : Space h, radialPower a y

theorem sectionMass_pos (h : ℕ) {a : ℝ} (ha : 0 < a) : 0 < sectionMass h a := by
  apply (radialPower_continuous ha).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0 : Space h)) (radialPower_compact ha) (fun y ↦ Real.rpow_nonneg (le_max_right ..) _)
  simp [radialPower]

theorem sliceChart_norm_sq {h : ℕ} (u : UnitNormal h) (b : ℝ) (y : Fin h → ℝ) :
    ‖sliceChart u (b, y)‖ ^ 2 = b ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
  change ‖normalFrame u (WithLp.toLp 2 ((0 : Fin (h + 1)).insertNth b y))‖ ^ 2 = _
  rw [(normalFrame u).norm_map, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    (0 : Fin (h + 1)).sum_univ_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem radonProfile_radialPower {h : ℕ} (u : UnitNormal h) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    radonProfile u (fun x ↦ (radialPower a x : ℂ)) b =
      ((sectionMass h a * (max (1 - b ^ 2) 0) ^ (a + (h : ℝ) / 2) : ℝ) : ℂ) := by
  rw [radonProfile, integral_complex_ofReal]
  apply congrArg Complex.ofReal
  by_cases hb : 0 < 1 - b ^ 2
  · let r := Real.sqrt (1 - b ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hb
    have hr2 : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hb.le
    have he (y : Fin h → ℝ) : radialPower a (sliceChart u (b, y)) =
        (1 - b ^ 2) ^ a * radialPower a (r⁻¹ • WithLp.toLp 2 y) := by
      simp only [radialPower, sliceChart_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_pos.mpr hr).le]
      rw [← Real.mul_rpow hb.le (le_max_right ..), mul_max_of_nonneg _ _ hb.le, mul_zero]
      congr 2
      rw [← hr2, mul_pow, inv_pow]
      field_simp
      nlinarith [hr2]
    simp_rw [he]
    rw [integral_const_mul]
    have hx : (∫ y : Fin h → ℝ, radialPower a (r⁻¹ • WithLp.toLp 2 y)) =
        r ^ h * sectionMass h a := by
      calc
        _ = ∫ x : Space h, radialPower a (r⁻¹ • x) :=
          (PiLp.volume_preserving_toLp (Fin h)).integral_comp
            (MeasurableEquiv.toLp 2 (Fin h → ℝ)).measurableEmbedding _
        _ = _ := by
          rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le]
          simp [sectionMass]
    have hp : r ^ h = (1 - b ^ 2) ^ ((h : ℝ) / 2) := by
      rw [← hr2, ← Real.rpow_natCast_mul hr.le]
      push_cast
      rw [show (2 : ℝ) * (h / 2) = h by ring, Real.rpow_natCast]
    rw [hx, hp, max_eq_left hb.le, Real.rpow_add hb]
    ring
  · have hz (y : Fin h → ℝ) : radialPower a (sliceChart u (b, y)) = 0 := by
      rw [radialPower, sliceChart_norm_sq, max_eq_right (by nlinarith [sq_nonneg ‖WithLp.toLp 2 y‖]),
        Real.zero_rpow ha.ne']
    simp only [hz, integral_zero, max_eq_right (le_of_not_gt hb),
      Real.zero_rpow (by positivity : a + (h : ℝ) / 2 ≠ 0), mul_zero]

/-- Actual compactly supported L² preimages of all radial powers above the
transverse-volume exponent. -/
theorem supported_radial_power_inverse_contDiff (h N : ℕ) {s : ℝ} (hs : (h : ℝ) / 2 + N < s) :
    ∃ f : Space (h + 1) → ℂ, ContDiff ℝ N f ∧ HasCompactSupport f ∧ MemLp f 2 volume ∧
      (∀ x, 1 ≤ ‖x‖ → f x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ),
        radonProfile u f b = (((max (1 - b ^ 2) 0) ^ s : ℝ) : ℂ) := by
  let a := s - h / 2
  have hN : (N : ℝ) < a := by dsimp [a]; linarith
  have ha : 0 < a := (Nat.cast_nonneg N).trans_lt hN
  let c := ((sectionMass h a : ℝ) : ℂ)⁻¹
  let f (x : Space (h + 1)) := c * (radialPower a x : ℂ)
  have hcont : ContDiff ℝ N f :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (radialPower_contDiff hN))
  have hcomp : HasCompactSupport f :=
    ((radialPower_compact ha).comp_left (g := Complex.ofReal) rfl).mul_left
  refine ⟨f, hcont, hcomp, hcont.continuous.memLp_of_hasCompactSupport hcomp, fun x hx ↦ ?_, fun u b ↦ ?_⟩
  · simp [f, radialPower_zero ha hx]
  · change (∫ y : Fin h → ℝ, c * (radialPower a (sliceChart u (b, y)) : ℂ)) = _
    rw [integral_const_mul]
    change c * radonProfile u (fun x ↦ (radialPower a x : ℂ)) b = _
    rw [radonProfile_radialPower u ha]
    have hn : (sectionMass h a : ℂ) ≠ 0 := by exact_mod_cast (sectionMass_pos h ha).ne'
    simp [c, a, hn]

theorem supported_radial_power_inverse (h : ℕ) {s : ℝ} (hs : (h : ℝ) / 2 < s) :
    ∃ f : Space (h + 1) → ℂ, Continuous f ∧ HasCompactSupport f ∧ MemLp f 2 volume ∧
      (∀ x, 1 ≤ ‖x‖ → f x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ),
        radonProfile u f b = (((max (1 - b ^ 2) 0) ^ s : ℝ) : ℂ) := by
  obtain ⟨f, hc, hf⟩ := supported_radial_power_inverse_contDiff h 0 (by simpa using hs)
  exact ⟨f, hc.continuous, hf⟩

theorem continuous_slice {h : ℕ} (u : UnitNormal h) (b : ℝ) :
    Continuous (fun y : Fin h → ℝ ↦ sliceChart u (b, y)) := by
  change Continuous (fun y : Fin h → ℝ ↦ normalFrame u (WithLp.toLp 2 ((0 : Fin (h+1)).insertNth b y)))
  apply (normalFrame u).continuous.comp
  apply (PiLp.continuous_toLp ..).comp
  apply continuous_pi
  intro j
  refine (0 : Fin (h + 1)).succAboveCases ?_ (fun i ↦ ?_) j
  · simpa only [Function.comp_def, Fin.insertNth_apply_same] using
      (continuous_const (y := b) : Continuous (fun _ : Fin h → ℝ ↦ b))
  · simpa only [Function.comp_def, Fin.insertNth_apply_succAbove] using
      (continuous_apply i : Continuous (fun y : Fin h → ℝ ↦ y i))

/-- Each slice of a continuous density supported in the ball is integrable,
including exceptional hyperplanes in the almost-everywhere Fubini statement. -/
theorem integrable_slice_of_ball_support {h : ℕ} {f : Space (h + 1) → ℂ}
    (hf : Continuous f) (hz : ∀ x, 1 ≤ ‖x‖ → f x = 0) (u : UnitNormal h) (b : ℝ) :
    Integrable (fun y : Fin h → ℝ ↦ f (sliceChart u (b, y))) := by
  apply (hf.comp (continuous_slice u b)).integrable_of_hasCompactSupport
  let K := WithLp.ofLp '' closedBall (0 : Space h) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).image (PiLp.continuous_ofLp ..)
  apply HasCompactSupport.intro' hc hc.isClosed
  intro y hy
  have hn : 1 < ‖WithLp.toLp 2 y‖ := by
    apply lt_of_not_ge
    intro hn
    exact hy ⟨WithLp.toLp 2 y, mem_closedBall_zero_iff.mpr hn, rfl⟩
  apply hz
  nlinarith [sq_nonneg b, sliceChart_norm_sq u b y, norm_nonneg (sliceChart u (b, y))]

/-- Every radial polynomial in the squared section radius times a sufficiently
high offset power has a continuous inverse supported in the unit ball. -/
theorem supported_radial_polynomial_inverse_contDiff (h N : ℕ) {s : ℝ} (hs : (h : ℝ) / 2 + N < s)
    (P : Polynomial ℝ) :
    ∃ f : Space (h + 1) → ℂ, ContDiff ℝ N f ∧ HasCompactSupport f ∧ MemLp f 2 volume ∧
      (∀ x, 1 ≤ ‖x‖ → f x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ),
        radonProfile u f b = (((max (1 - b ^ 2) 0) ^ s * P.eval (max (1 - b ^ 2) 0) : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨f, hf, hfc, _, hfz, hfu⟩ := hP
    obtain ⟨g, hg, hgc, _, hgz, hgu⟩ := hQ
    have hc := hfc.add hgc
    refine ⟨f + g, hf.add hg, hc, (hf.add hg).continuous.memLp_of_hasCompactSupport hc,
      fun x hx ↦ by simp [hfz x hx, hgz x hx], fun u b ↦ ?_⟩
    change (∫ y, f (sliceChart u (b, y)) + g (sliceChart u (b, y))) = _
    rw [integral_add (integrable_slice_of_ball_support hf.continuous hfz u b)
      (integrable_slice_of_ball_support hg.continuous hgz u b)]
    change radonProfile u f b + radonProfile u g b = _
    rw [hfu, hgu, Polynomial.eval_add, mul_add, Complex.ofReal_add]
  | monomial n c =>
    have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
    obtain ⟨f, hf, hfc, _, hfz, hfu⟩ := supported_radial_power_inverse_contDiff h N
      (show (h : ℝ) / 2 + N < s + n by linarith [Nat.cast_nonneg (α := ℝ) n])
    let g (x : Space (h + 1)) := (c : ℂ) * f x
    have hg : ContDiff ℝ N g := contDiff_const.mul hf
    have hgc : HasCompactSupport g := hfc.mul_left
    refine ⟨g, hg, hgc, hg.continuous.memLp_of_hasCompactSupport hgc,
      fun x hx ↦ by simp [g, hfz x hx], fun u b ↦ ?_⟩
    change (∫ y, (c : ℂ) * f (sliceChart u (b, y))) = _
    rw [integral_const_mul]
    change (c : ℂ) * radonProfile u f b = _
    rw [hfu, Polynomial.eval_monomial, Real.rpow_add_natCast' (le_max_right ..) (by positivity)]
    push_cast
    ring

theorem supported_radial_polynomial_inverse (h : ℕ) {s : ℝ} (hs : (h : ℝ) / 2 < s)
    (P : Polynomial ℝ) :
    ∃ f : Space (h + 1) → ℂ, Continuous f ∧ HasCompactSupport f ∧ MemLp f 2 volume ∧
      (∀ x, 1 ≤ ‖x‖ → f x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ),
        radonProfile u f b = (((max (1 - b ^ 2) 0) ^ s * P.eval (max (1 - b ^ 2) 0) : ℝ) : ℂ) := by
  obtain ⟨f, hc, hf⟩ := supported_radial_polynomial_inverse_contDiff h 0 (by simpa using hs) P
  exact ⟨f, hc.continuous, hf⟩

/-- Even windowed Chebyshev carriers are actual Radon data of functions
supported in the ball, in every dimension where the window has sufficient order. -/
theorem supported_even_offsetCarrier (h L m : ℕ) (hL : (h : ℝ) / 2 < L + 1 / 2) :
    ∃ f : Space (h + 1) → ℂ, Continuous f ∧ HasCompactSupport f ∧ MemLp f 2 volume ∧
      (∀ x, 1 ≤ ‖x‖ → f x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ),
        radonProfile u f b = (offsetCarrier L (2 * m) b : ℂ) := by
  let P := (Polynomial.Chebyshev.T ℝ (m : ℤ)).comp (1 - 2 * Polynomial.X)
  obtain ⟨f, hc, hk, hf, hz, hu⟩ := supported_radial_polynomial_inverse h hL P
  refine ⟨f, hc, hk, hf, hz, fun u b ↦ ?_⟩
  rw [hu]
  apply congrArg Complex.ofReal
  by_cases hb : |b| < 1
  · have hbs := abs_lt.mp hb
    have hx : 0 < 1 - b ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1-b) (by linarith : 0 < 1+b)]
    let t := Real.arccos b
    have ht : Real.cos t = b := Real.cos_arccos hbs.1.le hbs.2.le
    have hd : 1 - 2 * (1 - b ^ 2) = Real.cos (2 * t) := by
      rw [Real.cos_two_mul, ht]
      ring
    have he : P.eval (1 - b ^ 2) = Real.cos ((2 * m : ℕ) * t) := by
      simp only [P, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, hd,
        Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      push_cast
      ring_nf
    rw [max_eq_left hx.le, he]
    unfold offsetCarrier
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  · rw [offsetCarrier_zero (le_of_not_gt hb)]
    have hh := pow_le_pow_left₀ zero_le_one (le_of_not_gt hb) 2
    rw [sq_abs, one_pow] at hh
    rw [max_eq_right (by linarith), Real.zero_rpow (by positivity), zero_mul]

private theorem polynomial_even_part (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, ∀ b : ℝ, Q.eval (1 - b ^ 2) = (P.eval b + P.eval (-b)) / 2 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨U, hU⟩ := hP
    obtain ⟨V, hV⟩ := hQ
    refine ⟨U + V, fun b ↦ ?_⟩
    simp only [Polynomial.eval_add, hU, hV]
    ring
  | monomial n c =>
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨j, rfl⟩ := hn
      refine ⟨Polynomial.C c * (1 - Polynomial.X) ^ j, fun b ↦ ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, sub_sub_cancel, Polynomial.eval_monomial,
        ← two_mul, pow_mul, even_two.neg_pow]
      ring
    · refine ⟨0, fun b ↦ ?_⟩
      rw [Polynomial.eval_zero, Polynomial.eval_monomial, Polynomial.eval_monomial, hn.neg_pow]
      ring

/-- An even weighted offset polynomial has a supported radial inverse with N
continuous derivatives whenever its exponent exceeds the transverse volume
exponent by more than N. -/
theorem supported_even_weightedOffset_inverse (h N : ℕ) {s : ℝ} (hs : (h : ℝ) / 2 + N < s)
    (P : Polynomial ℝ) (he : Function.Even (weightedOffset s P)) :
    ∃ f : Space (h + 1) → ℂ, ContDiff ℝ N f ∧ HasCompactSupport f ∧ MemLp f 2 volume ∧
      (∀ x, 1 ≤ ‖x‖ → f x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ),
        radonProfile u f b = (weightedOffset s P b : ℂ) := by
  obtain ⟨Q, hQ⟩ := polynomial_even_part P
  obtain ⟨f, hc, hk, hf, hz, hu⟩ := supported_radial_polynomial_inverse_contDiff h N hs Q
  refine ⟨f, hc, hk, hf, hz, fun u b ↦ ?_⟩
  rw [hu]
  apply congrArg Complex.ofReal
  have hpos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hpar := he b
  simp only [weightedOffset, positivePower, neg_sq] at hpar ⊢
  by_cases hb : 0 ≤ 1 - b ^ 2
  · rw [max_eq_left hb, hQ]
    rw [max_eq_left hb] at hpar
    linarith
  · simp [max_eq_right (le_of_not_ge hb), Real.zero_rpow hpos.ne']

end ShallowSobolev
