module

public import ShallowSobolev.Problem
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Counting the endpoint frequencies

We use an odd integer ratio, preserving the parity required by the Radon test. A fixed
ratio gives a number of admissible frequencies proportional to `log (2 + n)`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace ShallowSobolev

def InFrequencyWindow (ε : ℝ) (r p n J : ℕ) (q : ℕ → ℕ) : Prop :=
  (∀ j < J, (n : ℝ) ^ ε ≤ q j ∧ (q j : ℝ) ≤ (n : ℝ) ^ (2 * ε) ∧ q j % 2 = p % 2) ∧
    ∀ j, j + 1 < J → r * q j ≤ q (j + 1)

/-- The fixed-ratio family in the proof immediately following the frequency-counting lemma. -/
theorem many_frequencies {ε : ℝ} (hε : 0 < ε) (p r₀ : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ (J : ℕ) (q : ℕ → ℕ),
      0 < J ∧ a * Real.log (2 + n) ≤ J ∧ InFrequencyWindow ε r₀ p n J q := by
  let r := 2 * (r₀ + 1) + 1
  let c := 1 + (p + 1) % 2
  have hr : 1 < r := by dsimp [r]; omega
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  have hc₀ := zero_lt_one.trans_le hc'
  have hr₀ := zero_lt_one.trans hr'
  have hlog := Real.log_pos hr'
  refine ⟨ε / (4 * Real.log r), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop
    (2 * (Real.log c + Real.log r) / ε), ht'.eventually_ge_atTop (c : ℝ)] with n hn hnlog hnc
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hc₀).mpr hnc) hr'
  let q (j : ℕ) := c * r ^ (m + 1 + j)
  have hlt := Real.log_lt_log (div_pos (Real.rpow_pos_of_pos hn₀ _) hc₀) hhi
  rw [Real.log_div (Real.rpow_pos_of_pos hn₀ _).ne' hc₀.ne', Real.log_rpow hn₀,
    Real.log_pow, Nat.cast_succ] at hlt
  have hlarge := (div_le_iff₀ hε).mp hnlog
  have hln := Real.log_le_log (show 0 < 2 + (n : ℝ) by positivity)
    (show 2 + (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith [mul_nonneg (sub_nonneg.mpr hn') hn₀.le])
  rw [Real.log_pow] at hln
  have hJ : ε / (4 * Real.log r) * Real.log (2 + n) ≤ m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    norm_num at hln
    nlinarith [mul_le_mul_of_nonneg_left hln hε.le]
  have hm : 0 < m := by
    have hpos := mul_pos (div_pos hε (by positivity : 0 < 4 * Real.log r))
      (Real.log_pos (by linarith : 1 < 2 + (n : ℝ)))
    exact_mod_cast hpos.trans_le hJ
  refine ⟨m, q, hm, hJ, ?_, ?_⟩
  · intro j hj
    have hq (i : ℕ) : (q i : ℝ) = c * (r : ℝ) ^ (m + 1 + i) := by simp [q]
    have hmin := (div_lt_iff₀ hc₀).mp hhi
    have hmax := (le_div_iff₀ hc₀).mp hlo
    have hm₁ : (r : ℝ) ^ (m + 1) ≤ (r : ℝ) ^ (m + 1 + j) :=
      pow_le_pow_right₀ hr'.le (by omega)
    have hm₂ : (r : ℝ) ^ (m + 1 + j) ≤ (r : ℝ) ^ (m + m) :=
      pow_le_pow_right₀ hr'.le (by omega)
    rw [hq]
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hm₁ hc₀.le], ?_, ?_⟩
    · have hpow : (n : ℝ) ^ (2 * ε) = ((n : ℝ) ^ ε) ^ 2 := by
        rw [mul_comm, Real.rpow_mul hn₀.le]; norm_num
      rw [hpow]
      have hshort : (r : ℝ) ^ m ≤ (n : ℝ) ^ ε :=
        (le_mul_of_one_le_right (pow_nonneg hr₀.le _) hc').trans hmax
      calc
        _ ≤ (c : ℝ) * ((r : ℝ) ^ m * r ^ m) := by
          rw [← pow_add]; exact mul_le_mul_of_nonneg_left hm₂ hc₀.le
        _ = ((r : ℝ) ^ m * c) * (r : ℝ) ^ m := by ring
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul hmax hshort (by positivity) (by positivity)
    · have hrmod : r % 2 = 1 := by dsimp [r]; omega
      simp [q, Nat.mul_mod, Nat.pow_mod r, hrmod, c]
      omega
  · intro j _
    have hrr : r₀ ≤ r := by dsimp [r]; omega
    calc
      r₀ * q j ≤ r * q j := Nat.mul_le_mul_right _ hrr
      _ = q (j + 1) := by simp [q, ← Nat.add_assoc, pow_succ, Nat.mul_comm, Nat.mul_left_comm]

def IsRadialPolynomial {d : ℕ} (f : Target d) : Prop :=
  ∃ P : Polynomial ℝ, f =ᵐ[ballVolume d] fun x ↦ P.eval (‖x‖ ^ 2)

/-- The specialization of the radial normalization and frequency-counting lemmas in Section 3
in which all `J` frequencies lie in the tested window. -/
def FrequencyTest (d k : ℕ) : Prop :=
  let p := k + 1
  let ε : ℝ := 1 / (1000 * ((d : ℝ) + p + 1) ^ 2)
  ∃ (r₀ : ℕ) (b : ℝ), 3 ≤ r₀ ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (J : ℕ) (q : ℕ → ℕ), 0 < J → InFrequencyWindow ε r₀ p n J q →
      ∃ f : Target d, IsRadialPolynomial f ∧ restrictionNorm ((d : ℝ) * p) f ≤ 1 ∧
        ENNReal.ofReal (b * ((J : ℝ) / n) ^ p) ≤ bestError k n f

/-- Spatial estimates on the real part of the common test after projection onto the
Fourier cone. The target is shared by all networks at a given set of frequencies.
The remaining component outside the cone is allowed to cost half the target pairing. -/
def CommonRadonTest (d k : ℕ) : Prop :=
  let p := k + 1
  let ε : ℝ := 1 / (1000 * ((d : ℝ) + p + 1) ^ 2)
  ∃ (r₀ : ℕ) (a C : ℝ), 3 ≤ r₀ ∧ 0 < a ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (J : ℕ) (q : ℕ → ℕ), 0 < J → InFrequencyWindow ε r₀ p n J q →
      ∃ f : Target d, IsRadialPolynomial f ∧ restrictionNorm ((d : ℝ) * p) f ≤ 1 ∧
        ∀ G : Network d n, ‖f - G.toLp k‖ ≤ 1 → ∃ z : Target d,
          a * Real.sqrt J ≤ ⟪f, z⟫_ℝ ∧ |⟪G.toLp k, z⟫_ℝ| ≤ a * Real.sqrt J / 2 ∧
          ‖z‖ ≤ C * Real.sqrt J * ((n : ℝ) / J) ^ p

private theorem window_count_le_width {ε : ℝ} {r p n J : ℕ} {q : ℕ → ℕ}
    (hε : 0 ≤ ε) (hε' : 2 * ε ≤ 1) (hr : 3 ≤ r) (hn : 1 ≤ n) (hJ : 0 < J)
    (hw : InFrequencyWindow ε r p n J q) : J ≤ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos (j : ℕ) (hj : j < J) : 1 ≤ q j := by
    exact_mod_cast (Real.one_le_rpow hn' hε).trans (hw.1 j hj).1
  have hind (j : ℕ) (hj : j < J) : j + 1 ≤ q j := by
    induction j with
    | zero => exact hpos 0 hj
    | succ j ih =>
      have ha := ih (by omega)
      have hg := (Nat.mul_le_mul_right (q j) (show 2 ≤ r by omega)).trans (hw.2 j hj)
      omega
  have hj : J - 1 < J := by omega
  have hl := hind (J - 1) hj
  have hu : q (J - 1) ≤ n := by
    have hh := (hw.1 (J - 1) hj).2.1.trans (Real.rpow_le_rpow_of_exponent_le hn' hε')
    exact_mod_cast (by simpa only [Real.rpow_one] using hh : (q (J - 1) : ℝ) ≤ n)
  omega

/-- A common test with a uniform norm and a nonzero pairing yields the endpoint
frequency estimate, including networks whose error already exceeds one. -/
theorem frequencyTest_of_commonRadonTest {d k : ℕ} (H : CommonRadonTest d k) :
    FrequencyTest d k := by
  obtain ⟨r, a, C, hr, ha, hC, H⟩ := H
  let p := k + 1
  let ε : ℝ := 1 / (1000 * ((d : ℝ) + p + 1) ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : 2 * ε ≤ 1 := by
    dsimp [ε]
    rw [mul_one_div, div_le_one (by positivity)]
    have h₁ : (1 : ℝ) ≤ (d : ℝ) + p + 1 := by
      linarith [show (0 : ℝ) ≤ (d : ℝ) + p by positivity]
    nlinarith [one_le_pow₀ h₁ (n := 2)]
  let b := min 1 (a / (2 * C))
  have hb : 0 < b := lt_min zero_lt_one (div_pos ha (by positivity))
  refine ⟨r, b, hr, hb, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with n hn hn₁
  intro J q hJ hw
  obtain ⟨f, hpoly, hsob, htest⟩ := hn J q hJ hw
  refine ⟨f, hpoly, hsob, ?_⟩
  rw [bestError_eq_iInf]
  refine le_iInf fun G ↦ ENNReal.ofReal_le_ofReal ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ' : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hjn : 0 ≤ ((J : ℝ) / n) ^ p := by positivity
  by_cases he : ‖f - G.toLp k‖ ≤ 1
  · obtain ⟨z, hf, hg, hz⟩ := htest G he
    have hs := Real.sqrt_pos.mpr hJ'
    have hlo : a * Real.sqrt J / 2 ≤ ⟪f - G.toLp k, z⟫_ℝ := by
      rw [inner_sub_left]
      linarith [(le_abs_self _).trans hg]
    have hpair := (hlo.trans (real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    apply (mul_le_mul_iff_left₀ (show 0 < C * Real.sqrt J * ((n : ℝ) / J) ^ p by positivity)).mp
    apply le_trans _ hpair
    calc
      _ ≤ (a / (2 * C) * ((J : ℝ) / n) ^ p) * (C * Real.sqrt J * ((n : ℝ) / J) ^ p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) hjn)
          (by positivity)
      _ = a * Real.sqrt J / 2 := by
        field_simp
        rw [← mul_pow, show ((J : ℝ) / n) * (n / J) = 1 by field_simp, one_pow]
  · have hj : (J : ℝ) ≤ n := by exact_mod_cast window_count_le_width hε.le hε' hr hn₁ hJ hw
    have hpow := pow_le_one₀ (div_nonneg hJ'.le hn'.le) ((div_le_one hn').mpr hj) (n := p)
    exact ((mul_le_mul_of_nonneg_right (min_le_left ..) hjn).trans
      (by simpa using hpow)).trans (le_of_not_ge he)

/-- A fixed-ratio frequency test gives the logarithmic power for every positive width,
with a radial polynomial witness that may depend on the width. -/
theorem endpoint_of_frequencyTest {d k : ℕ} (H : FrequencyTest d k) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∃ f : Target d,
      IsRadialPolynomial f ∧ restrictionNorm ((d : ℝ) * (k + 1 : ℕ)) f ≤ 1 ∧
      ENNReal.ofReal (b * (Real.log (2 + n) / n) ^ (k + 1)) ≤ bestError k n f := by
  obtain ⟨r₀, b, _, hb, H⟩ := H
  let p := k + 1
  let ε : ℝ := 1 / (1000 * ((d : ℝ) + p + 1) ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨a, ha, hmany⟩ := many_frequencies hε p r₀
  let A := b * a ^ p
  let L (n : ℕ) := Real.log (2 + n) / n
  have hA : 0 < A := mul_pos hb (pow_pos ha _)
  have hL {n : ℕ} (hn : 1 ≤ n) : 0 < L n :=
    div_pos (Real.log_pos (by linarith [show (0 : ℝ) ≤ n by positivity] : 1 < 2 + (n : ℝ)))
      (Nat.cast_pos.mpr (by omega))
  have ev : ∀ᶠ n : ℕ in atTop, ∃ f : Target d, IsRadialPolynomial f ∧
      restrictionNorm ((d : ℝ) * p) f ≤ 1 ∧ ENNReal.ofReal (A * L n ^ p) ≤ bestError k n f := by
    filter_upwards [H, hmany, eventually_ge_atTop 1] with n hn hq hn₀
    obtain ⟨J, q, hJ, hlog, hw⟩ := hq
    obtain ⟨f, hr, hf, he⟩ := hn J q hJ hw
    refine ⟨f, hr, hf, (ENNReal.ofReal_le_ofReal ?_).trans he⟩
    have hx : a * L n ≤ J / (n : ℝ) := by
      dsimp [L]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
    simpa only [A, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.le (hL hn₀).le) hx p) hb.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  let m := max 1 N
  have hm : 1 ≤ m := le_max_left ..
  let B := min A (A * L m ^ p / 3 ^ p)
  have hB : 0 < B := lt_min hA (div_pos (mul_pos hA (pow_pos (hL hm) _)) (by positivity))
  refine ⟨B, hB, fun n hn ↦ ?_⟩
  by_cases h : m ≤ n
  · obtain ⟨f, hr, hf, he⟩ := hN n ((le_max_right 1 N).trans h)
    exact ⟨f, hr, hf, (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left ..)
      (pow_nonneg (hL hn).le _))).trans he⟩
  · obtain ⟨f, hr, hf, he⟩ := hN m (le_max_right ..)
    refine ⟨f, hr, hf, (ENNReal.ofReal_le_ofReal ?_).trans
      (he.trans (bestError_antitone k f (le_of_not_ge h)))⟩
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h₃ : L n ≤ 3 := (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr (by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + (n : ℝ))])
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hL hn).le h₃ p) hB.le).trans
      ((le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ p)).mp (min_le_right ..))

end ShallowSobolev
