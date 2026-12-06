module

public import ShallowSobolev.Problem
public import ShallowSobolev.Bands

/-! # From dyadic approximants to all widths

`BandApproximation` is the analytic estimate at the end of the Fourier construction in the
note. The results here optimize its widths, including the finite range below the first
dyadic budget. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace ShallowSobolev

/-- The dyadic error estimate after the retained bands and the tail have been summed.
The two constants are uniform in the cutoff level and the available network width. -/
def BandApproximation (d k : ℕ) (s : ℝ) : Prop :=
  ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ J n : ℕ,
    1 + B * bandWidth ((2 : ℝ) ^ d) ((2 : ℝ) ^ (s / (k + 1 : ℕ))) J ≤ n →
    worstError d k s n ≤ ENNReal.ofReal (C / ((2 : ℝ) ^ s) ^ J)

private def overhead (critical : Bool) (J : ℕ) : ℝ := if critical then J + 1 else 1
private def logFactor (critical : Bool) (n : ℕ) : ℝ := if critical then Real.log (2 + n) else 1

private theorem overhead_one_le (c : Bool) (J : ℕ) : 1 ≤ overhead c J := by
  cases c <;> simp [overhead]

private theorem overhead_le_log (c : Bool) {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (J n : ℕ), a ^ J ≤ n → overhead c (J + 1) ≤ K * logFactor c n := by
  cases c
  · exact ⟨1, zero_lt_one, by simp [overhead, logFactor]⟩
  · have hlog := Real.log_pos ha
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨1 / Real.log a + 2 / Real.log 2, by positivity, ?_⟩
    intro J n hJ
    have hpos : 0 < a := zero_lt_one.trans ha
    have hJ' := Real.log_le_log (pow_pos hpos J) (show a ^ J ≤ 2 + (n : ℝ) by linarith)
    rw [Real.log_pow] at hJ'
    have hn := Real.log_le_log (by norm_num : 0 < (2 : ℝ))
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have h₁ : (J : ℝ) ≤ Real.log (2 + n) / Real.log a := (le_div_iff₀ hlog).mpr hJ'
    have h₂' : 2 ≤ 2 * (Real.log (2 + n) / Real.log 2) := by
      nlinarith [(le_div_iff₀ h₂).mpr (show 1 * Real.log 2 ≤ Real.log (2 + n) by simpa using hn)]
    simp only [overhead, logFactor, ite_true, Nat.cast_add, Nat.cast_one, add_mul]
    simp only [div_eq_mul_inv] at h₁ h₂' ⊢
    linarith [h₁, h₂']

private theorem from_levels {E : ℕ → ℝ≥0∞} (E₀ : ∀ n, E n ≤ 1) (c : Bool)
    {a D C q : ℝ} (ha : 1 < a) (hD : 1 ≤ D) (hq : 0 < q)
    (levels : ∀ J n : ℕ, D * overhead c J * a ^ J ≤ n →
      E n ≤ ENNReal.ofReal (C / (a ^ J) ^ q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      E n ≤ ENNReal.ofReal (K * (logFactor c n / n) ^ q) := by
  classical
  obtain ⟨K, hK, hlog⟩ := overhead_le_log c ha
  have ha₀ := zero_lt_one.trans ha
  have hD₀ := zero_lt_one.trans_le hD
  have hC' : 0 < max 1 C := lt_max_of_lt_left zero_lt_one
  let A := D * a * K
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max 1 C * A ^ q, by positivity, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase (J : ℕ) : a ^ J ≤ D * overhead c J * a ^ J := by
    exact le_mul_of_one_le_left (pow_nonneg ha₀.le _)
      (one_le_mul_of_one_le_of_one_le hD (overhead_one_le c J))
  have hex : ∃ m : ℕ, (n : ℝ) < D * overhead c m * a ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (n : ℝ) ha
    exact ⟨m, hm.trans_le (hbase m)⟩
  have select : ∃ J : ℕ, a ^ J ≤ n ∧ (n : ℝ) ≤ D * overhead c (J + 1) * a ^ (J + 1) ∧
      E n ≤ ENNReal.ofReal (max 1 C / (a ^ J) ^ q) := by
    have h := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      refine ⟨0, by simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn), ?_, ?_⟩
      · rw [he] at h
        simp [overhead] at h
        have hnext := overhead_one_le c 1
        simp only [zero_add, pow_one]
        calc
          (n : ℝ) ≤ D := by simpa [overhead] using h.le
          _ ≤ D * overhead c 1 := le_mul_of_one_le_right hD₀.le hnext
          _ ≤ _ := le_mul_of_one_le_right (by positivity) ha.le
      · simpa using (E₀ n).trans (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 C) by
          exact_mod_cast ENNReal.ofReal_le_ofReal (le_max_left 1 C))
    | succ J =>
      have hfit : D * overhead c J * a ^ J ≤ n :=
        le_of_not_gt (Nat.find_min hex (by omega : J < Nat.find hex))
      refine ⟨J, (hbase J).trans hfit, he ▸ h.le, (levels J n hfit).trans ?_⟩
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨J, hJ, hnJ, err⟩ := select
  have hG := hlog J n hJ
  have hLn : 0 < logFactor c n := by
    cases c <;> simp [logFactor, Real.log_pos (by linarith : 1 < 2 + (n : ℝ))]
  have hnA : (n : ℝ) ≤ A * logFactor c n * a ^ J := by
    calc
      _ ≤ _ := hnJ
      _ ≤ D * (K * logFactor c n) * a ^ (J + 1) := by gcongr
      _ = _ := by dsimp [A]; rw [pow_succ]; ring
  have hinv : 1 / a ^ J ≤ A * (logFactor c n / n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn']
    simpa using hnA
  apply err.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinv hq.le) hC'.le
  rw [Real.div_rpow zero_le_one (pow_nonneg ha₀.le _), Real.one_rpow,
    Real.mul_rpow hA.le (div_nonneg hLn.le hn'.le)] at hp
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hp

private theorem scale_upper {d k : ℕ} {s : ℝ} (hs : 0 < s) (c : Bool)
    {a q B C K : ℝ} (ha : 1 < a) (hq : 0 < q) (hB : 0 < B) (hK : 0 < K)
    (he : a ^ q = (2 : ℝ) ^ s)
    (hwidth : ∀ J, bandWidth ((2 : ℝ) ^ d) ((2 : ℝ) ^ (s / (k + 1 : ℕ))) J ≤
      K * (overhead c J * a ^ J))
    (happrox : ∀ J n : ℕ, 1 + B * bandWidth ((2 : ℝ) ^ d)
      ((2 : ℝ) ^ (s / (k + 1 : ℕ))) J ≤ n →
      worstError d k s n ≤ ENNReal.ofReal (C / ((2 : ℝ) ^ s) ^ J)) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ, 1 ≤ n →
      worstError d k s n ≤ ENNReal.ofReal (K' * (logFactor c n / n) ^ q) := by
  apply from_levels (fun n ↦ worstError_le_one d k n hs.le) c (a := a) (D := 1 + B * K)
    (C := C) ha (by nlinarith) hq
  intro J n hfit
  have h₁ : 1 ≤ overhead c J * a ^ J :=
    one_le_mul_of_one_le_of_one_le (overhead_one_le c J) (one_le_pow₀ ha.le)
  have hw := mul_le_mul_of_nonneg_left (hwidth J) hB.le
  have H := happrox J n (le_trans (by nlinarith [h₁, hw]) hfit)
  simpa only [← he, Real.rpow_pow_comm (zero_lt_one.trans ha).le] using H

/-- All three upper rates follow from the dyadic network approximation estimate. -/
theorem upper_of_bandApproximation {d k : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (H : BandApproximation d k s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      worstError d k s n ≤ ENNReal.ofReal (C * rate d k s n) := by
  obtain ⟨B, C, hB, _, H⟩ := H
  let p := k + 1
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a : ℝ := 2 ^ d
  let b : ℝ := 2 ^ (s / p)
  have ht : (1 : ℝ) < 2 := by norm_num
  have ha : 1 < a := one_lt_pow₀ ht (by omega)
  have hb : 1 < b := Real.one_lt_rpow ht (div_pos hs hp)
  have ea : a ^ (s / d) = (2 : ℝ) ^ s := by
    dsimp [a]
    rw [← Real.rpow_natCast_mul (by norm_num)]
    congr 1
    field_simp
  have eb : b ^ (p : ℝ) = (2 : ℝ) ^ s := by
    dsimp [b]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rcases lt_trichotomy s ((d : ℝ) * p) with hlo | heq | hhi
  · have hba : b < a := by
      simpa only [a, b, Real.rpow_natCast] using
        Real.rpow_lt_rpow_of_exponent_lt ht ((div_lt_iff₀ hp).mpr hlo)
    obtain ⟨K, hK, h⟩ := scale_upper hs false ha (div_pos hs hd') hB
      (show 0 < a / (a - b) by positivity) ea
      (fun J ↦ by
        simpa only [overhead, Bool.false_eq_true, ite_false, one_mul] using
          (bandWidth_subcritical (zero_lt_one.trans hb).le hba J).2) H
    refine ⟨K, hK, fun n hn ↦ ?_⟩
    rw [rate, ite_eq_left hlo]
    simpa [logFactor, one_div, Real.inv_rpow (Nat.cast_nonneg n),
      neg_div, Real.rpow_neg (Nat.cast_nonneg n)] using h n hn
  · have hba : b = a := by simp [b, heq, a, hp.ne']
    obtain ⟨K, hK, h⟩ := scale_upper hs true ha hp hB zero_lt_one (hba ▸ eb)
      (fun J ↦ by rw [show (2 : ℝ) ^ (s / (k + 1 : ℕ)) = a from hba]
                  simpa [overhead, a] using (bandWidth_critical a J).le) H
    refine ⟨K, hK, fun n hn ↦ ?_⟩
    simpa only [rate, ← show p = k + 1 from rfl, heq, lt_irrefl, ite_false, ite_eq_left rfl,
      logFactor, ite_true, Real.rpow_natCast] using h n hn
  · have hab : a < b := by
      simpa only [a, b, Real.rpow_natCast] using
        Real.rpow_lt_rpow_of_exponent_lt ht ((lt_div_iff₀ hp).mpr hhi)
    obtain ⟨K, hK, h⟩ := scale_upper hs false hb hp hB
      (show 0 < b / (b - a) by positivity) eb
      (fun J ↦ by
        simpa only [overhead, Bool.false_eq_true, ite_false, one_mul] using
          (bandWidth_supercritical (zero_lt_one.trans ha).le hab J).2) H
    refine ⟨K, hK, fun n hn ↦ ?_⟩
    rw [rate, ite_eq_right hhi.not_gt, ite_eq_right hhi.ne']
    simpa only [logFactor, Bool.false_eq_true, ite_false, Real.rpow_natCast, one_div, inv_pow]
      using h n hn

end ShallowSobolev
