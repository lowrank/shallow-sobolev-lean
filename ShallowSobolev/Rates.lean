module

public import ShallowSobolev.FourierBands
public import ShallowSobolev.OneFrequencyLift
public import ShallowSobolev.Endpoint
public import ShallowSobolev.Saturation
public import ShallowSobolev.SobolevUpper

/-! # The sharp rates away from the endpoint and the critical bounds -/

@[expose] public noncomputable section

open scoped ENNReal

namespace ShallowSobolev

/-- The upper and lower bounds for one pair of exponents, under the analytic estimates
used in the proof. Only the test appropriate to the smoothness regime is required. -/
theorem rates_of_estimates {d k : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (upper : BandApproximation d k s)
    (subcritical : s < (d : ℝ) * (k + 1 : ℕ) → OneFrequencyTest d k s)
    (critical : s = (d : ℝ) * (k + 1 : ℕ) → FrequencyTest d k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * rate d k s n) ≤ worstError d k s n ∧
      worstError d k s n ≤ ENNReal.ofReal (C * rate d k s n) := by
  obtain ⟨C, hC, hupper⟩ := upper_of_bandApproximation hd hs upper
  suffices low : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * rate d k s n) ≤ worstError d k s n by
    obtain ⟨c, hc, hlow⟩ := low
    exact ⟨c, C, hc, hC, fun n hn ↦ ⟨hlow n hn, hupper n hn⟩⟩
  rcases lt_trichotomy s ((d : ℝ) * (k + 1 : ℕ)) with h | h | h
  · simpa only [rate, ite_eq_left h] using lower_of_oneFrequencyTest hs (subcritical h)
  · obtain ⟨c, hc, H⟩ := endpoint_of_frequencyTest (critical h)
    subst s
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    obtain ⟨f, _, hf, hlow⟩ := H n hn
    simp only [rate, lt_irrefl, ite_false, ite_true]
    exact hlow.trans (bestError_le_worstError hf)
  · simpa only [rate, ite_eq_right h.not_gt, ite_eq_right h.ne', div_eq_mul_inv] using
      saturation_lower hd k s

/-- The full statement of Theorem 1 follows from the three named analytic estimates. -/
theorem sharpRates_of_estimates
    (upper : ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → ∀ s, 0 < s → FourierBands d k s)
    (subcritical : ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → ∀ s, 0 < s →
      s < (d : ℝ) * (k + 1 : ℕ) → OneFrequencyLift d k s)
    (critical : ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → CommonRadonTest d k) : SharpRates := by
  intro d k hd hk s hs
  apply rates_of_estimates (by omega) hs
    (bandApproximation_of_fourierBudget hs (fourierBudget_of_bands (upper d k hd hk s hs)))
  · exact fun h ↦ oneFrequencyTest_of_lift (by omega) (subcritical d k hd hk s hs h)
  · exact fun _ ↦ frequencyTest_of_commonRadonTest (critical d k hd hk)

/-- Above the critical smoothness, one normalized monomial supplies the lower
bound and the dyadic construction approximates the entire Sobolev unit ball. -/
theorem sharpRates_supercritical {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {s : ℝ}
    (hs : (d : ℝ) * (k + 1 : ℕ) < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c / (n : ℝ) ^ (k + 1)) ≤ worstError d k s n ∧
      worstError d k s n ≤ ENNReal.ofReal (C / (n : ℝ) ^ (k + 1)) := by
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨c, hc, hl⟩ := saturation_lower hd k s
  obtain ⟨C, hC, hu⟩ := sobolev_upper hd hk hs₀
  refine ⟨c, C, hc, hC, fun n hn ↦ ⟨hl n hn, ?_⟩⟩
  simpa only [rate, ite_eq_right hs.not_gt, ite_eq_right hs.ne', div_eq_mul_inv] using hu n hn

/-- Two lower-bound constructions suffice to finish Theorem 1. The upper estimate
and the supercritical lower estimate are unconditional. -/
theorem sharpRates_of_lower_lifts
    (subcritical : ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → ∀ s, 0 < s →
      s < (d : ℝ) * (k + 1 : ℕ) → OneFrequencyLift d k s)
    (critical : ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → CommonRadonTest d k) : SharpRates := by
  intro d k hd hk s hs
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  apply rates_of_estimates (by omega) hs (sobolev_bandApproximation h k hk hs)
  · exact fun hlt ↦ oneFrequencyTest_of_lift (by omega) (subcritical _ k hd hk s hs hlt)
  · exact fun _ ↦ frequencyTest_of_commonRadonTest (critical _ k hd hk)

/-- Below the critical smoothness both bounds hold on the full restriction
Sobolev ball for every positive width. -/
theorem sharpRates_subcritical {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {s : ℝ}
    (hs : 0 < s) (hlt : s < (d:ℝ)*(k+1:ℕ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (n:ℝ)^(-s/d)) ≤ worstError d k s n ∧
      worstError d k s n ≤ ENNReal.ofReal (C * (n:ℝ)^(-s/d)) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c,hc,hl⟩ := lower_of_oneFrequencyTest hs (oneFrequencyTest_of_lift hd (oneFrequencyLift h k hk hs.le))
  obtain ⟨C,hC,hu⟩ := sobolev_upper hd hk hs
  exact ⟨c,C,hc,hC,fun n hn ↦ ⟨hl n hn, by simpa only [rate, ite_eq_left hlt] using hu n hn⟩⟩

/-- The fixed monomial gives the algebraic lower bound at critical smoothness.
The radial family in `SharpRates.lean` gives the logarithmic lower bound. -/
theorem critical_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    let s := (d:ℝ)*(k+1:ℕ)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c / (n:ℝ)^(k+1)) ≤ worstError d k s n ∧
      worstError d k s n ≤ ENNReal.ofReal (C * (Real.log (2+n) / n)^(k+1)) := by
  let s := (d:ℝ)*(k+1:ℕ)
  have hp : 0 < s := by dsimp [s]; positivity
  obtain ⟨c,hc,hl⟩ := saturation_lower hd k s
  obtain ⟨C,hC,hu⟩ := sobolev_upper hd hk hp
  exact ⟨c,C,hc,hC,fun n hn ↦ ⟨hl n hn, by simpa [rate,s,div_pow] using hu n hn⟩⟩

/-- The common multiscale spatial test suffices for the critical lower bound. -/
theorem sharpRates_of_endpoint
    (critical : ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → CommonRadonTest d k) : SharpRates := by
  apply sharpRates_of_lower_lifts _ critical
  intro d k hd hk s hs _
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact oneFrequencyLift h k hk hs.le

end ShallowSobolev
