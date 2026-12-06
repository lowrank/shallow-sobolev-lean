module

public import ShallowSobolev.Upper

/-! # The squared Fourier-band budget

Here `u j` is the sum of the squared Fourier norms at level `j`. The hypothesis
`FourierBudget` expresses the approximation estimate for arbitrary allocations, prior to
choosing the optimal widths. -/

@[expose] public noncomputable section

open Finset
open scoped ENNReal

namespace ShallowSobolev

def bandLoss (p : ℕ) (a m : ℝ) : ℝ :=
  if a ≤ m then (a / m) ^ (2 * p) else 1

def FourierBudget (d k : ℕ) (s : ℝ) : Prop :=
  let p := k + 1
  let a : ℝ := 2 ^ d
  let b : ℝ := 2 ^ (s / p)
  ∃ A B S : ℝ, 0 < A ∧ 0 < B ∧ 0 < S ∧ ∀ f : Target d, restrictionNorm s f ≤ 1 →
    ∃ u : ℕ → ℝ, (∀ j, 0 ≤ u j) ∧ Summable (fun j ↦ u j * (b ^ j) ^ (2 * p)) ∧
      (∑' j, u j * (b ^ j) ^ (2 * p)) ≤ S ∧
      ∀ (J : ℕ) (m : ℕ → ℝ), (∀ j ≤ J, 0 ≤ m j) →
        ∀ n : ℕ, 1 + B * ∑ j ∈ range (J + 1), m j ≤ n →
          ∃ N : Network d n, ‖f - N.toLp k‖ ^ 2 ≤ A *
            ∑' j, u j * (if j ≤ J then bandLoss p (a ^ j) (m j) else 1)

theorem bandApproximation_of_fourierBudget {d k : ℕ} {s : ℝ} (hs : 0 < s)
    (H : FourierBudget d k s) : BandApproximation d k s := by
  obtain ⟨A, B, S, hA, hB, hS, H⟩ := H
  let p := k + 1
  let a : ℝ := 2 ^ d
  let b : ℝ := 2 ^ (s / p)
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have hb : 1 ≤ b := Real.one_le_rpow (by norm_num) (div_pos hs hp).le
  have hb₀ := zero_lt_one.trans_le hb
  have hbp : b ^ p = (2 : ℝ) ^ s := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ hp.ne']
  refine ⟨B, Real.sqrt (A * S), hB, Real.sqrt_pos.mpr (mul_pos hA hS), ?_⟩
  intro J n hn
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨u, hu, hsum, hSob, Hf⟩ := H f hf
  let m (j : ℕ) := a ^ j * b ^ (J - j)
  obtain ⟨N, herr⟩ := Hf J m (fun _ _ ↦ by dsimp [m]; positivity) n hn
  have hfactor (j : ℕ) :
      u j * (if j ≤ J then bandLoss p (a ^ j) (m j) else 1) = u j / (b ^ (J - j)) ^ (2 * p) := by
    by_cases hj : j ≤ J
    · have hav : a ^ j ≤ m j :=
        le_mul_of_one_le_right (pow_nonneg ha.le _) (one_le_pow₀ hb)
      have e : a ^ j / m j = 1 / b ^ (J - j) := by dsimp [m]; field_simp
      simp only [ite_eq_left hj, bandLoss, ite_eq_left hav, e, div_pow, one_pow, mul_one_div]
    · simp [hj, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hj)]
  change ‖f - N.toLp k‖ ^ 2 ≤
    A * ∑' j, u j * (if j ≤ J then bandLoss p (a ^ j) (m j) else 1) at herr
  simp_rw [hfactor] at herr
  have hterm (j : ℕ) : u j / (b ^ (J - j)) ^ (2 * p) ≤
      u j * (b ^ j) ^ (2 * p) / (b ^ J) ^ (2 * p) := by
    simpa using allocated_sq_error_le {j} J p hb u (fun i _ ↦ hu i)
  have hr := hsum.div_const ((b ^ J) ^ (2 * p))
  have hl := Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hu j) (by positivity)) hterm hr
  have he := hl.tsum_le_tsum hterm hr
  rw [tsum_div_const] at he
  have htotal := herr.trans (mul_le_mul_of_nonneg_left
    (he.trans (div_le_div_of_nonneg_right hSob (by positivity))) hA.le)
  have hden : (b ^ J) ^ (2 * p) = (((2 : ℝ) ^ s) ^ J) ^ 2 := by
    rw [← hbp, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hden, ← mul_div_assoc] at htotal
  rw [bestError_eq_iInf]
  have err : ‖f - N.toLp k‖ ≤ Real.sqrt (A * S) / ((2 : ℝ) ^ s) ^ J := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rwa [div_pow, Real.sq_sqrt (mul_pos hA hS).le]
  exact (iInf_le (fun G : Network d n ↦ ENNReal.ofReal ‖f - G.toLp k‖) N).trans
    (ENNReal.ofReal_le_ofReal err)

end ShallowSobolev
