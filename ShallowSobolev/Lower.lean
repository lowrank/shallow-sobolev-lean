module

public import ShallowSobolev.Problem

/-! # The one-frequency lower bound

The cone test produces a target and, for each network, a nearby function orthogonal to
that network. This module gives the Hilbert space estimate and normalizes the target
in the restriction Sobolev norm.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ShallowSobolev

theorem norm_sub_lower_of_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g z : E} (hz : ‖f - z‖ ≤ ‖f‖ / 2) (hg : ⟪g, z⟫_ℝ = 0) : ‖f‖ / 3 ≤ ‖f - g‖ := by
  by_cases hf : f = 0
  · simp [hf]
  have hpos := norm_pos_iff.mpr hf
  have h₁ := real_inner_le_norm f (f - z)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h₁
  have h₂ := real_inner_le_norm (f - g) z
  rw [inner_sub_left, hg, sub_zero] at h₂
  have h₃ : ‖z‖ ≤ ‖f‖ + ‖f - z‖ := by simpa using norm_sub_le f (f - z)
  have h₄ : ‖f‖ ^ 2 / 2 ≤ ‖f - g‖ * (3 * ‖f‖ / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg f),
      mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 3 * ‖f‖ / 2 by linarith) (norm_nonneg (f - g))]
  exact (mul_le_mul_iff_left₀ hpos).mp (by nlinarith [h₄])

/-- The norm and annihilation estimates obtained from the one-frequency Radon test.
The target and its extension are chosen before the network. -/
def OneFrequencyTest (d k : ℕ) (s : ℝ) : Prop :=
  let t := (k : ℝ) + ((d : ℝ) + 1) / 2
  ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (q : ℕ) (z : Target d) (F : Extension d),
      0 < q ∧ (q : ℝ) ≤ K * (n : ℝ) ^ (1 / (d : ℝ)) ∧ Extends F z ∧
      globalNorm s F ≤ ENNReal.ofReal (B * (q : ℝ) ^ (s + t)) ∧
      A * (q : ℝ) ^ t ≤ ‖z‖ ∧ ∀ N : Network d n, ∃ y : Target d,
        ‖z - y‖ ≤ ‖z‖ / 2 ∧ ⟪N.toLp k, y⟫_ℝ = 0

theorem lower_of_oneFrequencyTest {d k : ℕ} {s : ℝ} (hs : 0 < s) (H : OneFrequencyTest d k s) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (n : ℝ) ^ (-s / d)) ≤ worstError d k s n := by
  obtain ⟨A, B, K, hA, hB, hK, H⟩ := H
  let t := (k : ℝ) + ((d : ℝ) + 1) / 2
  refine ⟨A / (3 * B * K ^ s), by positivity, ?_⟩
  intro n hn
  obtain ⟨q, z, F, hq, hsize, hF, hSob, hnorm, htest⟩ := H n hn
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := (B * (q : ℝ) ^ (s + t))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hunit : restrictionNorm s (r • z) ≤ 1 := by
    apply (iInf₂_le (f := fun F (_ : Extends F (r • z)) ↦ globalNorm s F) _ (hF.smul r)).trans
    rw [globalNorm_smul, abs_of_pos hr]
    apply le_trans (show ENNReal.ofReal r * globalNorm s F ≤
      ENNReal.ofReal r * ENNReal.ofReal (B * (q : ℝ) ^ (s + t)) by gcongr)
    rw [← ENNReal.ofReal_mul hr.le]
    change ENNReal.ofReal ((B * (q : ℝ) ^ (s + t))⁻¹ * (B * (q : ℝ) ^ (s + t))) ≤ 1
    rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  apply le_trans ?_ (le_iSup₂ (f := fun f _ ↦ bestError k n f) (r • z) hunit)
  rw [bestError_eq_iInf]
  refine le_iInf fun N ↦ ENNReal.ofReal_le_ofReal ?_
  let G := (N.scale r⁻¹).toLp k
  obtain ⟨y, hy, horth⟩ := htest (N.scale r⁻¹)
  have hdist : ‖z‖ / 3 ≤ ‖z - G‖ := norm_sub_lower_of_test hy horth
  have he : r • z - N.toLp k = r • (z - G) := by
    simp [G, smul_sub, Network.toLp_scale, smul_smul, hr.ne']
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hqs : (q : ℝ) ^ s ≤ K ^ s * (n : ℝ) ^ (s / d) := by
    have h := Real.rpow_le_rpow hq'.le hsize hs.le
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hn'.le] at h
    simpa only [one_div_mul_eq_div] using h
  calc
    _ = A / (3 * B * (K ^ s * (n : ℝ) ^ (s / d))) := by
      rw [neg_div, Real.rpow_neg hn'.le]
      ring
    _ ≤ A / (3 * B * (q : ℝ) ^ s) :=
      div_le_div_of_nonneg_left hA.le (by positivity)
        (mul_le_mul_of_nonneg_left hqs (by positivity))
    _ = r * ((A * (q : ℝ) ^ t) / 3) := by
      dsimp [r]
      rw [Real.rpow_add hq']
      field_simp
    _ ≤ r * (‖z‖ / 3) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist hr.le

end ShallowSobolev
