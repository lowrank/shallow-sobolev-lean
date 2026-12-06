module

public import ShallowSobolev.PeriodicExtension
public import Mathlib.Data.Nat.Log

/-! # Dyadic truncation and energy of a periodic Sobolev extension

The lattice radius is the largest absolute coordinate. Parseval gives the exact
energy of the part outside a finite cube. Each nonconstant frequency belongs to
one shell and one distinguished coordinate, including frequencies with tied maxima.
-/

@[expose] public noncomputable section

open Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

def frequencyRadius {d : ℕ} (l : Fin d → ℤ) : ℕ :=
  univ.sup fun i ↦ (l i).natAbs

theorem coord_le_frequencyRadius {d : ℕ} (l : Fin d → ℤ) (i : Fin d) :
    (l i).natAbs ≤ frequencyRadius l :=
  le_sup (f := fun i ↦ (l i).natAbs) (mem_univ i)

theorem exists_peak {d : ℕ} [NeZero d] (l : Fin d → ℤ) :
    ∃ i : Fin d, (l i).natAbs = frequencyRadius l := by
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty fun i ↦ (l i).natAbs
  exact ⟨i, hi.symm⟩

def peakCoord {d : ℕ} [NeZero d] (l : Fin d → ℤ) : Fin d :=
  (exists_peak l).choose

theorem peakCoord_spec {d : ℕ} [NeZero d] (l : Fin d → ℤ) :
    (l (peakCoord l)).natAbs = frequencyRadius l := (exists_peak l).choose_spec

def frequencyCube (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Ioo (-(R : ℤ)) R

theorem mem_frequencyCube {d R : ℕ} [NeZero d] {l : Fin d → ℤ} :
    l ∈ frequencyCube d R ↔ frequencyRadius l < R := by
  simp only [frequencyCube, Fintype.mem_piFinset, mem_Ioo]
  constructor
  · intro h
    rw [← peakCoord_spec l]
    have ht := h (peakCoord l)
    omega
  · intro h i
    have ht := lt_of_le_of_lt (coord_le_frequencyRadius l i) h
    omega

def dyadicShell (d j : ℕ) : Finset (Fin d → ℤ) :=
  (frequencyCube d (2 ^ (j + 1))).filter (fun l ↦ 2 ^ j ≤ frequencyRadius l)

theorem mem_dyadicShell {d j : ℕ} [NeZero d] {l : Fin d → ℤ} :
    l ∈ dyadicShell d j ↔ 2 ^ j ≤ frequencyRadius l ∧ frequencyRadius l < 2 ^ (j + 1) := by
  simp only [dyadicShell, mem_filter, mem_frequencyCube, and_comm]

theorem shell_index {d : ℕ} [NeZero d] {l : Fin d → ℤ} (hl : 0 < frequencyRadius l) :
    l ∈ dyadicShell d (Nat.log 2 (frequencyRadius l)) :=
  mem_dyadicShell.mpr ⟨Nat.pow_log_le_self 2 hl.ne', Nat.lt_pow_succ_log_self (by decide) _⟩

theorem disjoint_dyadicShell {d j k : ℕ} [NeZero d] (hjk : j < k) :
    Disjoint (dyadicShell d j) (dyadicShell d k) := by
  apply disjoint_left.mpr
  intro l hl hk
  have h := (mem_dyadicShell.mp hl).2
  have h' := (mem_dyadicShell.mp hk).1
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hjk)) (lt_of_le_of_lt h' h)

def fourierProjection {d : ℕ} (S : Finset (Fin d → ℤ)) (U : PeriodicL2 d) : PeriodicL2 d :=
  ∑ l ∈ S, mFourierCoeff U l • mFourierLp 2 l

theorem fourierProjection_coeff {d : ℕ} (S : Finset (Fin d → ℤ)) (U : PeriodicL2 d)
    (l : Fin d → ℤ) : mFourierCoeff (fourierProjection S U) l =
      if l ∈ S then mFourierCoeff U l else 0 := by
  classical
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  rw [fourierProjection, ← coe_mFourierBasis]
  by_cases h : l ∈ S
  · rw [ite_eq_left h]
    exact mFourierBasis.orthonormal.inner_right_sum _ h
  · rw [ite_eq_right h, inner_sum]
    apply sum_eq_zero
    intro i hi
    have hli : l ≠ i := by rintro rfl; exact h hi
    simp only [inner_smul_right, orthonormal_iff_ite.mp mFourierBasis.orthonormal,
      ite_eq_right hli, mul_zero]

theorem periodic_parseval {d : ℕ} (U : PeriodicL2 d) :
    HasSum (fun l ↦ ‖mFourierCoeff U l‖ ^ 2) (‖U‖ ^ 2) := by
  have h : (∫ z, ‖U z‖ ^ 2) = ‖U‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, ← MeasureTheory.L2.inner_def]
  rw [← h]
  exact hasSum_sq_mFourierCoeff U

private theorem residual_coeff {d : ℕ} (U : PeriodicL2 d) (S : Finset (Fin d → ℤ))
    (l : Fin d → ℤ) : mFourierCoeff (U - fourierProjection S U) l =
      if l ∈ S then 0 else mFourierCoeff U l := by
  have h : mFourierCoeff (U - fourierProjection S U) l =
      mFourierCoeff U l - mFourierCoeff (fourierProjection S U) l := by
    simp only [← mFourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply]
  rw [h, fourierProjection_coeff]
  split <;> simp

/-- In a frequency cube complement the Japanese bracket dominates the corresponding
dyadic scale, with the period normalization written explicitly. -/
theorem radius_weight_le {d : ℕ} [NeZero d] {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T)
    (l : Fin d → ℤ) :
    ((frequencyRadius l : ℝ) / T) ^ s ≤ sobolevWeight s (latticePoint T l) := by
  have hco := PiLp.norm_apply_le (latticePoint T l) (peakCoord l)
  change |(l (peakCoord l) : ℝ) / T| ≤ _ at hco
  rw [abs_div, abs_of_pos hT] at hco
  have hr : (frequencyRadius l : ℝ) = |(l (peakCoord l) : ℝ)| := by
    rw [← peakCoord_spec l]
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg ((↑) : ℤ → ℝ) (Int.natCast_natAbs (l (peakCoord l)))
  have he : (((frequencyRadius l : ℝ) / T) ^ s) =
      (((frequencyRadius l : ℝ) / T) ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [he, sobolevWeight]
  apply Real.rpow_le_rpow (sq_nonneg _) _ (by positivity)
  rw [hr]
  linarith [pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hT.le) hco 2]

/-- Squared truncation error at radius R times its Sobolev weight. -/
theorem frequencyCube_tail {d R : ℕ} [NeZero d] {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T)
    (U : PeriodicL2 d)
    (hU : Summable fun l ↦
      (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2) :
    (((R : ℝ) / T) ^ s) ^ 2 * ‖U - fourierProjection (frequencyCube d R) U‖ ^ 2 ≤
      ∑' l, (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2 := by
  classical
  let S := frequencyCube d R
  let V := U - fourierProjection S U
  let a := ((R : ℝ) / T) ^ s
  have h := (periodic_parseval V).mul_left (a ^ 2)
  apply le_of_eq_of_le h.tsum_eq.symm
  apply h.summable.tsum_le_tsum _ hU
  intro l
  change a ^ 2 * ‖mFourierCoeff (U - fourierProjection S U) l‖ ^ 2 ≤ _
  rw [residual_coeff]
  by_cases hl : l ∈ S
  · rw [ite_eq_left hl, norm_zero, zero_pow (by decide), mul_zero]
    exact sq_nonneg _
  · rw [ite_eq_right hl, ← mul_pow]
    have hR : R ≤ frequencyRadius l := le_of_not_gt fun hlt ↦ hl (mem_frequencyCube.mpr hlt)
    have hsize : a ≤ sobolevWeight s (latticePoint T l) :=
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast hR) hT.le) hs).trans (radius_weight_le hs hT l)
    apply pow_le_pow_left₀ _ (mul_le_mul_of_nonneg_right hsize (norm_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)

/-- Uniform approximation on the physical ball by the real part of a finite Fourier
sum using a single periodic extension at every truncation radius. -/
theorem sobolev_fourier_truncation (d : ℕ) [NeZero d] {s T : ℝ} (hs : 0 ≤ s) (hT : 4 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Target d, restrictionNorm s f ≤ 1 → ∃ U : PeriodicL2 d,
      (Summable fun l ↦ (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2) ∧
      (∑' l, (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2) ≤ C ∧
      ∀ R : ℕ, (((R : ℝ) / T) ^ s) ^ 2 *
        ‖f - torusToBall d hT (fourierProjection (frequencyCube d R) U)‖ ^ 2 ≤ C := by
  obtain ⟨K, hK, H⟩ := periodic_sobolev_extension d hs hT
  let L := torusToBall d hT
  let B := max 1 (‖L‖ ^ 2)
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨B * K, mul_pos (zero_lt_one.trans_le hB) hK, fun f hf ↦ ?_⟩
  obtain ⟨U, hu, hS, hE⟩ := H f hf
  have he : f = L U := Lp.ext (hu.trans (torusToBall_ae hT U).symm)
  refine ⟨U, hS, hE.trans (le_mul_of_one_le_left hK.le hB), fun R ↦ ?_⟩
  let a := ((R : ℝ) / T) ^ s
  let V := U - fourierProjection (frequencyCube d R) U
  have hr : a ^ 2 * ‖V‖ ^ 2 ≤ K :=
    (frequencyCube_tail hs (by linarith) U hS).trans hE
  have hp := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm V) 2
  rw [mul_pow] at hp
  rw [he, ← map_sub]
  change a ^ 2 * ‖L V‖ ^ 2 ≤ B * K
  calc
    _ ≤ a ^ 2 * (‖L‖ ^ 2 * ‖V‖ ^ 2) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = ‖L‖ ^ 2 * (a ^ 2 * ‖V‖ ^ 2) := by ring
    _ ≤ B * K := mul_le_mul (le_max_right ..) hr (by positivity) (zero_le_one.trans hB)

end ShallowSobolev
