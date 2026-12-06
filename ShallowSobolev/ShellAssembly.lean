module

public import ShallowSobolev.BandCoordinates
public import ShallowSobolev.Budget

/-! # Finite shell sums for the Sobolev upper bound -/

@[expose] public noncomputable section

open Finset UnitAddTorus MeasureTheory

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

def shellComponent {d : ℕ} [NeZero d] (j : ℕ) (i : Fin d) :=
  (dyadicShell d j).filter (fun l ↦ peakCoord l = i)

theorem component_longitudinal {d j : ℕ} [NeZero d] (i : Fin d) {l : Fin d → ℤ}
    (hl : l ∈ shellComponent j i) :
    (2 : ℝ) ^ j ≤ |(l i : ℝ)| ∧ |(l i : ℝ)| < 2 * 2 ^ j := by
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
  have h := mem_dyadicShell.mp h₁
  rw [← h₂, ← peakCoord_spec l] at *
  have ha : ((l (peakCoord l)).natAbs : ℝ) = |(l (peakCoord l) : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg ((↑) : ℤ → ℝ) (Int.natCast_natAbs (l (peakCoord l)))
  rw [← ha]
  simpa only [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (show ((2 ^ j : ℕ) : ℝ) ≤ _ ∧ _ < ((2 ^ (j + 1) : ℕ) : ℝ) by exact_mod_cast h)

theorem component_transverse {d j : ℕ} [NeZero d] (i : Fin d) {l : Fin d → ℤ}
    (hl : l ∈ shellComponent j i) (a : Fin d) : |(l a : ℝ)| ≤ 2 * (2 : ℝ) ^ j := by
  have h := (coord_le_frequencyRadius l a).trans (mem_dyadicShell.mp (mem_filter.mp hl).1).2.le
  have ha : ((l a).natAbs : ℝ) = |(l a : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg ((↑) : ℤ → ℝ) (Int.natCast_natAbs (l a))
  rw [← ha]
  exact_mod_cast (by simpa only [pow_succ'] using h)

theorem disjoint_component_modes {d j k : ℕ} [NeZero d] (i : Fin d) (hjk : j ≠ k) :
    Disjoint ((shellComponent j i).image (fun l ↦ l i))
      ((shellComponent k i).image (fun l ↦ l i)) := by
  apply disjoint_left.mpr
  intro m hj hk
  obtain ⟨l, hl, he⟩ := mem_image.mp hj
  obtain ⟨l', hl', he'⟩ := mem_image.mp hk
  have h₁ := component_longitudinal i hl
  have h₂ := component_longitudinal i hl'
  rw [he] at h₁
  rw [he'] at h₂
  rcases lt_or_gt_of_ne hjk with h | h
  · have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j + 1 ≤ k from h)
    rw [pow_succ'] at hp
    linarith [h₁.2, h₂.1]
  · have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ j from h)
    rw [pow_succ'] at hp
    linarith [h₂.2, h₁.1]

private theorem cube_one (d : ℕ) [NeZero d] : frequencyCube d 1 = {0} := by
  ext l
  rw [frequencyCube, Fintype.mem_piFinset, mem_singleton]
  constructor
  · intro h
    funext j
    have hj := mem_Ioo.mp (h j)
    change l j = 0
    omega
  · rintro rfl j
    simp

private theorem cube_split (d j : ℕ) [NeZero d] :
    frequencyCube d (2 ^ (j + 1)) = frequencyCube d (2 ^ j) ∪ dyadicShell d j := by
  ext l
  simp only [mem_union, mem_frequencyCube, mem_dyadicShell]
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)
  omega

private theorem split_disjoint (d j : ℕ) [NeZero d] :
    Disjoint (frequencyCube d (2 ^ j)) (dyadicShell d j) :=
  disjoint_left.mpr fun _ hl hs ↦ (not_le_of_gt (mem_frequencyCube.mp hl)) (mem_dyadicShell.mp hs).1

theorem cube_component_sum {d : ℕ} [NeZero d] (J : ℕ) {A : Type*} [AddCommMonoid A]
    (F : (Fin d → ℤ) → A) :
    (∑ l ∈ frequencyCube d (2 ^ (J + 1)), F l) =
      F 0 + ∑ i : Fin d, ∑ j : Fin (J + 1), ∑ l ∈ shellComponent (j : ℕ) i, F l := by
  have h (j : ℕ) : (∑ l ∈ dyadicShell d j, F l) = ∑ i : Fin d, ∑ l ∈ shellComponent j i, F l :=
    (sum_fiberwise (dyadicShell d j) peakCoord F).symm
  have all (J : ℕ) : (∑ l ∈ frequencyCube d (2 ^ J), F l) =
      F 0 + ∑ j ∈ range J, ∑ i : Fin d, ∑ l ∈ shellComponent j i, F l := by
    induction J with
    | zero => simp [cube_one]
    | succ j ih =>
      rw [cube_split, sum_union (split_disjoint d j), ih, h, sum_range_succ, add_assoc]
  rw [all, ← Fin.sum_univ_eq_sum_range, sum_comm]

/-- Weight of the optimal allocation at a retained level, after normalizing by
the requested truncation scale. -/
theorem allocation_weight (k J j : ℕ) (s : ℝ) (hj : j ≤ J) :
    (((2 : ℝ) ^ s) ^ J) ^ 2 * (1 / (((2 : ℝ) ^ (s / (k + 1 : ℕ))) ^ (J - j))) ^
      (2 * (k + 1)) = (((2 : ℝ) ^ s) ^ j) ^ 2 := by
  let b : ℝ := 2 ^ (s / (k + 1 : ℕ))
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hbp : b ^ (k + 1) = (2 : ℝ) ^ s := by
    dsimp only [b]
    rw [← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity)]
  let a := (2 : ℝ) ^ s
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  change (a ^ J) ^ 2 * (1 / b ^ (J - j)) ^ (2 * (k + 1)) = _
  have hv : (b ^ (J-j)) ^ (k+1) = a ^ (J-j) := by
    rw [← pow_mul, mul_comm (J-j) (k+1), pow_mul, hbp]
  rw [mul_comm 2 (k + 1), pow_mul, div_pow, one_pow, hv]
  change (a ^ J) ^ 2 * (1 / a ^ (J-j)) ^ 2 = (a ^ j) ^ 2
  rw [← mul_pow]
  congr 1
  have hden : a ^ (J-j) ≠ 0 := (pow_pos ha _).ne'
  rw [one_div, ← div_eq_mul_inv, div_eq_iff hden, ← pow_add, Nat.add_sub_of_le hj]

theorem allocated_component_energy {d : ℕ} [NeZero d] (k J : ℕ) {s T : ℝ}
    (hs : 0 ≤ s) (hT : 0 < T) (U : PeriodicL2 d)
    (hS : Summable fun l ↦ (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2) :
    (((2 : ℝ) ^ s) ^ J) ^ 2 *
      (∑ i : Fin d, ∑ j : Fin (J + 1),
        (1 / (((2 : ℝ) ^ (s / (k + 1 : ℕ))) ^ (J - j))) ^ (2 * (k + 1)) *
          ∑ l ∈ shellComponent (j : ℕ) i, ‖mFourierCoeff U l‖ ^ 2) ≤
      (T ^ s) ^ 2 * ∑' l, (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2 := by
  let e (l : Fin d → ℤ) := (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2
  have hn (i : Fin d) (j : Fin (J + 1)) (l : Fin d → ℤ) (hl : l ∈ shellComponent (j : ℕ) i) :
      (((2 : ℝ) ^ s) ^ (j : ℕ)) ^ 2 * ‖mFourierCoeff U l‖ ^ 2 ≤ (T ^ s) ^ 2 * e l := by
    have hrad := (mem_dyadicShell.mp (mem_filter.mp hl).1).1
    have hR : (2 : ℝ) ^ (j : ℕ) ≤ frequencyRadius l := by exact_mod_cast hrad
    have hweight := (Real.rpow_le_rpow (x := (2 : ℝ) ^ (j : ℕ) / T) (by positivity)
      (div_le_div_of_nonneg_right hR hT.le) hs).trans (radius_weight_le hs hT l)
    rw [Real.div_rpow (by positivity) hT.le, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (j : ℝ) s, Real.rpow_mul_natCast (by norm_num)] at hweight
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hT s)).mp hweight
    dsimp only [e]
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (sobolevWeight s (latticePoint T l) * T ^ s) * ‖mFourierCoeff U l‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ = _ := by ring
  have hpart : (∑ i : Fin d, ∑ j : Fin (J + 1), ∑ l ∈ shellComponent (j : ℕ) i, e l) ≤
      ∑' l, e l := by
    apply le_trans _ (hS.sum_le_tsum (frequencyCube d (2 ^ (J+1))) (fun _ _ ↦ sq_nonneg _))
    rw [cube_component_sum]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin (J + 1), ∑ l ∈ shellComponent (j : ℕ) i, (T ^ s) ^ 2 * e l := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_assoc, allocation_weight k J j s (Nat.le_of_lt_succ j.isLt), mul_sum]
      exact sum_le_sum (hn i j)
    _ = (T ^ s) ^ 2 * (∑ i : Fin d, ∑ j : Fin (J + 1), ∑ l ∈ shellComponent (j : ℕ) i, e l) := by
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpart (sq_nonneg _)

theorem physical_zero_mode {d k : ℕ} {T : ℝ} (hT : 4 ≤ T) (U : PeriodicL2 d) :
    ∃ G : Network d 1, G.toLp k = torusToBall d hT (mFourierCoeff U 0 • mFourierLp 2 0) := by
  let c := mFourierCoeff U 0
  let G : Network d 1 := fun _ ↦ ⟨c.re, 0, 1⟩
  refine ⟨G, Lp.ext ?_⟩
  have hmode : c • mFourierLp (d := Fin d) 2 0 =ᵐ[volume] fun _ ↦ c := by
    filter_upwards [Lp.coeFn_smul c (mFourierLp (d := Fin d) 2 0), coeFn_mFourierLp 2 (0 : Fin d → ℤ)]
      with z hz he
    simp only [hz, Pi.smul_apply, he, mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  filter_upwards [G.coeFn_toLp k, torusToBall_ae hT (c • mFourierLp 2 (0 : Fin d → ℤ)),
    torus_ae_on_ball hT hmode] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp [G, Network.eval, Neuron.eval]

end ShallowSobolev
