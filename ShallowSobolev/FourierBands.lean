module

public import ShallowSobolev.Budget
public import ShallowSobolev.ShiftSelection
public import Mathlib.Analysis.Fourier.AddCircle

/-! # From individual Fourier bands on the cube to the width budget on the ball

Each level has one component for each distinguished coordinate. Orthogonality of
the mean errors holds before restriction to the ball. We select the shifts in
this Hilbert direct sum and then apply the bounded map summing the restrictions.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ShallowSobolev

def cubeVolume (d : ℕ) : Measure (Space d) :=
  volume.restrict {x | ∀ i, |x i| < Real.pi}

abbrev CubeTarget (d : ℕ) := Lp ℝ 2 (cubeVolume d)
abbrev BandSpace (d : ℕ) := PiLp 2 (fun _ : Fin d ↦ CubeTarget d)

private theorem ballVolume_le_cubeVolume (d : ℕ) : ballVolume d ≤ cubeVolume d := by
  apply Measure.restrict_mono_set
  intro x hx i
  have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have h := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h
  exact h.trans_lt (hx'.trans_le (by linarith [Real.two_le_pi]))

def sumOnBall (d : ℕ) : BandSpace d →L[ℝ] Target d :=
  let restrict : CubeTarget d →L[ℝ] Target d :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num) (by simpa using ballVolume_le_cubeVolume d)
  ∑ i : Fin d, restrict.comp (PiLp.proj 2 _ i)

def bandTail {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (F : ℕ → E) (J : ℕ) : E :=
  ∑' j : ℕ, F (j + (J + 1))

/-- The network of one level, with its error in the coordinate-wise Hilbert sum
on the cube. All of its shifts use the same width. -/
structure ShiftedBand (d : ℕ) where
  width : ℕ
  network : UnitAddCircle → Network d width
  error : UnitAddCircle → BandSpace d

/-- Periodic Sobolev extension, the dyadic Fourier decomposition, and the one-band
network estimates. The frequency support conditions enter as inner products of the
means on the cube, before any choice of shifts or aggregation of the networks. -/
def FourierBands (d k : ℕ) (s : ℝ) : Prop :=
  let p := k + 1
  let a : ℝ := 2 ^ d
  let b : ℝ := 2 ^ (s / p)
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  ∃ A B S : ℝ, 0 < A ∧ 0 < B ∧ 0 < S ∧ ∀ f : Target d, restrictionNorm s f ≤ 1 →
    ∃ (base : Network d 1) (F : ℕ → BandSpace d) (u : ℕ → ℝ),
      Summable F ∧ f = base.toLp k + sumOnBall d (∑' j, F j) ∧
      (∀ j, 0 ≤ u j) ∧ Summable u ∧ Summable (fun j ↦ u j * (b ^ j) ^ (2 * p)) ∧
      (∑' j, u j * (b ^ j) ^ (2 * p)) ≤ S ∧ (∀ J, ‖bandTail F J‖ ^ 2 ≤ A * bandTail u J) ∧
      ∀ (J : ℕ) (m : ℕ → ℝ), (∀ j ≤ J, 0 ≤ m j) → ∃ G : Fin (J + 1) → ShiftedBand d,
        (∀ j, ((G j).width : ℝ) ≤ B * m j) ∧
        (∀ j θ, ((G j).network θ).toLp k = sumOnBall d (F j - (G j).error θ)) ∧
        (∀ j, Integrable (G j).error μ) ∧
        (∀ j θ, ‖(G j).error θ‖ ≤ Real.sqrt (A * (u j * bandLoss p (a ^ (j : ℕ)) (m j)))) ∧
        (∀ j, ⟪bandTail F J, ∫ θ, (G j).error θ ∂μ⟫_ℝ = 0) ∧
        ∀ i j, i ≠ j → ⟪∫ θ, (G i).error θ ∂μ, ∫ θ, (G j).error θ ∂μ⟫_ℝ = 0

theorem fourierBudget_of_bands {d k : ℕ} {s : ℝ} (H : FourierBands d k s) :
    FourierBudget d k s := by
  obtain ⟨A, B, S, hA, hB, hS, H⟩ := H
  let p := k + 1
  let T := sumOnBall d
  let a : ℝ := 2 ^ d
  let K := (‖T‖ + 1) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * (5 * A), B, S, by positivity, hB, hS, fun f hf ↦ ?_⟩
  obtain ⟨base, F, u, hF, hrep, hu, hus, hs, hsob, htail, HG⟩ := H f hf
  refine ⟨u, hu, hs, hsob, fun J m hm n hn ↦ ?_⟩
  obtain ⟨G, hw, hnet, hi, he, hr, horth⟩ := HG J m hm
  let loss (j : ℕ) := u j * bandLoss p (a ^ j) (m j)
  let h (j : Fin (J + 1)) := Real.sqrt (A * loss j)
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  obtain ⟨t, ht⟩ := choose_band_shifts (μ := μ) univ (fun j ↦ (G j).error) h (bandTail F J)
    (fun j _ ↦ hi j) (fun j _ ↦ he j) (fun j _ ↦ hr j) (fun i _ j _ ↦ horth i j)
  obtain ⟨G', hG'⟩ := Network.sum univ (fun j ↦ (G j).width) (fun j ↦ (G j).network (t j)) k
  let net : Network d (1 + ∑ j, (G j).width) := Fin.addCases base G'
  have hcount : 1 + ∑ j, (G j).width ≤ n := by
    have hle := sum_le_sum (s := univ) fun j _ ↦ hw j
    rw [← mul_sum, Fin.sum_univ_eq_sum_range m (J + 1)] at hle
    exact_mod_cast (show (1 : ℝ) + ∑ j, ((G j).width : ℝ) ≤ n by linarith)
  obtain ⟨net', heq⟩ := net.pad hcount k
  refine ⟨net', ?_⟩
  let r := bandTail F J + ∑ j, (G j).error (t j)
  have hres : f - net'.toLp k = T r := by
    have htotal : (∑' i, F i) = (∑ j : Fin (J + 1), F j) + bandTail F J := by
      rw [Fin.sum_univ_eq_sum_range F (J + 1)]
      exact (hF.sum_add_tsum_nat_add _).symm
    rw [hrep, htotal, heq, show net.toLp k = _ from Network.toLp_append base G' k, hG']
    simp only [hnet, r, T, map_add, map_sub, map_sum, sum_sub_distrib]
    abel
  have hl (j : ℕ) : 0 ≤ loss j := by
    dsimp [loss, bandLoss]
    split
    · rename_i hh
      have hpos : 0 < a ^ j := by dsimp [a]; positivity
      exact mul_nonneg (hu j) (pow_nonneg (div_nonneg hpos.le (hpos.le.trans hh)) _)
    · simpa using hu j
  have hsq (j : Fin (J + 1)) : (h j) ^ 2 = A * loss j := Real.sq_sqrt (mul_nonneg hA.le (hl _))
  have hsum : ‖r‖ ^ 2 ≤ 5 * A * ((∑ j ∈ range (J + 1), loss j) + bandTail u J) := by
    change ‖r‖ ^ 2 ≤ _ at ht
    simp only [hsq, ← mul_sum, Fin.sum_univ_eq_sum_range loss (J + 1)] at ht
    have hrem : 0 ≤ bandTail u J := tsum_nonneg (fun j ↦ hu _)
    nlinarith [htail J, mul_nonneg hA.le hrem]
  let L (j : ℕ) := u j * (if j ≤ J then bandLoss p (a ^ j) (m j) else 1)
  have Ltail (j : ℕ) : L (j + (J + 1)) = u (j + (J + 1)) := by
    simp [L, show ¬ j + (J + 1) ≤ J by omega]
  have hsL : Summable L := by
    apply (summable_nat_add_iff (J + 1)).mp
    simpa only [Ltail] using (summable_nat_add_iff (J + 1)).mpr hus
  have hL : ∑' j, L j = (∑ j ∈ range (J + 1), loss j) + bandTail u J := by
    rw [← hsL.sum_add_tsum_nat_add (J + 1)]
    simp only [Ltail, bandTail, add_left_inj]
    exact sum_congr rfl fun j hj ↦ by simp [L, loss, mem_range_succ_iff.mp hj]
  change ‖f - net'.toLp k‖ ^ 2 ≤ (K * (5 * A)) * ∑' j, L j
  rw [hres, hL, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hK.le)
  have hop := T.le_opNorm r
  have hopen : ‖T r‖ ≤ (‖T‖ + 1) * ‖r‖ :=
    hop.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  simpa only [K, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hopen 2

end ShallowSobolev
