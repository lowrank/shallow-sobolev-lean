module

public import ShallowSobolev.BandSelection
public import ShallowSobolev.ShellAssembly
import Mathlib.Algebra.Order.Chebyshev

/-! # Upper approximation rate on the full Sobolev unit ball -/

@[expose] public noncomputable section

open Finset MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

/-- Aggregate all retained levels in a single distinguished coordinate. -/
theorem coordinate_shell_sum (h k : ℕ) (hk : 1 ≤ k) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ (J : ℕ) (v : Fin (J + 1) → ℝ), (∀ j, 1 ≤ v j) →
      ∀ (i : Fin (h + 1)) (T : ℝ) (hT : 4 ≤ T) (U : PeriodicL2 (h + 1)),
      ∃ (n : ℕ) (G : Network (h + 1) n) (r : PeriodicL2 (h + 1)),
        (n : ℝ) ≤ B * ∑ j : Fin (J + 1), ((2 : ℝ) ^ (h + 1)) ^ (j : ℕ) * v j ∧
        G.toLp k = torusToBall (h + 1) hT
          ((∑ j : Fin (J + 1), fourierProjection (shellComponent (j : ℕ) i) U) - r) ∧
        ‖r‖ ^ 2 ≤ C * ∑ j : Fin (J + 1), (1 / v j) ^ (2 * (k + 1)) *
          ∑ l ∈ shellComponent (j : ℕ) i, ‖mFourierCoeff U l‖ ^ 2 := by
  classical
  obtain ⟨C, hC, H⟩ := coordinate_approximation h k hk
  let B := (2 * ((h : ℝ) + 2) + (k + 1 : ℕ)) * 4 ^ h
  refine ⟨B, 5 * C, by dsimp [B]; positivity, by positivity, fun J v hv i T hT U ↦ ?_⟩
  let S (j : Fin (J + 1)) := shellComponent (j : ℕ) i
  have H' (j : Fin (J + 1)) :=
    H i (2 ^ (j : ℕ)) (v j) T (one_le_pow₀ (by norm_num)) (hv j) hT (S j) U
      (fun _ hl ↦ component_longitudinal i hl) (fun _ hl ↦ component_transverse i hl)
  choose w G r hw hG her hm using H'
  let E (j : Fin (J+1)) := (1 / v j) ^ (2 * (k+1)) * ∑ l ∈ S j, ‖mFourierCoeff U l‖ ^ 2
  let e (j : Fin (J+1)) (θ : UnitAddCircle) := profileLp i (r j θ)
  have he (j : Fin (J+1)) : Integrable (e j) AddCircle.haarAddCircle :=
    ((profileLp i).continuous.comp (r j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (j : Fin (J+1)) : (∫ θ, e j θ ∂AddCircle.haarAddCircle) =
      profileLp i (∫ θ, r j θ ∂AddCircle.haarAddCircle) :=
    (profileLp i).integral_comp_comm ((r j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hE (j : Fin (J+1)) : 0 ≤ E j := by
    dsimp only [E]
    exact mul_nonneg (pow_nonneg (one_div_nonneg.mpr (zero_le_one.trans (hv j))) _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq (j : Fin (J+1)) : (Real.sqrt (C * E j)) ^ 2 = C * E j :=
    Real.sq_sqrt (mul_nonneg hC.le (hE j))
  obtain ⟨θ, hθ⟩ := choose_band_shifts (μ := AddCircle.haarAddCircle) univ e
    (fun j ↦ Real.sqrt (C * E j)) 0 (fun j _ ↦ he j)
    (fun j _ θ ↦ by
      apply Real.le_sqrt_of_sq_le
      simpa only [E, mul_assoc] using her j θ) (by simp) (fun a _ b _ hab ↦ by
      rw [hb, hb]
      exact profileLp_orthogonal i (disjoint_component_modes i (fun h ↦ hab (Fin.ext h))) (hm a) (hm b))
  simp only [zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0), hsq, ← mul_sum] at hθ
  obtain ⟨N, hN⟩ := Network.sum univ w (fun j ↦ G j (θ j)) k
  refine ⟨∑ j, w j, N, ∑ j, e j (θ j), ?_, ?_, ?_⟩
  · rw [Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro j _
    have hj : ((2 : ℝ) ^ (j : ℕ)) ^ (h+1) = ((2 : ℝ) ^ (h+1)) ^ (j : ℕ) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    simpa only [B, hj, mul_assoc] using hw j
  · rw [hN]
    simp only [hG, map_sub, map_sum, sum_sub_distrib, e, S]
  · simpa only [E, mul_assoc] using hθ

private theorem sum_norm_square {E : Type*} [SeminormedAddCommGroup E] {d : ℕ} (f : Fin d → E) :
    ‖∑ i, f i‖ ^ 2 ≤ d * ∑ i, ‖f i‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa only [card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ ‖f i‖)

private theorem dyadic_tail {d : ℕ} [NeZero d] {s : ℝ} (hs : 0 ≤ s) (J : ℕ)
    (U : PeriodicL2 d)
    (hS : Summable fun l ↦ (sobolevWeight s (latticePoint 4 l) * ‖mFourierCoeff U l‖) ^ 2)
    {K : ℝ} (hK : (∑' l, (sobolevWeight s (latticePoint 4 l) * ‖mFourierCoeff U l‖) ^ 2) ≤ K) :
    (((2 : ℝ) ^ s) ^ J) ^ 2 * ‖U - fourierProjection (frequencyCube d (2 ^ (J+1))) U‖ ^ 2 ≤
      ((4 : ℝ) ^ s) ^ 2 * K := by
  let R : ℕ := 2 ^ (J+1)
  let a := ((2 : ℝ) ^ s) ^ J
  let t := ((R : ℝ) / 4) ^ s
  let V := U - fourierProjection (frequencyCube d R) U
  have ht : t ^ 2 * ‖V‖ ^ 2 ≤ K := (frequencyCube_tail hs (by norm_num) U hS).trans hK
  have ha : a ≤ 4 ^ s * t := by
    dsimp only [a, t, R]
    rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
      ← Real.rpow_mul_natCast (by norm_num), mul_comm s, Real.rpow_natCast_mul (by norm_num)]
    apply Real.rpow_le_rpow (by positivity) _ hs
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
  change a ^ 2 * ‖V‖ ^ 2 ≤ _
  calc
    _ ≤ (4 ^ s * t) ^ 2 * ‖V‖ ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by dsimp [a]; positivity) ha 2) (sq_nonneg _)
    _ = ((4 : ℝ) ^ s) ^ 2 * (t ^ 2 * ‖V‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

/-- Dyadic network approximation for the whole Sobolev unit ball. -/
theorem sobolev_bandApproximation (h k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    BandApproximation (h + 1) k s := by
  classical
  let d := h + 1
  let L := torusToBall (h + 1) (le_refl (4 : ℝ))
  obtain ⟨B, C, hB, hC, H⟩ := coordinate_shell_sum h k hk
  obtain ⟨K, hK, Hext⟩ := periodic_sobolev_extension (h + 1) hs.le (le_refl (4 : ℝ))
  let A := ((4 : ℝ) ^ s) ^ 2 * K
  let D := Real.sqrt (2 * (A + (d : ℝ) * C * A))
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hL : 0 < ‖L‖ + 1 := by positivity
  refine ⟨(d : ℝ) * B, (‖L‖ + 1) * D, mul_pos hd hB, mul_pos hL hD, fun J n hn ↦ ?_⟩
  apply iSup₂_le
  intro f hf
  obtain ⟨U, hu, hsum, hSob⟩ := Hext f hf
  have hfU : f = L U := Lp.ext (hu.trans (torusToBall_ae (le_refl (4 : ℝ)) U).symm)
  let b := (2 : ℝ) ^ (s / (k + 1 : ℕ))
  let v (j : Fin (J+1)) := b ^ (J - (j : ℕ))
  have hb : 1 ≤ b := Real.one_le_rpow (by norm_num) (div_nonneg hs.le (by positivity))
  have hv (j) : 1 ≤ v j := one_le_pow₀ hb
  choose w G r hw hG hr using fun i ↦ H J v hv i 4 le_rfl U
  obtain ⟨G', hG'⟩ := Network.sum univ w G k
  obtain ⟨base, hbase⟩ := physical_zero_mode (k := k) (le_refl (4 : ℝ)) U
  let joined : Network (h + 1) (1 + ∑ i, w i) := Fin.addCases base G'
  have hcount : 1 + ∑ i, w i ≤ n := by
    have hl := sum_le_sum (s := univ) fun i _ ↦ hw i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((2 : ℝ) ^ (h+1)) ^ j * b ^ (J - j))] at hl
    change 1 + (d : ℝ) * B * bandWidth _ b J ≤ n at hn
    change (∑ i, (w i : ℝ)) ≤ (d : ℝ) * (B * bandWidth _ b J) at hl
    exact_mod_cast (show 1 + ∑ i, (w i : ℝ) ≤ n by linarith [mul_assoc (d : ℝ) B (bandWidth ((2 : ℝ)^(h+1)) b J)])
  obtain ⟨net, hnet⟩ := joined.pad hcount k
  let S := frequencyCube (h + 1) (2 ^ (J + 1))
  let V := U - fourierProjection S U
  have hproj : fourierProjection S U = (mFourierCoeff U 0 • mFourierLp 2 0) +
      ∑ i, ∑ j : Fin (J+1), fourierProjection (shellComponent (j : ℕ) i) U :=
    cube_component_sum J (fun l ↦ mFourierCoeff U l • mFourierLp 2 l)
  have hres : f - net.toLp k = L (V + ∑ i, r i) := by
    rw [hfU, hnet, show joined.toLp k = _ from Network.toLp_append base G' k, hbase, hG']
    change L U - (L (mFourierCoeff U 0 • mFourierLp 2 0) + ∑ i, (G i).toLp k) = _
    simp only [hG, ← map_sum, ← map_add, ← map_sub, sum_sub_distrib, V, hproj, L]
    congr 1
    abel
  let a := ((2 : ℝ) ^ s) ^ J
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : a ^ 2 * ‖V‖ ^ 2 ≤ A := dyadic_tail hs.le J U hsum hSob
  let E (i : Fin (h + 1)) := ∑ j : Fin (J+1), (1 / v j) ^ (2 * (k+1)) *
    ∑ l ∈ shellComponent (j : ℕ) i, ‖mFourierCoeff U l‖ ^ 2
  have hE : a ^ 2 * ∑ i, E i ≤ A :=
    (allocated_component_energy k J hs.le (by norm_num) U hsum).trans
      (mul_le_mul_of_nonneg_left hSob (sq_nonneg _))
  have hr' : ‖∑ i, r i‖ ^ 2 ≤ (d : ℝ) * (C * ∑ i, E i) := by
    apply (sum_norm_square r).trans
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ hr i
  have hw' : a ^ 2 * ‖∑ i, r i‖ ^ 2 ≤ (d : ℝ) * C * A := by
    calc
      _ ≤ a ^ 2 * ((d : ℝ) * (C * ∑ i, E i)) := mul_le_mul_of_nonneg_left hr' (sq_nonneg _)
      _ = (d : ℝ) * C * (a ^ 2 * ∑ i, E i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (mul_nonneg hd.le hC.le)
  have hV : a * ‖V + ∑ i, r i‖ ≤ D := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a * ‖V‖ - a * ‖∑ i, r i‖)]
  rw [bestError_eq_iInf]
  apply (iInf_le _ net).trans
  apply ENNReal.ofReal_le_ofReal
  rw [hres]
  change ‖L _‖ ≤ (‖L‖ + 1) * D / a
  rw [le_div_iff₀ ha]
  calc
    _ ≤ (‖L‖ * ‖V + ∑ i, r i‖) * a := mul_le_mul_of_nonneg_right (L.le_opNorm _) ha.le
    _ = ‖L‖ * (a * ‖V + ∑ i, r i‖) := by ring
    _ ≤ (‖L‖ + 1) * D := mul_le_mul (by linarith) hV (by positivity) hL.le

/-- The upper half of Theorem 1 in all three smoothness regimes. -/
theorem sobolev_upper {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      worstError d k s n ≤ ENNReal.ofReal (C * rate d k s n) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact upper_of_bandApproximation hd hs (sobolev_bandApproximation h k hk hs)

end ShallowSobolev
