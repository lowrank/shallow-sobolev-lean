module

public import ShallowSobolev.Saturation
public import ShallowSobolev.Splines

/-! # The two-sided error for a fixed monomial

Subtracting a rescaled periodic Bernoulli function from the monomial gives a spline
of degree k with uniform error bounded by a constant times the mesh size to power k+1.
-/

@[expose] public noncomputable section

open Finset Polynomial MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ShallowSobolev

private theorem monomial_grid {d : ℕ} (k : ℕ) (hk : 1 ≤ k) (v : Space d)
    (m : ℕ) (hm : 0 < m) :
    ∃ G : Network d ((k + 1) + m), ∀ x : Space d, |⟪v, x⟫_ℝ| ≤ 1 →
      ⟪v, x⟫_ℝ ^ (k + 1) - G.eval k x =
        (2 / (m : ℝ)) ^ (k + 1) *
          periodizedBernoulli (k + 1) (((m : ℝ) / 2 * (⟪v, x⟫_ℝ + 1) : ℝ) : UnitAddCircle) := by
  let p := k + 1
  let B := (Polynomial.bernoulli p).map (algebraMap ℚ ℝ)
  let P : ℝ[X] := (X + C (-(m : ℝ) / 2)) ^ p - B
  have hP : P.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [show P = _ - B from rfl, coeff_sub]
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
    · subst j
      simp [B, p, coeff_X_add_C_pow, coeff_bernoulli]
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_pow_X_add_C] using h),
        coeff_eq_zero_of_natDegree_lt (by simpa only [B, bernoulli_real_natDegree] using h),
        sub_zero]
  obtain ⟨a, ha⟩ := polynomial_shifted_powers k P hP
  let F : Network d p := fun j ↦
    ⟨a j, ((m : ℝ) / 2) • v, (m : ℝ) / 2 + ((j : ℕ) + 1 : ℝ)⟩
  let H : Network d m := fun i ↦
    ⟨p, ((m : ℝ) / 2) • v, (m : ℝ) / 2 - ((i : ℕ) + 1 : ℝ)⟩
  let G : Network d (p + m) := Fin.addCases F H
  let r := (2 / (m : ℝ)) ^ p
  refine ⟨G.scale r, fun x hx ↦ ?_⟩
  let u := ⟪v, x⟫_ℝ
  let y := (m : ℝ) / 2 * (u + 1)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hy : 0 ≤ y := mul_nonneg (by positivity) (by dsimp [u]; linarith)
  have hym : y ≤ m := by
    dsimp [y, u]
    nlinarith [mul_le_mul_of_nonneg_left hu hm'.le]
  have hF (j : Fin p) : (F j).eval k x = a j * (y + ((j : ℕ) + 1 : ℝ)) ^ k := by
    simp only [F, Neuron.eval, real_inner_smul_left]
    rw [show (m : ℝ) / 2 * ⟪v, x⟫_ℝ + (m / 2 + ((j : ℕ) + 1 : ℝ)) =
      y + ((j : ℕ) + 1 : ℝ) by dsimp [y, u]; ring, max_eq_left (by positivity)]
  have hH (i : Fin m) : (H i).eval k x = p * max (y - ((i : ℕ) + 1 : ℝ)) 0 ^ k := by
    simp only [H, Neuron.eval, real_inner_smul_left]
    rw [show (m : ℝ) / 2 * ⟪v, x⟫_ℝ + (m / 2 - ((i : ℕ) + 1 : ℝ)) =
      y - ((i : ℕ) + 1 : ℝ) by dsimp [y, u]; ring]
  have hnet : G.eval k x = P.eval y +
      p * ∑ i ∈ range m, max (y - (i + 1 : ℝ)) 0 ^ k := by
    dsimp only [G, Network.eval]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, hF, hH, ha y, ← mul_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ max (y - (i + 1 : ℝ)) 0 ^ k) m]
  have hpoly : P.eval y = (y - m / 2) ^ p - bernoulliFun p y := by
    simp [P, B, bernoulliFun, neg_div, sub_eq_add_neg]
  have he : u ^ p = r * (y - m / 2) ^ p := by
    rw [show r = (2 / (m : ℝ)) ^ p from rfl, ← mul_pow]
    congr 1
    dsimp [y]
    field_simp
    ring
  change u ^ p - (G.scale r).eval k x = r * periodizedBernoulli p (y : UnitAddCircle)
  rw [he, Network.eval_scale, hnet, hpoly]
  have hg := bernoulli_grid k hk m y hy hym
  change bernoulliFun p y = periodizedBernoulli p (y : UnitAddCircle) + _ at hg
  rw [hg]
  dsimp only [p]
  push_cast
  ring

/-- A matching uniform upper bound for the monomial on every unit ball. -/
theorem monomial_uniform_upper {d : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d) (n : ℕ), 1 ≤ n → ∃ G : Network d n,
      ∀ x : Space d, |⟪v, x⟫_ℝ| ≤ 1 →
        |⟪v, x⟫_ℝ ^ (k + 1) - G.eval k x| ≤ C / (n : ℝ) ^ (k + 1) := by
  let p := k + 1
  obtain ⟨D, hD⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).exists_bound_of_continuousOn
      (periodizedBernoulli.continuous (by dsimp [p]; omega : p ≠ 1)).continuousOn
  let C := max ((2 * (p : ℝ)) ^ p) (4 ^ p * (|D| + 1))
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have hC : 0 < C := (pow_pos (by positivity : 0 < 2 * (p : ℝ)) _).trans_le (le_max_left ..)
  refine ⟨C, hC, fun v n hn ↦ ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hn₂ : 2 * p ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ n by omega)
    have hm : 0 < m := by dsimp [p] at *; omega
    obtain ⟨G, herr⟩ := monomial_grid k hk v m hm
    refine ⟨G, fun x hx ↦ ?_⟩
    rw [herr x hx, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 / (m : ℝ)) ^ p)]
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hratio : 2 / (m : ℝ) ≤ 4 / ((p + m : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hm' hn']
      have hpn : p ≤ m := by omega
      push_cast
      linarith [show (p : ℝ) ≤ m by exact_mod_cast hpn]
    have hval (t : UnitAddCircle) : |periodizedBernoulli p t| ≤ |D| + 1 := by
      have h : ‖periodizedBernoulli p t‖ ≤ D := hD t (Set.mem_univ _)
      rw [Real.norm_eq_abs] at h
      linarith [le_abs_self D]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hratio p) (hval _) (abs_nonneg _)
      (by positivity)).trans
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_max_right ..) (pow_nonneg hn'.le _)
  · let Z : Network d n := fun _ ↦ ⟨0, 0, 0⟩
    refine ⟨Z, fun x hx ↦ ?_⟩
    simp only [Z, Network.eval, Neuron.eval, zero_mul, sum_const_zero, sub_zero, abs_pow]
    apply (pow_le_one₀ (abs_nonneg _) hx).trans
    apply (one_le_div (pow_pos hn' p)).mpr
    apply le_trans _ (le_max_left ..)
    apply pow_le_pow_left₀ hn'.le
    exact_mod_cast Nat.le_of_not_ge hn₂

/-- For each smoothness one normalized coordinate monomial has exactly the two-sided
order n^(-(k+1)) in the network class of the note, simultaneously at every width. -/
theorem monomial_sharp {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
    ∃ (f : Target d) (r c C : ℝ), 0 < r ∧ 0 < c ∧ 0 < C ∧
      (f =ᵐ[ballVolume d] fun x ↦ r * x ⟨0, hd⟩ ^ (k + 1)) ∧ restrictionNorm s f ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (c / (n : ℝ) ^ (k + 1)) ≤ bestError k n f ∧
        bestError k n f ≤ ENNReal.ofReal (C / (n : ℝ) ^ (k + 1)) := by
  obtain ⟨f, r, c, hr, hc, hrep, hunit, hlow⟩ := saturation_witness hd k s
  obtain ⟨D, hD, H⟩ := monomial_uniform_upper (d := d) k hk
  let V := (ballVolume d) Set.univ ^ (2 : ℝ)⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
    simp only [ballVolume, Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne)
  let C := (V.toReal + 1) * (r * D)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨f, r, c, C, hr, hc, hC, hrep, hunit, fun n hn ↦ ⟨hlow n hn, ?_⟩⟩
  let i : Fin d := ⟨0, hd⟩
  let v : Space d := EuclideanSpace.single i 1
  have hv₁ : ‖v‖ = 1 := by simp [v]
  have hv (x : Space d) : ⟪v, x⟫_ℝ = x i := by simp [v, EuclideanSpace.inner_single_left]
  obtain ⟨G, hG⟩ := H v n hn
  let p := k + 1
  have hmeas := (Lp.aestronglyMeasurable f).sub ((G.scale r).continuous_eval k).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂ballVolume d, ‖f x - (G.scale r).eval k x‖ ≤ r * D / (n : ℝ) ^ p := by
    filter_upwards [hrep, ae_restrict_mem (μ := (volume : Measure (Space d))) measurableSet_ball]
      with x hx hxB
    have hvx : |⟪v, x⟫_ℝ| ≤ 1 := by
      have h := abs_real_inner_le_norm v x
      rw [hv₁, one_mul] at h
      have hin : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hxB
      exact h.trans hin.le
    have h := mul_le_mul_of_nonneg_left (hG x hvx) hr.le
    rw [hx, Network.eval_scale, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hr]
    simpa only [hv, p, i, mul_div_assoc] using h
  apply (iInf_le _ (G.scale r)).trans
  apply (eLpNorm_le_of_ae_bound (p := 2) hmeas hbound).trans
  change V * ENNReal.ofReal (r * D / (n : ℝ) ^ p) ≤ _
  rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : V.toReal ≤ V.toReal + 1) (mul_pos hr hD).le)
    (by positivity)

end ShallowSobolev
