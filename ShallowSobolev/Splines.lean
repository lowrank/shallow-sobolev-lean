module

public import ShallowSobolev.Problem
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.Polynomial.Taylor

/-! # Realizing periodic splines by shallow networks

On one period a translate of the Bernoulli kernel is a polynomial plus one truncated
power. For a sum of translates whose coefficients add to zero, the leading polynomial
terms cancel. Lagrange interpolation realizes the remaining polynomial with k+1 neurons.
-/

@[expose] public noncomputable section

open Finset Polynomial
open scoped InnerProductSpace

namespace ShallowSobolev

/-- Every polynomial of degree at most k is a linear combination of k+1 powers
with the same fixed shifts. On the positive half-line these are ReLU powers. -/
theorem polynomial_shifted_powers (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) :
    ∃ a : Fin (k + 1) → ℝ, ∀ x : ℝ,
      P.eval x = ∑ j, a j * (x + ((j : ℕ) + 1 : ℝ)) ^ k := by
  let v (j : Fin (k + 1)) : ℝ := (j : ℕ) + 1
  have hv : Function.Injective v := by
    intro i j h
    apply Fin.ext
    have he : (i : ℝ) = (j : ℝ) := add_right_cancel h
    exact_mod_cast he
  let L (j : Fin (k + 1)) := Lagrange.basis univ v j
  let b (i : ℕ) (j : Fin (k + 1)) := (L j).coeff (k - i) / (k.choose (k - i) : ℝ)
  have hmono (x : ℝ) (i : ℕ) (hi : i ≤ k) :
      x ^ i = ∑ j, b i j * (x + v j) ^ k := by
    let Q : ℝ[X] := (X + C x) ^ k
    have hdeg : Q.degree < (univ : Finset (Fin (k + 1))).card := by
      rw [← natDegree_lt_iff_degree_lt ((monic_X_add_C x).pow k).ne_zero]
      simp
    have he := congrArg (fun T : ℝ[X] ↦ T.coeff (k - i)) (Lagrange.eq_interpolate hv.injOn hdeg)
    simp only [Q, coeff_X_add_C_pow, Nat.sub_sub_self hi, Lagrange.interpolate_apply,
      finsetSum_coeff, coeff_C_mul, eval_pow, eval_add, eval_X, eval_C] at he
    have hc : (0 : ℝ) < k.choose (k - i) := by exact_mod_cast Nat.choose_pos (Nat.sub_le ..)
    apply (mul_left_inj' hc.ne').mp
    rw [sum_mul]
    calc
      _ = _ := he
      _ = _ := sum_congr rfl fun j _ ↦ by dsimp [b, L]; rw [add_comm x]; field_simp
  refine ⟨fun j ↦ ∑ i ∈ range (k + 1), P.coeff i * b i j, fun x ↦ ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [hmono x i (mem_range_succ_iff.mp hi), mul_sum]
  exact sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm

theorem bernoulli_step (k : ℕ) (x : ℝ) :
    bernoulliFun (k + 1) (1 + x) = bernoulliFun (k + 1) x + (k + 1) * x ^ k := by
  simpa [bernoulliFun, Polynomial.aeval_comp, nsmul_eq_mul] using
    congr($(Polynomial.bernoulli_comp_one_add_X (k + 1)).aeval x)

theorem bernoulli_on_period (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    periodizedBernoulli (k + 1) x = bernoulliFun (k + 1) x := by
  rcases hx.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, h⟩
  · rw [bernoulliFun_endpoints_eq_of_ne_one (by omega : k + 1 ≠ 1)]
    rw [AddCircle.coe_period]
    exact AddCircle.liftIco_zero_coe_apply (Set.left_mem_Ico.mpr zero_lt_one)

theorem bernoulli_kernel_on_interval (k : ℕ) (hk : 1 ≤ k) {x a : ℝ}
    (hx : x ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1) :
    periodizedBernoulli (k + 1) ((x - a : ℝ) : UnitAddCircle) =
      bernoulliFun (k + 1) (1 + (x - a)) - (k + 1) * max (x - a) 0 ^ k := by
  rcases le_total a x with h | h
  · rw [bernoulli_on_period k hk ⟨sub_nonneg.mpr h, by linarith [hx.2, ha.1]⟩,
      max_eq_left (sub_nonneg.mpr h), bernoulli_step]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by omega : k ≠ 0), mul_zero, sub_zero]
    rw [← AddCircle.coe_add_period 1 (x - a), bernoulli_on_period k hk
      ⟨by linarith [hx.1, ha.2], by linarith⟩, add_comm (x - a)]

theorem bernoulli_grid (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (y : ℝ)
    (hy : 0 ≤ y) (hm : y ≤ m) :
    bernoulliFun (k + 1) y = periodizedBernoulli (k + 1) y +
      (k + 1) * ∑ i ∈ range m, max (y - (i + 1 : ℝ)) 0 ^ k := by
  induction m generalizing y with
  | zero =>
    norm_num at hm
    have he : y = 0 := le_antisymm hm hy
    subst y
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    exact (bernoulli_on_period k hk (x := 0) (by constructor <;> norm_num)).symm
  | succ m ih =>
    by_cases h : y ≤ 1
    · have hzero (i : ℕ) : max (y - (i + 1 : ℝ)) 0 = 0 := by
        rw [max_eq_right]; linarith [show (0 : ℝ) ≤ i by positivity]
      simp only [bernoulli_on_period k hk ⟨hy, h⟩, hzero, zero_pow (by omega : k ≠ 0),
        sum_const_zero, mul_zero, add_zero]
    · have h' : 0 ≤ y - 1 := by linarith
      have hy' : y - 1 ≤ m := by push_cast at hm; linarith
      have he := bernoulli_step k (y - 1)
      rw [show 1 + (y - 1) = y by ring, ih (y - 1) h' hy'] at he
      have hc : ((y - 1 : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
        simp
      rw [hc] at he
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_add, max_eq_left h', Nat.cast_succ]
      simp_rw [show ∀ i : ℕ, y - (i + 1 + 1 : ℝ) = y - 1 - (i + 1 : ℝ) by intro i; ring]
      linarith

theorem bernoulli_real_natDegree (p : ℕ) :
    ((Polynomial.bernoulli p).map (algebraMap ℚ ℝ)).natDegree = p := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [coeff_bernoulli, not_le.mpr hn]
  · simp [coeff_bernoulli]

/-- On L periods each Bernoulli translate needs exactly L possible knots. -/
theorem bernoulli_kernel_on_periods (k : ℕ) (hk : 1 ≤ k) (L : ℕ) {x a : ℝ}
    (hx : x ∈ Set.Icc 0 (L : ℝ)) (ha : a ∈ Set.Icc 0 1) :
    periodizedBernoulli (k + 1) ((x - a : ℝ) : UnitAddCircle) =
      bernoulliFun (k + 1) (1 + (x - a)) -
        (k + 1) * ∑ j : Fin L, max (x - (a + (j : ℕ))) 0 ^ k := by
  let y := 1 + (x - a)
  have hy : 0 ≤ y := by dsimp [y]; linarith [hx.1, ha.2]
  have hz : y ≤ (L + 1 : ℕ) := by dsimp [y]; push_cast; linarith [hx.2, ha.1]
  have h := bernoulli_grid k hk (L + 1) y hy hz
  have he : (y : UnitAddCircle) = ((x - a : ℝ) : UnitAddCircle) := by
    exact (congrArg (fun t : ℝ ↦ (t : UnitAddCircle)) (add_comm 1 (x - a))).trans
      (AddCircle.coe_add_period 1 (x - a))
  have hs (j : ℕ) : y - (j + 1 : ℝ) = x - (a + j) := by dsimp [y]; ring
  rw [he, sum_range_succ] at h
  simp only [hs, max_eq_right (show x - (a + L) ≤ 0 by linarith [hx.2, ha.1]),
    zero_pow (by omega : k ≠ 0), add_zero] at h
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ max (x - (a + j)) 0 ^ k) L] at h
  linarith

/-- A zero-sum combination of M translated periodic Bernoulli kernels, pulled back to
L periods of any affine ridge, is exactly a real network of width ML+k+1. -/
theorem bernoulli_ridge_network {d M : ℕ} (k : ℕ) (hk : 1 ≤ k) (L : ℕ)
    (w : Space d) (b : ℝ) (a c : Fin M → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hc : ∑ i, c i = 0) :
    ∃ G : Network d ((k + 1) + M * L), ∀ x : Space d, ⟪w, x⟫_ℝ + b ∈ Set.Icc 0 (L : ℝ) →
      G.eval k x = ∑ i, c i * periodizedBernoulli (k + 1)
        ((⟪w, x⟫_ℝ + b - a i : ℝ) : UnitAddCircle) := by
  let B := (Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ)
  let P := ∑ i, C (c i) * taylor (1 - a i) B
  have hd : B.natDegree = k + 1 := bernoulli_real_natDegree _
  have hP : P.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [P, finsetSum_coeff, coeff_C_mul]
    rcases (Nat.succ_le_of_lt hn).eq_or_lt with he | h
    · subst n
      have hl (i) : (taylor (1 - a i) B).coeff (k + 1) = B.leadingCoeff := by
        simpa only [hd] using (coeff_taylor_natDegree (r := 1 - a i) (f := B))
      simp only [hl, ← sum_mul, hc, zero_mul]
    · exact sum_eq_zero fun i _ ↦ by
        rw [coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor, hd] using h), mul_zero]
  obtain ⟨u, hu⟩ := polynomial_shifted_powers k P hP
  let G₁ : Network d (k + 1) := fun j ↦ ⟨u j, w, b + ((j : ℕ) + 1 : ℝ)⟩
  let H (ij : Fin M × Fin L) : Neuron d :=
    ⟨-(c ij.1 * (k + 1)), w, b - (a ij.1 + (ij.2 : ℕ))⟩
  let G₂ : Network d (M * L) := H ∘ finProdFinEquiv.symm
  refine ⟨Fin.addCases G₁ G₂, fun x hx ↦ ?_⟩
  let t := ⟪w, x⟫_ℝ + b
  have hcalc : (∑ i, c i * bernoulliFun (k + 1) (1 + (t - a i))) = P.eval t := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, taylor_apply, eval_comp, eval_add, eval_X]
    apply sum_congr rfl
    intro i _
    rw [show 1 + (t - a i) = t + (1 - a i) by ring]
    rfl
  dsimp only [Network.eval]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hsum : (∑ i : Fin (M * L), (G₂ i).eval k x) =
      ∑ i : Fin M, ∑ j : Fin L, (H (i, j)).eval k x := by
    exact (finProdFinEquiv.symm.sum_comp (fun ij ↦ (H ij).eval k x)).trans
      (Fintype.sum_prod_type (fun ij ↦ (H ij).eval k x))
  rw [hsum]
  simp only [G₁, H, Neuron.eval]
  change _ = ∑ i, c i * periodizedBernoulli (k + 1) ((t - a i : ℝ) : UnitAddCircle)
  have hkernel (i) :=
    bernoulli_kernel_on_periods k hk L (show t ∈ Set.Icc 0 (L : ℝ) from hx) (ha i)
  simp only [hkernel, mul_sub, sum_sub_distrib, hcalc, hu t]
  have h₁ (j : Fin (k + 1)) :
      max (⟪w, x⟫_ℝ + (b + ((j : ℕ) + 1 : ℝ))) 0 = t + ((j : ℕ) + 1 : ℝ) := by
    rw [← add_assoc, max_eq_left]
    exact add_nonneg hx.1 (by positivity)
  simp only [h₁, ← add_sub_assoc, ← mul_assoc, neg_mul, sum_neg_distrib, mul_sum, t]
  ring

end ShallowSobolev
