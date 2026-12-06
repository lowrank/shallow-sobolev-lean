module

public import ShallowSobolev.SlopeExpansion

/-! # Knot allocation for one multivariate band

The grid uses a product weight. Its inverse square has lattice sum of order
`R ^ h` in `h` transverse dimensions, as follows by telescoping in each coordinate.
-/

@[expose] public noncomputable section

open Finset

namespace ShallowSobolev

theorem slopeWeight_one_le {h : ℕ} {R : ℝ} (hR : 0 < R) (l : Fin h → ℤ) :
    1 ≤ slopeWeight R l := one_le_prod₀ fun i _ ↦ by
      change 1 ≤ 1 + |(l i : ℝ)| / R
      exact le_add_of_nonneg_right (by positivity)

theorem slopeWeight_coordinate {h : ℕ} {R : ℝ} (hR : 0 < R) (l : Fin h → ℤ) (i : Fin h) :
    1 + |(l i : ℝ)| / R ≤ slopeWeight R l := by
  classical
  rw [slopeWeight, ← mul_prod_erase _ _ (mem_univ i)]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod₀
  intro j _
  exact le_add_of_nonneg_right (by positivity)

private def tail1 (R : ℝ) (z : ℤ) : ℝ := ((1 + |(z : ℝ)| / R) ^ 2)⁻¹

private theorem tail1_bound {R : ℝ} (hR : 1 ≤ R) (T : Finset ℤ) :
    ∑ z ∈ T, tail1 R z ≤ 4 * R := by
  let a (n : ℕ) := ((1 + (n : ℝ) / R) ^ 2)⁻¹
  let p (n : ℕ) := (2 * R ^ 2) / (R + n)
  have hR₀ : 0 < R := by linarith
  have hn (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hdiff (n : ℕ) : a n ≤ p n - p (n + 1) := by
    dsimp only [a, p]
    have h₁ : 0 < R + n := by positivity
    have h₂ : 0 < R + n + 1 := by positivity
    have he : 1 + (n : ℝ) / R = (R + n) / R := by field_simp
    rw [he, div_pow, inv_div]
    push_cast
    rw [← add_assoc R]
    field_simp
    have hp := mul_nonneg (sq_nonneg R) (show 0 ≤ R + n - 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith
  have hb (N : ℕ) : ∑ n ∈ range N, a n ≤ 2 * R := calc
    _ ≤ ∑ n ∈ range N, (p n - p (n + 1)) := sum_le_sum fun n _ ↦ hdiff n
    _ = p 0 - p N := sum_range_sub' p N
    _ ≤ 2 * R := by
      have h : p 0 = 2 * R := by simp [p]; field_simp
      have : 0 ≤ p N := by dsimp [p]; positivity
      linarith
  have hs := (summable_of_sum_range_le hn hb).hasSum
  have ht := HasSum.of_nat_of_neg (f := tail1 R)
    (show HasSum (fun n : ℕ ↦ tail1 R n) (∑' n, a n) by simpa [tail1, a] using hs)
    (show HasSum (fun n : ℕ ↦ tail1 R (-n)) (∑' n, a n) by simpa [tail1, a] using hs)
  have h := ht.summable.sum_le_tsum T (fun z _ ↦ by dsimp [tail1]; positivity)
  rw [ht.tsum_eq] at h
  have h₀ : 0 ≤ tail1 R 0 := by dsimp [tail1]; positivity
  linarith [Real.tsum_le_of_sum_range_le hn hb]

theorem slopeWeight_mass {h : ℕ} {R : ℝ} (hR : 1 ≤ R) (L : Finset (Fin h → ℤ)) :
    ∑ l ∈ L, ((slopeWeight R l) ^ 2)⁻¹ ≤ (4 * R) ^ h := by
  simpa only [slopeWeight, tail1, prod_inv_distrib, prod_pow] using
    sum_product_bound L (fun _ z ↦ tail1 R z) (fun _ _ ↦ by dsimp [tail1]; positivity)
      (fun _ T ↦ tail1_bound hR T)

/-- Number of knots per period in a retained direction. -/
def gridKnots {h : ℕ} (R v : ℝ) (l : Fin h → ℤ) : ℕ :=
  ⌊R * v / slopeWeight R l ^ 3⌋₊

/-- Integer shift placing the whole ridge interval in the positive periods. -/
def gridRadius {h : ℕ} (R : ℝ) (l : Fin h → ℤ) : ℕ :=
  ⌈((h : ℝ) + 1) * slopeWeight R l⌉₊

def activeSlopes (h : ℕ) (R v : ℝ) : Finset (Fin h → ℤ) :=
  (Fintype.piFinset fun _ : Fin h ↦ Finset.Icc (-⌈R * v⌉) ⌈R * v⌉).filter
    (fun l ↦ 4 * R ≤ (gridKnots R v l : ℝ))

theorem mem_activeSlopes {h : ℕ} {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v) (l : Fin h → ℤ) :
    l ∈ activeSlopes h R v ↔ 4 * R ≤ (gridKnots R v l : ℝ) := by
  have hR₀ : 0 < R := by linarith
  have hv₀ : 0 < v := by linarith
  have hw := slopeWeight_one_le hR₀ l
  have hw₀ : 0 < slopeWeight R l := by linarith
  rw [activeSlopes, mem_filter, and_iff_right_iff_imp]
  intro hcut
  have hfloor := Nat.floor_le (show 0 ≤ R * v / slopeWeight R l ^ 3 by positivity)
  change 4 * R ≤ (⌊R * v / slopeWeight R l ^ 3⌋₊ : ℝ) at hcut
  have hW : slopeWeight R l ≤ v := by
    have hh := (le_div_iff₀ (pow_pos hw₀ 3)).mp (hcut.trans hfloor)
    have h' : slopeWeight R l ≤ slopeWeight R l ^ 3 := le_self_pow₀ hw (by decide)
    apply (le_of_mul_le_mul_left (a := R) _ hR₀)
    nlinarith [mul_le_mul_of_nonneg_left h' hR₀.le, mul_pos hR₀ (pow_pos hw₀ 3)]
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (slopeWeight_coordinate hR₀ l i).trans hW
  have hh := (div_le_iff₀ hR₀).mp (show |(l i : ℝ)| / R ≤ v by linarith)
  have hbound : |(l i : ℝ)| ≤ (⌈R * v⌉ : ℤ)  := by
    exact le_trans (by simpa [mul_comm] using hh : |(l i : ℝ)| ≤ R * v) (Int.le_ceil _)
  rw [mem_Icc]
  exact_mod_cast abs_le.mp hbound

/-- Total width, including the polynomial part of each individual spline. -/
theorem activeSlopes_width {h p : ℕ} {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v) :
    (∑ l ∈ activeSlopes h R v, ((gridKnots R v l * (2 * gridRadius R l) + p : ℕ) : ℝ)) ≤
      (2 * ((h : ℝ) + 2) + p) * 4 ^ h * R ^ (h + 1) * v := by
  have hR₀ : 0 < R := by linarith
  have hv₀ : 0 < v := by linarith
  let K : ℝ := 2 * ((h : ℝ) + 2) + p
  have hK : 0 < K := by dsimp [K]; positivity
  have hpoint (l) (hl : l ∈ activeSlopes h R v) :
      ((gridKnots R v l * (2 * gridRadius R l) + p : ℕ) : ℝ) ≤
        K * (R * v) * (slopeWeight R l ^ 2)⁻¹ := by
    let w := slopeWeight R l
    let m : ℝ := gridKnots R v l
    have hw : 1 ≤ w := slopeWeight_one_le hR₀ l
    have hw₀ : 0 < w := by linarith
    have hm : 1 ≤ m := by have := (mem_activeSlopes hR hv l).mp hl; dsimp [m]; linarith
    have hm₀ := zero_le_one.trans hm
    have hf : m ≤ R * v / w ^ 3 := Nat.floor_le (by positivity)
    have hr := Nat.ceil_lt_add_one (show 0 ≤ ((h : ℝ) + 1) * w by positivity)
    have hrad : (gridRadius R l : ℝ) ≤ ((h : ℝ) + 2) * w := by
      change (⌈((h : ℝ) + 1) * w⌉₊ : ℝ) ≤ _
      linarith
    have hcost : (p : ℝ) ≤ p * (m * w) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hm hw)
    push_cast
    change m * (2 * (gridRadius R l : ℝ)) + p ≤ _
    calc
      _ ≤ K * (m * w) := by dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left hrad hm₀]
      _ ≤ K * ((R * v / w ^ 3) * w) := by gcongr
      _ = _ := by change _ = K * (R * v) * (w ^ 2)⁻¹; field_simp
  calc
    _ ≤ ∑ l ∈ activeSlopes h R v, K * (R * v) * (slopeWeight R l ^ 2)⁻¹ :=
      sum_le_sum hpoint
    _ ≤ K * (R * v) * (4 * R) ^ h := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (slopeWeight_mass hR _) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; dsimp [K]; ring

end ShallowSobolev
