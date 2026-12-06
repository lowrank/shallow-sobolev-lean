module

public import ShallowSobolev.Problem
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Floor.Ring

/-! # A polynomial obstruction on parallel line segments

On a grid of `2 * n` blocks at most `n` blocks contain a knot in their interior.
On each remaining block the forward difference of order `k + 1` annihilates the
network. For the target monomial it is a nonzero constant. This proof also handles
coincident knots, neurons constant along the line, and knots at grid endpoints.
-/

@[expose] public noncomputable section

open Finset Polynomial
open scoped fwdDiff InnerProductSpace

namespace ShallowSobolev

def stencilCoeff (p l : ℕ) : ℝ := ((-1 : ℤ) ^ (p - l) * (p.choose l : ℤ) : ℤ)

private theorem difference_eq (p : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    Δ_[1]^[p] f z = ∑ l ∈ range (p + 1), stencilCoeff p l * f (z + l) := by
  simp [fwdDiff_iter_eq_sum_shift, stencilCoeff, zsmul_eq_mul, nsmul_eq_mul]

private theorem difference_congr {p : ℕ} {z : ℝ} {f g : ℝ → ℝ}
    (h : ∀ l : ℕ, l ≤ p → f (z + l) = g (z + l)) : Δ_[1]^[p] f z = Δ_[1]^[p] g z := by
  rw [difference_eq, difference_eq]
  exact sum_congr rfl fun l hl ↦ by rw [h l (mem_range_succ_iff.mp hl)]

private theorem affine_sign {a b L U : ℝ} (h : ¬ (L < -b / a ∧ -b / a < U)) :
    (∀ t ∈ Set.Icc L U, 0 ≤ a * t + b) ∨ (∀ t ∈ Set.Icc L U, a * t + b ≤ 0) := by
  by_cases ha : a = 0
  · subst a
    rcases le_total 0 b with hb | hb <;> simp [hb]
  have eqn (t : ℝ) : a * t + b = a * (t - -b / a) := by field_simp; ring
  rcases le_or_gt (-b / a) L with hL | hL
  · rcases le_total 0 a with hpos | hneg
    · exact Or.inl fun t ht ↦ eqn t ▸ mul_nonneg hpos (sub_nonneg.mpr (hL.trans ht.1))
    · exact Or.inr fun t ht ↦ eqn t ▸ mul_nonpos_of_nonpos_of_nonneg hneg
        (sub_nonneg.mpr (hL.trans ht.1))
  · have hU : U ≤ -b / a := le_of_not_gt (fun hU ↦ h ⟨hL, hU⟩)
    rcases le_total 0 a with hpos | hneg
    · exact Or.inr fun t ht ↦ eqn t ▸ mul_nonpos_of_nonneg_of_nonpos hpos
        (sub_nonpos.mpr (ht.2.trans hU))
    · exact Or.inl fun t ht ↦ eqn t ▸ mul_nonneg_of_nonpos_of_nonpos hneg
        (sub_nonpos.mpr (ht.2.trans hU))

private theorem neuron_difference {j k : ℕ} (a b c : ℝ)
    (hj : ⌊(-b / a) / (k + 1 : ℕ)⌋₊ ≠ j) :
    Δ_[1]^[k + 1] (fun t : ℝ ↦ c * max (a * t + b) 0 ^ k) (j * (k + 1 : ℕ)) = 0 := by
  let z : ℝ := j * (k + 1 : ℕ)
  have hp : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have noKnot : ¬ (z < -b / a ∧ -b / a < z + (k + 1 : ℕ)) := by
    rintro ⟨hl, hr⟩
    have h₁ : (j : ℝ) < (-b / a) / (k + 1 : ℕ) := (lt_div_iff₀ hp).mpr hl
    apply hj
    apply (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁.le)).mpr
    exact ⟨h₁.le, (div_lt_iff₀ hp).mpr (by dsimp [z] at hr; linarith [hr])⟩
  have inBlock (l : ℕ) (hl : l ≤ k + 1) : z + l ∈ Set.Icc z (z + (k + 1 : ℕ)) :=
    ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), add_le_add_right (by exact_mod_cast hl) _⟩
  rcases affine_sign noKnot with hpos | hneg
  · let P : ℝ[X] := C c * (C a * X + C b) ^ k
    have hd : P.natDegree ≤ k := by
      have hd₁ : (C a * X + C b).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le a X).trans_eq natDegree_X)
          (by simp))
      exact (natDegree_C_mul_le c _).trans (by simpa using natDegree_pow_le_of_le k hd₁)
    calc
      _ = Δ_[1]^[k + 1] P.eval z := difference_congr fun l hl ↦ by
        simp [P, max_eq_left (hpos _ (inBlock l hl))]
      _ = 0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hd)) z
  · calc
      _ = Δ_[1]^[k + 1] (fun _ : ℝ ↦ c * (0 : ℝ) ^ k) z :=
        difference_congr fun l hl ↦ by rw [max_eq_right (hneg _ (inBlock l hl))]
      _ = 0 := by
        rw [Function.iterate_succ_apply, fwdDiff_const]
        simp [fwdDiff_iter_eq_sum_shift]

private theorem monomial_difference (p : ℕ) (u h z : ℝ) (hh : 0 < h) :
    Δ_[1]^[p] (fun t : ℝ ↦ (u + h * t) ^ p) z = h ^ p * (p.factorial : ℝ) := by
  have hf : Δ_[1]^[p] (fun r : ℝ ↦ r ^ p) (u / h + z) = (p.factorial : ℝ) :=
    congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := p)) _
  rw [difference_eq, ← hf]
  rw [difference_eq, Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  have e : u + h * (z + l) = h * (u / h + z + l) := by field_simp; ring
  rw [e, mul_pow]
  ring

/-- The sum of the absolute stencil coefficients. -/
def stencilMass (p : ℕ) : ℝ := ∑ l ∈ range (p + 1), |stencilCoeff p l|

theorem stencilMass_pos (p : ℕ) : 0 < stencilMass p := by
  apply sum_pos' (fun _ _ ↦ abs_nonneg _)
  exact ⟨p, by simp, by simp [stencilCoeff]⟩

/-- A discrete lower bound along every line, before integrating over the base point. -/
theorem slice_stencil_bound {d n : ℕ} (N : Network d n) (k : ℕ) (x v : Space d)
    (hv : ‖v‖ = 1) {h : ℝ} (hh : 0 < h) :
    let p := k + 1
    let residual := fun t : ℝ ↦
      ⟪v, x + (h * t) • v⟫_ℝ ^ p - N.eval k (x + (h * t) • v)
    (n : ℝ) * (h ^ p * (p.factorial : ℝ)) ≤
      ∑ j ∈ range (2 * n), ∑ l ∈ range (p + 1),
        |stencilCoeff p l| * |residual ((j : ℝ) * p + l)| := by
  classical
  let p := k + 1
  let a (i : Fin n) := h * ⟪(N i).weight, v⟫_ℝ
  let b (i : Fin n) := ⟪(N i).weight, x⟫_ℝ + (N i).bias
  let bad := univ.image (fun i : Fin n ↦ ⌊(-b i / a i) / (p : ℝ)⌋₊)
  let good := range (2 * n) \ bad
  have hbad : bad.card ≤ n := by simpa [bad] using (card_image_le
    (f := fun i : Fin n ↦ ⌊(-b i / a i) / (p : ℝ)⌋₊) (s := univ))
  have hgood : n ≤ good.card := by
    have hc := card_le_card_sdiff_add_card (s := range (2 * n)) (t := bad)
    simp only [card_range] at hc
    dsimp [good]
    omega
  let P (t : ℝ) := (⟪v, x⟫_ℝ + h * t) ^ p
  let G (t : ℝ) := N.eval k (x + (h * t) • v)
  have eqG : G = ∑ i : Fin n, fun t : ℝ ↦ (N i).coeff * max (a i * t + b i) 0 ^ k := by
    funext t
    simp only [G, Network.eval, Neuron.eval, Finset.sum_apply, inner_add_right,
      real_inner_smul_right, a, b]
    congr 1 with i
    ring_nf
  have hg (j : ℕ) (hj : j ∈ good) : Δ_[1]^[p] G (j * (p : ℝ)) = 0 := by
    rw [eqG, fwdDiff_iter_finsetSum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    exact neuron_difference (a i) (b i) (N i).coeff fun e ↦
      (mem_sdiff.mp hj).2 (mem_image.mpr ⟨i, mem_univ _, e⟩)
  let C := h ^ p * (p.factorial : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let A (j : ℕ) := ∑ l ∈ range (p + 1),
    |stencilCoeff p l| * |P ((j : ℝ) * p + l) - G ((j : ℝ) * p + l)|
  have hA (j : ℕ) : 0 ≤ A j := sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have oneBlock (j : ℕ) (hj : j ∈ good) : C ≤ A j := by
    have he := monomial_difference p ⟪v, x⟫_ℝ h (j * (p : ℝ)) hh
    change Δ_[1]^[p] P _ = C at he
    have hzero := hg j hj
    rw [difference_eq] at he hzero
    calc
      C = |∑ l ∈ range (p + 1),
          stencilCoeff p l * (P (j * (p : ℝ) + l) - G (j * (p : ℝ) + l))| := by
        simp only [mul_sub, sum_sub_distrib, he, hzero, sub_zero, abs_of_nonneg hC]
      _ ≤ A j := by
        simpa only [A, abs_mul] using Finset.abs_sum_le_sum_abs
          (fun l : ℕ ↦ stencilCoeff p l * (P (j * (p : ℝ) + l) - G (j * (p : ℝ) + l))) _
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  calc
    (n : ℝ) * C ≤ good.card * C := by gcongr
    _ = ∑ _j ∈ good, C := by simp
    _ ≤ ∑ j ∈ good, A j := sum_le_sum oneBlock
    _ ≤ ∑ j ∈ range (2 * n), A j := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun j _ _ ↦ hA j)
    _ = _ := by simp only [A, P, G, p, inner_add_right, real_inner_smul_right, hvv, mul_one]

end ShallowSobolev
