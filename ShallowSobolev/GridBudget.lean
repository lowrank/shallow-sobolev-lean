module

public import ShallowSobolev.HeavyGrid

/-! # The two frequency sums on the full node grid

The same occupancies control the sum of the heavy rank deficits and the
squared cost of the light corrections. Frequencies are summed in a cell
before its contribution is squared.
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace ShallowSobolev

theorem grid_cell_budget {h K V N : ℕ} [NeZero K] [NeZero V] (θ : Fin N → Fin h → ℝ) (y : Fin N → ℝ)
    (p : ℕ) (hp : 2≤p) (I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ j ∈ I, 0<x j)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i<j → 2*x i≤x j) {B : ℝ} (hB : 0<B) :
    let occ := fun C ↦ (cellNodes θ y C).card
    let H := fun j ↦ heavyCells occ (B/(V*x j))
    let L := fun C ↦ ∑ j ∈ I.filter (fun j ↦ (occ C:ℝ)≤B/(V*x j)), x j^((p:ℝ)-1/2)
    (∑ j ∈ I, ((H j).card:ℝ)/((V:ℝ)*x j)) ≤ 2*(2^(h+1)*N:ℕ)/B ∧
    (∑ C : GridCell h K V, (V:ℝ)^(2*p-1)*(occ C:ℝ)^(2*p)*(L C)^2) ≤ 4*B^(2*p-1)*(2^(h+1)*N:ℕ) := by
  let occ (C : GridCell h K V) := (cellNodes θ y C).card
  let H (j : ℕ) := heavyCells occ (B/(V*x j))
  let L (C : GridCell h K V) := ∑ j ∈ I.filter (fun j ↦ (occ C:ℝ)≤B/(V*x j)), x j^((p:ℝ)-1/2)
  have hv : (0:ℝ)<V := by exact_mod_cast NeZero.pos V
  have hα : 1≤(p:ℝ)-1/2 := by
    have hp' : (2:ℝ)≤p := by exact_mod_cast hp
    linarith
  have hc : (∑ C : GridCell h K V, (occ C:ℝ))≤(2^(h+1)*N:ℕ) := by exact_mod_cast common_grid_count θ y
  have hb (C : GridCell h K V) (hC : 0<occ C) :=
    two_cell_sums I x hα (by exact_mod_cast hC : 0<(occ C:ℝ)) hv hB hx hsep
  constructor
  · have he (j : ℕ) : ((H j).card:ℝ)/((V:ℝ)*x j) =
        ∑ C : GridCell h K V, if B/(V*x j)<(occ C:ℝ) then 1/((V:ℝ)*x j) else 0 := by
      rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul]; dsimp only [H,heavyCells]; ring
    change (∑ j ∈ I, ((H j).card:ℝ)/((V:ℝ)*x j))≤_
    simp_rw [he]; rw [sum_comm]
    calc
      _ ≤ ∑ C : GridCell h K V, 2*((occ C:ℝ)/B) := by
        apply sum_le_sum; intro C _
        by_cases hC : occ C=0
        · rw [hC,Nat.cast_zero,zero_div,mul_zero]
          exact (sum_eq_zero (fun j hj ↦ ite_eq_right (not_lt_of_ge (by positivity [hx j hj])))).le
        · rw [← sum_filter]; exact (hb C (Nat.pos_of_ne_zero hC)).1
      _ = 2*(∑ C : GridCell h K V, (occ C:ℝ))/B := by rw [← mul_sum,← sum_div,mul_div_assoc]
      _ ≤ _ := by gcongr
  · change (∑ C : GridCell h K V, (V:ℝ)^(2*p-1)*(occ C:ℝ)^(2*p)*(L C)^2) ≤ _
    calc
      _ ≤ ∑ C : GridCell h K V, 4*B^(2*p-1)*(occ C:ℝ) := by
        apply sum_le_sum; intro C _
        by_cases hC : occ C=0
        · simp [hC,show 2*p≠0 by omega]
        · have hL : 0≤L C := sum_nonneg (fun j hj ↦ Real.rpow_nonneg (hx j (mem_filter.mp hj).1).le _)
          have hL' := (hb C (Nat.pos_of_ne_zero hC)).2
          have he : (((2*p-1:ℕ):ℝ)/2)=(p:ℝ)-1/2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          have H := light_cell_cost (2*p-1) (N := (occ C:ℝ)) (by exact_mod_cast Nat.pos_of_ne_zero hC) hv hB hL (by simpa only [he] using hL')
          simpa only [show 2*p-1+1=2*p by omega] using H
      _ ≤ _ := by rw [← mul_sum]; gcongr

end ShallowSobolev
