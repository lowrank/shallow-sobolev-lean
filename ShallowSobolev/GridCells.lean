module

public import ShallowSobolev.GridWindow
public import ShallowSobolev.CellCounts
import Mathlib.Data.Fintype.Pi

/-! # Counting nodes on a common tilted grid

A node belongs to at most two cells per coordinate. Repetitions count with
multiplicity. The local offset representative and all interpolation constraints
use the same periodic grid as the partition of unity.
-/

@[expose] public noncomputable section

open Finset Set MeasureTheory
open scoped ContDiff

namespace ShallowSobolev

def gridNeighbours (K : ℕ) (x : ℝ) : Finset (ZMod K) :=
  {(⌊(K:ℝ)*x⌋ : ZMod K),((⌊(K:ℝ)*x⌋+1:ℤ):ZMod K)}

theorem gridNeighbours_card (K : ℕ) (x : ℝ) : (gridNeighbours K x).card≤2 :=
  Finset.card_insert_le .. |>.trans (by simp)

theorem gridPartition_zero {K : ℕ} {v : ZMod K} {x : ℝ} (hv : v∉gridNeighbours K x) :
    gridPartition K v x=0 := by
  simp only [gridNeighbours,Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  simp only [gridPartition_local,ite_eq_right (Ne.symm hv.1),ite_eq_right (Ne.symm hv.2),add_zero]

abbrev GridCell (h K V : ℕ) := (Fin h → ZMod K) × ZMod V

def adjacentCells {h : ℕ} (K V : ℕ) (θ : Fin h → ℝ) (y : ℝ) : Finset (GridCell h K V) :=
  (Fintype.piFinset (fun i ↦ gridNeighbours K (θ i))) ×ˢ gridNeighbours V y

def cellNodes {h K V N : ℕ} (θ : Fin N → Fin h → ℝ) (y : Fin N → ℝ) (C : GridCell h K V) :
    Finset (Fin N) := univ.filter (fun j ↦ C∈adjacentCells K V (θ j) (y j))

theorem adjacentCells_card {h : ℕ} (K V : ℕ) (θ : Fin h → ℝ) (y : ℝ) :
    (adjacentCells K V θ y).card ≤ 2^(h+1) := by
  classical
  rw [adjacentCells,Finset.card_product,Fintype.card_piFinset,pow_succ]
  apply Nat.mul_le_mul _ (gridNeighbours_card V y)
  calc
    _ ≤ ∏ _ : Fin h, 2 := Finset.prod_le_prod fun i _ ↦ gridNeighbours_card K (θ i)
    _ = _ := by simp

/-- The total occupancy is uniform over every choice of slope or lift. -/
theorem common_grid_count {h K V N : ℕ} [NeZero K] [NeZero V]
    (θ : Fin N → Fin h → ℝ) (y : Fin N → ℝ) :
    ∑ C : GridCell h K V, (cellNodes θ y C).card ≤ 2^(h+1)*N := by
  classical
  simp only [cellNodes,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ j : Fin N, (adjacentCells K V (θ j) (y j)).card := by
      apply sum_congr rfl; intro j _
      simp
    _ ≤ ∑ _ : Fin N, 2^(h+1) := sum_le_sum fun _ _ ↦ adjacentCells_card ..
    _ = _ := by simp [mul_comm]

/-- Lift a periodic offset into the interval centered at a given cell. -/
def localOffset (a y : ℝ) : ℝ := y-⌊y-a+1/2⌋

theorem localOffset_centered (a y : ℝ) : |localOffset a y-a|≤1/2 := by
  rw [abs_le]; dsimp only [localOffset]
  constructor <;> linarith [Int.floor_le (y-a+1/2),Int.lt_floor_add_one (y-a+1/2)]

private theorem close_grid_index {x : ℝ} {j : ℤ} (hx : |x-j|<1) : j=⌊x⌋ ∨ j=⌊x⌋+1 := by
  by_contra! hh
  by_cases h : j≤⌊x⌋
  · have hj : (j:ℝ)+1≤(⌊x⌋:ℝ) := by exact_mod_cast (show j+1≤⌊x⌋ by omega)
    linarith [Int.floor_le x,(abs_lt.mp hx).2]
  · have hj : (⌊x⌋:ℝ)+2≤(j:ℝ) := by exact_mod_cast (show ⌊x⌋+2≤j by omega)
    linarith [Int.lt_floor_add_one x,(abs_lt.mp hx).1]

theorem localOffset_neighbour {V : ℕ} [NeZero V] (v : ZMod V) (y : ℝ)
    (h : |(V:ℝ)*(localOffset ((v.val:ℝ)/V) y-(v.val:ℝ)/V)|<1) : v∈gridNeighbours V y := by
  let a := (v.val:ℝ)/V
  let j : ℤ := v.val+(V:ℤ)*⌊y-a+1/2⌋
  have hv : (V:ℝ)≠0 := by exact_mod_cast NeZero.ne V
  have he : (V:ℝ)*y-(j:ℝ) = (V:ℝ)*(localOffset a y-a) := by
    dsimp only [localOffset,j,a]; push_cast; field_simp; ring
  have hc : (j:ZMod V)=v := by simp [j]
  rcases close_grid_index (he.symm ▸ h) with hj|hj
  · simp only [gridNeighbours,Finset.mem_insert,hj,Finset.mem_singleton] at *; tauto
  · simp only [gridNeighbours,Finset.mem_insert,hj,Finset.mem_singleton] at *; tauto

/-- Cancellation of all other periodic copies for a mesh of size at least
three. The rescaled reference window at the local representative is exactly
the corresponding member of the periodic partition. -/
theorem gridPartition_lift {V : ℕ} [NeZero V] (hV : 3≤V) (v : ZMod V) (y : ℝ) :
    let a := (v.val:ℝ)/V
    gridPartition V v y=gridWindow ((V:ℝ)*(localOffset a y-a)) := by
  classical
  let a := (v.val:ℝ)/V
  let j : ℤ := v.val+(V:ℤ)*⌊y-a+1/2⌋
  have hv : (V:ℝ)≠0 := by exact_mod_cast NeZero.ne V
  have he : (V:ℝ)*y-(j:ℝ) = (V:ℝ)*(localOffset a y-a) := by
    dsimp only [localOffset,j,a]; push_cast; field_simp; ring
  have hdist : |(V:ℝ)*y-(j:ℝ)|≤(V:ℝ)/2 := by
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (localOffset_centered a y) (Nat.cast_nonneg V)
  have hj : (j:ZMod V)=v := by simp [j]
  dsimp only
  rw [gridPartition,tsum_eq_single j,ite_eq_left hj,he]
  intro i hij
  by_cases hi : (i:ZMod V)=v
  · rw [ite_eq_left hi]; by_contra hne
    have hb := gridWindow_interior (subset_tsupport _ hne)
    obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub j i V).mp (hj.trans hi.symm)
    have hm' : m≠0 := by rintro rfl; simp at hm; omega
    have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| from (Int.add_one_le_iff.mpr (abs_pos.mpr hm')))
    have hx : |(i:ℝ)-(j:ℝ)|=(V:ℝ)*|(m:ℝ)| := by
      have hx : (i:ℝ)-(j:ℝ)=(V:ℝ)*(m:ℝ) := by exact_mod_cast hm
      rw [hx,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hl : (V:ℝ) ≤ |(i:ℝ)-(j:ℝ)| := hx ▸ by simpa using mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg V)
    have ht := abs_sub_le (i:ℝ) ((V:ℝ)*y) (j:ℝ)
    rw [abs_sub_comm (i:ℝ) ((V:ℝ)*y)] at ht
    have hnear : |(V:ℝ)*y-(i:ℝ)|<1 := abs_lt.mpr hb
    have hV' : (3:ℝ)≤V := by exact_mod_cast hV
    linarith
  · rw [ite_eq_right hi]

end ShallowSobolev
