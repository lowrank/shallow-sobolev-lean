module

public import ShallowSobolev.LocalFourier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! # A periodic common grid for the angular and offset coordinates

The reference window is the difference of two translates of a smooth step.
At a point only the two adjacent integer translates can be nonzero. Reducing
their indices modulo the grid size yields a periodic partition of unity.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter
open scoped Topology ContDiff

namespace ShallowSobolev

/-- The reference window for a unit mesh. Its topological support lies
strictly inside the reference interval required by offset interpolation. -/
def gridWindow (x : ℝ) : ℝ :=
  Real.smoothTransition (2*(x+1)-1/2)-Real.smoothTransition (2*x-1/2)

theorem gridWindow_smooth : ContDiff ℝ ∞ gridWindow :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem gridWindow_bounds (x : ℝ) : 0≤gridWindow x ∧ gridWindow x≤1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)),
    (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩

theorem gridWindow_support : tsupport gridWindow ⊆ Icc (-(3/4):ℝ) (3/4) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply by_contra; intro h
  have hne : gridWindow x≠0 := hx
  apply hne
  by_cases h' : x < -(3/4)
  · simp only [gridWindow,sub_self,Real.smoothTransition.zero_of_nonpos (show 2*(x+1)-1/2≤0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 2*x-1/2≤0 by linarith)]
  · have hx' : 3/4 < x := lt_of_not_ge (fun hh ↦ h ⟨le_of_not_gt h',hh⟩)
    simp only [gridWindow,sub_self,Real.smoothTransition.one_of_one_le (show 1≤2*(x+1)-1/2 by linarith),
      Real.smoothTransition.one_of_one_le (show 1≤2*x-1/2 by linarith)]

theorem gridWindow_interior : tsupport gridWindow ⊆ Ioo (-1:ℝ) 1 :=
  gridWindow_support.trans (Icc_subset_Ioo (by norm_num) (by norm_num))

private theorem gridWindow_vanish {t : ℝ} {j : ℤ} (h : j≠⌊t⌋) (h' : j≠⌊t⌋+1) :
    gridWindow (t-j)=0 := by
  by_contra hne
  have ht : t-(j:ℝ) ∈ Ioo (-1:ℝ) 1 := gridWindow_interior (subset_tsupport _ hne)
  by_cases hj : j≤⌊t⌋
  · have hh : (j:ℝ)+1 ≤ (⌊t⌋:ℝ) := by exact_mod_cast (show j+1≤⌊t⌋ by omega)
    linarith [ht.2,Int.floor_le t]
  · have hh : (⌊t⌋:ℝ)+2 ≤ (j:ℝ) := by exact_mod_cast (show ⌊t⌋+2≤j by omega)
    linarith [ht.1,Int.lt_floor_add_one t]

/-- Periodization by the congruence class of an integer center. -/
def gridPartition (K : ℕ) (v : ZMod K) (x : ℝ) : ℝ :=
  ∑' j : ℤ, if (j : ZMod K)=v then gridWindow ((K:ℝ)*x-j) else 0

theorem gridPartition_local (K : ℕ) (v : ZMod K) (x : ℝ) :
    let t := (K:ℝ)*x
    gridPartition K v x =
      (if (⌊t⌋:ZMod K)=v then gridWindow (t-⌊t⌋) else 0)+
      (if ((⌊t⌋+1:ℤ):ZMod K)=v then gridWindow (t-(⌊t⌋+1:ℤ)) else 0) := by
  classical
  let t := (K:ℝ)*x
  rw [gridPartition,tsum_eq_sum (s := {⌊t⌋,⌊t⌋+1})]
  · simp only [Finset.sum_insert (show ⌊t⌋∉({⌊t⌋+1}:Finset ℤ) by simp),Finset.sum_singleton]
    rfl
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    split_ifs
    · exact gridWindow_vanish hj.1 hj.2
    · rfl

theorem gridPartition_nonneg (K : ℕ) (v : ZMod K) (x : ℝ) : 0≤gridPartition K v x := by
  rw [gridPartition_local]
  apply add_nonneg <;> split_ifs <;> first | exact (gridWindow_bounds _).1 | exact le_rfl

theorem gridPartition_sum (K : ℕ) [NeZero K] (x : ℝ) : ∑ v : ZMod K, gridPartition K v x=1 := by
  let t := (K:ℝ)*x
  simp only [gridPartition_local,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change gridWindow (t-⌊t⌋)+gridWindow (t-(⌊t⌋+1:ℤ))=1
  let s := t-(⌊t⌋:ℝ)
  have hs : 0≤s := sub_nonneg.mpr (Int.floor_le t)
  have hs' : s<1 := by dsimp only [s]; linarith [Int.lt_floor_add_one t]
  rw [show t-((⌊t⌋+1:ℤ):ℝ)=s-1 by simp only [Int.cast_add,Int.cast_one,s]; ring]
  change gridWindow s+gridWindow (s-1)=1
  simp only [gridWindow,sub_add_cancel,Real.smoothTransition.one_of_one_le (show 1≤2*(s+1)-1/2 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2*(s-1)-1/2≤0 by linarith)]
  ring

theorem gridPartition_periodic (K : ℕ) (v : ZMod K) : Function.Periodic (gridPartition K v) 1 := by
  intro x
  rw [gridPartition_local,gridPartition_local]
  simp only [mul_add,mul_one,Int.floor_add_natCast,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,
    add_zero,Int.cast_one]
  have h₁ (a b c : ℝ) : a+b-(c+b)=a-c := by ring
  have h₂ (a b c : ℝ) : a+b-(c+b+1)=a-(c+1) := by ring
  simp only [h₁,h₂]

theorem gridPartition_smooth (K : ℕ) (v : ZMod K) : ContDiff ℝ ∞ (gridPartition K v) := by
  classical
  rw [contDiff_iff_contDiffAt]; intro x
  let t := (K:ℝ)*x
  let S := Finset.Icc (⌊t⌋-2) (⌊t⌋+2)
  let f (j : ℤ) (y : ℝ) := if (j:ZMod K)=v then gridWindow ((K:ℝ)*y-j) else 0
  have hf (j : ℤ) : ContDiff ℝ ∞ (f j) := by
    unfold f; split_ifs
    · exact gridWindow_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    · exact contDiff_const
  have he : gridPartition K v =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ S, f j y := by
    have hn : ∀ᶠ y in 𝓝 x, (K:ℝ)*y ∈ Ioo (t-1) (t+1) :=
      (continuous_const.mul continuous_id).continuousAt.eventually_mem (Ioo_mem_nhds (by dsimp [t]; linarith) (by dsimp [t]; linarith))
    filter_upwards [hn] with y hy
    apply tsum_eq_sum; intro j hj
    by_cases hh : (j:ZMod K)=v
    · rw [ite_eq_left hh]; by_contra hz
      have hb := gridWindow_interior (subset_tsupport _ hz)
      apply hj; apply Finset.mem_Icc.mpr
      constructor
      · by_contra! h
        have hh' : (j:ℝ)≤(⌊t⌋:ℝ)-3 := by exact_mod_cast (show j≤⌊t⌋-3 by omega)
        linarith [hb.2,hy.1,Int.floor_le t]
      · by_contra! h
        have hh' : (⌊t⌋:ℝ)+3≤(j:ℝ) := by exact_mod_cast (show ⌊t⌋+3≤j by omega)
        linarith [hb.1,hy.2,Int.lt_floor_add_one t]
    · rw [ite_eq_right hh]
  exact (ContDiffAt.congr_of_eventuallyEq (ContDiff.sum (fun j (_ : j∈S) ↦ hf j)).contDiffAt he)

end ShallowSobolev
