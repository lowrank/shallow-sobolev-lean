module

public import ShallowSobolev.CellJet

/-! # Support of the derivatives of a cell test

The supports of derivatives remain inside the two neighboring grid
intervals in each coordinate. Periodization through the end of an
interval preserves this property.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped Real ContDiff

namespace ShallowSobolev

theorem offset_support_third {V : ℕ} (hV : 3≤V) {a : ℝ} {f : ℝ → ℝ}
    (hf : tsupport f ⊆ (fun u ↦ (V:ℝ)*(u-a)) ⁻¹' Ioo (-1:ℝ) 1) :
    tsupport f ⊆ Ioo (a-1/3) (a+1/3) := by
  intro u hu
  have H := hf hu
  change -1<(V:ℝ)*(u-a) ∧ (V:ℝ)*(u-a)<1 at H
  have hV' : (3:ℝ)≤V := by exact_mod_cast hV
  constructor <;> by_contra! hh <;> nlinarith [H.1,H.2]

theorem periodicCell_neighbour {V : ℕ} [NeZero V] (hV : 3≤V) (v : ZMod V) {f : ℝ → ℝ}
    (hf : tsupport f ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter v)) ⁻¹' Ioo (-1:ℝ) 1) (y : ℝ)
    (hy : y∈tsupport (fun t : ℝ ↦ periodicCell (offsetCenter v) f t)) : v∈gridNeighbours V y :=
  localOffset_neighbour v y (abs_lt.mpr (hf (periodicCell_support_lift (offset_support_third hV hf) y hy)))

theorem gridPartition_neighbour {K : ℕ} [NeZero K] (hK : 3≤K) (v : ZMod K) (y : ℝ) (hy : y∈tsupport (gridPartition K v)) :
    v∈gridNeighbours K y := by
  let a := offsetCenter v
  let f (u : ℝ) := gridWindow ((K:ℝ)*(u-a))
  have he : gridPartition K v=(fun t : ℝ ↦ periodicCell a f t) := funext (gridPartition_lift hK v)
  exact periodicCell_neighbour hK v (fun _ hu ↦ gridWindow_interior (tsupport_comp_subset_preimage gridWindow
    (by fun_prop : Continuous (fun u : ℝ ↦ (K:ℝ)*(u-a))) hu)) y (he ▸ hy)

theorem rawCell_support {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (hK : 3≤K)
    (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q R : ℕ) (u : Space (h+1)) (g : ℝ → ℝ)
    (hg : ∀ y∈tsupport g, C.2∈gridNeighbours (D*Q) y) (w : List (Space (h+1))) (x : Space (h+1))
    (hx : wordJet w (rawCell F C q R u g) x≠0) :
    C∈adjacentCells K (D*Q) (fun i : Fin h ↦ x i.castSucc) (x (Fin.last h)) := by
  have hraw := wordJet_support w _ (subset_tsupport _ hx)
  have ha : chartHead h x∈tsupport (chartCell C.1) := tsupport_comp_subset_preimage (chartCell C.1)
    (chartHead h).continuous (tsupport_mul_subset_left (tsupport_mul_subset_left (tsupport_mul_subset_left hraw)))
  have ho : chartLast h x∈tsupport g := tsupport_comp_subset_preimage g (chartLast h).continuous
    (tsupport_comp_subset (g := Complex.ofReal) rfl _ (tsupport_mul_subset_right hraw))
  apply mem_product.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_,hg _ ho⟩
  intro i
  have hap : chartHead h x∈tsupport (fun z : Space h ↦ angularPartition C.1 z.ofLp) :=
    tsupport_mul_subset_right (tsupport_comp_subset (g := Complex.ofReal) rfl _ ha)
  have hsub : tsupport (fun z : Space h ↦ angularPartition C.1 z.ofLp) ⊆
      tsupport (fun z : Space h ↦ gridPartition K (C.1 i) (z i)) := by
    apply closure_mono; intro z hz hzero
    exact hz (prod_eq_zero (mem_univ i) hzero)
  have hm := tsupport_comp_subset_preimage (gridPartition K (C.1 i)) (PiLp.continuous_apply 2 (fun _ : Fin h ↦ ℝ) i) (hsub hap)
  exact gridPartition_neighbour hK (C.1 i) ((chartHead h x) i) hm

end ShallowSobolev
