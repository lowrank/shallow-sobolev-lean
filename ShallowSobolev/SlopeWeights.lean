module

public import ShallowSobolev.GridTest

/-! # Measurable averaging of frozen grid tests

The grid construction can choose arbitrary interpolants at a single slope.
For an unrestricted *fixed* network its evaluation on a frozen grid varies
continuously with the slope. Compactness therefore permits a finite convex
combination of frozen grids with arbitrarily small network response. This
avoids any measurability assumption on the original choices.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped InnerProductSpace Real

namespace ShallowSobolev

theorem frozen_grid_continuous {h K V : ℕ} [NeZero K] [NeZero V]
    (κ : GridCell h K V → ℝ → ℝ)
    (hκ : ∀ C, Continuous (periodicCell (offsetCenter C.2) (κ C)))
    (P : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℝ) (hP : ∀ C, Continuous (P C))
    (b : UnitAddTorus (Fin h) → ℝ) (q : ℕ) (x : UnitAddTorus (Fin (h+1))) :
    Continuous (fun ζ ↦ gridTest κ P b q ζ x) := by
  let y (ζ : Space h) := tiltOffset ζ x
  have hy : Continuous y := continuous_const.add (continuous_id.inner continuous_const)
  have hyt : Continuous (fun ζ ↦ (y ζ:UnitAddCircle)) := continuous_quotient_mk'.comp hy
  have hz : Continuous (fun ζ ↦ tiltedPoint ζ x) := (continuous_angleOffset h).comp (continuous_const.prodMk hyt)
  apply continuous_const.mul
  unfold gridDifference
  apply continuous_finsetSum; intro i _
  apply continuous_const.mul
  apply continuous_finsetSum; intro v _
  exact ((hP (i,v)).comp hz).mul (((gridPartition_smooth V v).continuous.comp hy).sub ((hκ (i,v)).comp hyt))

theorem network_response_continuous_parameter {α : Type*} [TopologicalSpace α] {h n k L : ℕ}
    (G : Network (h+1) n) (U : α → UnitAddTorus (Fin (h+1)) → ℝ) (hU : ∀ x, Continuous (fun a ↦ U a x)) :
    Continuous (fun a ↦ networkTorusResponse k L G (U a)) := by
  classical
  unfold networkTorusResponse Network.ridgeFunctional
  apply continuous_finsetSum; intro i _
  split_ifs
  · unfold signedOrbitAverage
    simp only [smul_eq_mul]
    exact continuous_const.mul (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ (fun g _ ↦ continuous_const.mul (hU _)))))
  · exact continuous_const

/-- For each member of a compact slope set there is a test with zero nodal
response there. The mixture uses finitely many of these tests. Its weights
are measurable on the ambient space and continuous on the whole slope set. -/
theorem finite_slope_weights {h : ℕ} {D : Set (Space h)} (hD : IsCompact D)
    (E : D → Space h → ℝ) (hE : ∀ j, Continuous (E j)) (hz : ∀ j, E j j.val=0)
    {τ : ℝ} (hτ : 0<τ) :
    ∃ (S : Finset D) (w : D → Space h → ℝ),
      (∀ j, Measurable (w j) ∧ ContinuousOn (w j) D ∧ ∀ ζ, 0≤w j ζ) ∧
      (∀ ζ ∈ D, ∑ j ∈ S, w j ζ=1) ∧
      (∀ j ∈ S, ∀ ζ, 0<w j ζ → |E j ζ|<τ) ∧
      ∀ ζ ∈ D, |∑ j ∈ S, w j ζ*E j ζ|≤τ := by
  classical
  let U (j : D) : Set (Space h) := {ζ | |E j ζ|<τ}
  have hU (j : D) : IsOpen (U j) := isOpen_lt (hE j).abs continuous_const
  obtain ⟨S,hS⟩ := hD.elim_finite_subcover U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,by
    change |E ⟨x,hx⟩ x|<τ; simpa only [hz,abs_zero] using hτ⟩)
  let f (j : D) (ζ : Space h) := max 0 (τ-|E j ζ|)
  let A (ζ : Space h) := ∑ j ∈ S, f j ζ
  let w (j : D) (ζ : Space h) := f j ζ/A ζ
  have hf (j : D) : Continuous (f j) := continuous_const.max (continuous_const.sub (hE j).abs)
  have hA : Continuous A := continuous_finsetSum _ (fun j _ ↦ hf j)
  have hf0 (j : D) (ζ : Space h) : 0≤f j ζ := le_max_left ..
  have hA0 (ζ : Space h) : 0≤A ζ := sum_nonneg fun j _ ↦ hf0 j ζ
  have hAp (ζ : Space h) (hζ : ζ∈D) : 0<A ζ := by
    obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp (hS hζ)
    apply lt_of_lt_of_le _ (single_le_sum (fun j _ ↦ hf0 j ζ) hj)
    exact (sub_pos.mpr he).trans_le (le_max_right ..)
  have hw (j : D) (ζ : Space h) : 0≤w j ζ := div_nonneg (hf0 ..) (hA0 _)
  have hs (ζ : Space h) (hζ : ζ∈D) : ∑ j ∈ S, w j ζ=1 := by
    unfold w; rw [← sum_div]; exact div_self (hAp ζ hζ).ne'
  have hsmall (j : D) (ζ : Space h) (hp : 0<w j ζ) : |E j ζ|<τ := by
    have hf' : 0<f j ζ := lt_of_le_of_ne (hf0 ..) (by rintro he; simp [w,← he] at hp)
    simpa only [f,lt_max_iff,lt_irrefl,false_or,sub_pos] using hf'
  refine ⟨S,w,fun j ↦ ⟨(hf j).measurable.div hA.measurable,
    (hf j).continuousOn.div hA.continuousOn (fun ζ hζ ↦ (hAp ζ hζ).ne'),hw j⟩,hs,fun j _ ↦ hsmall j,?_⟩
  intro ζ hζ
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ S, w j ζ*τ := by
      apply sum_le_sum; intro j _
      rw [abs_mul,abs_of_nonneg (hw ..)]
      by_cases hj : w j ζ=0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left (hsmall j ζ (lt_of_le_of_ne (hw ..) (Ne.symm hj))).le (hw ..)
    _ = _ := by rw [← sum_mul,hs ζ hζ,one_mul]

end ShallowSobolev
