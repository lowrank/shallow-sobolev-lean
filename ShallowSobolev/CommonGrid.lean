module

public import ShallowSobolev.GridCells

/-! # Interpolation simultaneously on every cell of a common grid

For one fixed slope, the same offset correction works at all frequencies.
Its derivatives depend on the actual number of nodes in the cell. Multiplying
by any further cell or carrier factors preserves exact nodal cancellation.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped ContDiff

namespace ShallowSobolev

def angularPartition {h K : ℕ} (i : Fin h → ZMod K) (θ : Fin h → ℝ) : ℝ :=
  ∏ t, gridPartition K (i t) (θ t)

theorem angularPartition_sum {h K : ℕ} [NeZero K] (θ : Fin h → ℝ) :
    ∑ i : Fin h → ZMod K, angularPartition i θ = 1 := by
  change (∑ i : Fin h → ZMod K, ∏ t, gridPartition K (i t) (θ t))=1
  rw [← Fintype.prod_sum (fun t (v : ZMod K) ↦ gridPartition K v (θ t))]
  simp [gridPartition_sum]

theorem angularPartition_nonneg {h K : ℕ} (i : Fin h → ZMod K) (θ : Fin h → ℝ) :
    0≤angularPartition i θ := prod_nonneg fun _ _ ↦ gridPartition_nonneg ..

private theorem angularPartition_zero {h K : ℕ} (i : Fin h → ZMod K) (θ : Fin h → ℝ)
    (hi : i∉Fintype.piFinset (fun t ↦ gridNeighbours K (θ t))) : angularPartition i θ=0 := by
  simp only [Fintype.mem_piFinset,not_forall] at hi
  obtain ⟨t,ht⟩ := hi
  exact prod_eq_zero (mem_univ t) (gridPartition_zero ht)

def offsetCenter {V : ℕ} (v : ZMod V) : ℝ := (v.val:ℝ)/V

/-- Uniform cellwise interpolation, including Fourier remainder, local support
and exact zeros at every node of the full parameter grid. The points may
coincide and the offset representatives may cross the end of a period. -/
theorem common_grid_interpolation (R : ℕ) :
    ∃ (A : ℕ → ℝ) (B : ℝ), (∀ b, 0≤A b) ∧ 0≤B ∧
    ∀ {h K V N : ℕ} [NeZero K] [NeZero V], 3≤V →
      ∀ (θ : Fin N → Fin h → ℝ) (y : Fin N → ℝ),
      ∃ κ : GridCell h K V → ℝ → ℝ,
        (∀ C, let a := offsetCenter C.2
          let M := (cellNodes θ y C).card
          ContDiff ℝ ∞ (κ C) ∧ tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-a)) ⁻¹' Ioo (-1:ℝ) 1 ∧
          (M=0 → κ C=0) ∧ (∀ l<R, (∫ u, (u-a)^l*κ C u)=0) ∧
          (∀ b u, |iteratedDeriv b (κ C) u|≤A b*((V:ℝ)*M)^b) ∧
          ∀ ξ, ‖offsetCoefficient (κ C) ξ‖≤(B/V)*min 1 ((|ξ|/V)^R)) ∧
        ∀ C (j : Fin N), angularPartition C.1 (θ j)*
          (gridPartition V C.2 (y j)-κ C (localOffset (offsetCenter C.2) (y j)))=0 := by
  classical
  obtain ⟨A,B,H⟩ := local_offset_interpolation R gridWindow_smooth gridWindow_interior
  refine ⟨fun b ↦ max 0 (A b),max 0 B,fun _ ↦ le_max_left ..,le_max_left ..,?_⟩
  intro h K V N _ _ hV θ y
  have hv : (0:ℝ)<V := by exact_mod_cast (show 0<V by omega)
  let T (C : GridCell h K V) := cellNodes θ y C
  have cell (C : GridCell h K V) :
      let a := offsetCenter C.2
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ (fun u ↦ (V:ℝ)*(u-a)) ⁻¹' Ioo (-1:ℝ) 1 ∧
        ((T C).card=0 → f=0) ∧ (∀ l<R, (∫ u, (u-a)^l*f u)=0) ∧
        (∀ b u, |iteratedDeriv b f u|≤max 0 (A b)*((V:ℝ)*(T C).card)^b) ∧
        (∀ ξ, ‖offsetCoefficient f ξ‖≤(max 0 B/V)*min 1 ((|ξ|/V)^R)) ∧
        ∀ j ∈ T C, f (localOffset a (y j))=gridPartition V C.2 (y j) := by
    let a := offsetCenter C.2
    by_cases hpos : (T C).card=0
    · refine ⟨0,contDiff_const,by simp,fun _ ↦ rfl,by simp,?_,?_,?_⟩
      · intro b u
        rw [iteratedDeriv_const_zero,abs_zero]; exact (by positivity : 0≤max 0 (A b)*((V:ℝ)*(T C).card)^b)
      · intro ξ
        simp only [offsetCoefficient,Pi.zero_apply,Complex.ofReal_zero,mul_zero,integral_zero,norm_zero]
        exact mul_nonneg (div_nonneg (le_max_left ..) hv.le) (le_min zero_le_one (pow_nonneg (div_nonneg (abs_nonneg _) hv.le) _))
      · simp [Finset.card_eq_zero.mp hpos]
    · let e := (T C).equivFin
      let Y (j : Fin (T C).card) := localOffset a (y (e.symm j).val)
      obtain ⟨f,hf,hs,he,hm,hd,hfour⟩ := H V a (T C).card Y hv (by omega)
      refine ⟨f,hf,hs,fun hh ↦ (hpos hh).elim,hm,fun b u ↦ (hd b u).trans ?_,fun ξ ↦ (hfour ξ).trans ?_,?_⟩
      · exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
      · gcongr; exact le_max_right ..
      · intro j hj
        rw [gridPartition_lift hV C.2]
        simpa only [Y,Equiv.symm_apply_apply,a,offsetCenter] using he (e ⟨j,hj⟩)
  choose κ hκ using cell
  refine ⟨κ,fun C ↦ ⟨(hκ C).1,(hκ C).2.1,(hκ C).2.2.1,(hκ C).2.2.2.1,
    (hκ C).2.2.2.2.1,(hκ C).2.2.2.2.2.1⟩,fun C j ↦ ?_⟩
  by_cases hj : j ∈ T C
  · simp only [(hκ C).2.2.2.2.2.2 j hj,sub_self,mul_zero]
  · have hn : C∉adjacentCells K V (θ j) (y j) := fun hn ↦ hj (mem_filter.mpr ⟨mem_univ _,hn⟩)
    by_cases ha : C.1 ∈ Fintype.piFinset (fun t ↦ gridNeighbours K (θ j t))
    · have hv' : C.2∉gridNeighbours V (y j) := fun hc ↦ hn (mem_product.mpr ⟨ha,hc⟩)
      have hz : κ C (localOffset (offsetCenter C.2) (y j))=0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hv' (localOffset_neighbour C.2 (y j) (abs_lt.mpr ((hκ C).2.1 hs)))
      rw [gridPartition_zero hv',hz,sub_self,mul_zero]
    · rw [angularPartition_zero _ _ ha,zero_mul]

end ShallowSobolev
