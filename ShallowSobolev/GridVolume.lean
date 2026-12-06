module

public import ShallowSobolev.HeavyGrid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Volume and square-integral bounds for the grid cells

Each active cell lies in a product of circular intervals. Its measure is
at most twice the grid spacing per coordinate. At a fixed point at most
two neighboring intervals per coordinate can contribute to a sum.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Metric
open scoped Real ENNReal

namespace ShallowSobolev

theorem grid_neighbour_lift {K : ℕ} [NeZero K] (v : ZMod K) (y : ℝ) (hv : v∈gridNeighbours K y) :
    ∃ w : ℝ, (w:UnitAddCircle)=((offsetCenter v:ℝ):UnitAddCircle) ∧ |y-w|≤1/(K:ℝ) := by
  let t := (K:ℝ)*y
  have hK : 0<(K:ℝ) := by exact_mod_cast NeZero.pos K
  obtain ⟨j,hj,hc⟩ : ∃ j : ℤ, (j:ZMod K)=v ∧ |t-(j:ℝ)|≤1 := by
    rcases mem_insert.mp hv with hv|hv
    · exact ⟨⌊t⌋,hv.symm,abs_le.mpr ⟨by linarith [Int.floor_le t],by linarith [Int.lt_floor_add_one t]⟩⟩
    · refine ⟨⌊t⌋+1,(mem_singleton.mp hv).symm,?_⟩
      push_cast; exact abs_le.mpr ⟨by linarith [Int.floor_le t],by linarith [Int.lt_floor_add_one t]⟩
  have hcenter : ((offsetCenter v:ℝ):UnitAddCircle)=((j/K:ℝ):UnitAddCircle) := by
    change (((v.val:ℝ)/K:ℝ):UnitAddCircle)=_
    rw [← ZMod.toAddCircle_apply,← hj,ZMod.toAddCircle_intCast]
  refine ⟨j/K,hcenter.symm,?_⟩
  rw [show y-(j:ℝ)/K=(t-j)/K by dsimp [t]; field_simp,abs_div,abs_of_pos hK]
  exact div_le_div_of_nonneg_right hc hK.le

theorem grid_neighbour_close {K : ℕ} [NeZero K] (v : ZMod K) (y : ℝ) (hv : v∈gridNeighbours K y) :
    dist (y:UnitAddCircle) ((offsetCenter v:ℝ):UnitAddCircle)≤1/(K:ℝ) := by
  obtain ⟨w,hw,h⟩ := grid_neighbour_lift v y hv
  rw [← hw,dist_eq_norm,← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ)) (m := y-w)).trans h

theorem grid_center_lift {h K V : ℕ} [NeZero K] [NeZero V] (hKV : K≤V)
    (C : GridCell h K V) (x : Space (h+1))
    (hc : C∈adjacentCells K V (fun i : Fin h ↦ x i.castSucc) (x (Fin.last h))) :
    ∃ w : Space (h+1), toTorus 1 w=gridCenter C ∧ ‖x-w‖≤(h+1:ℕ)/(K:ℝ) := by
  have hK : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  obtain ⟨hθ,hy⟩ := mem_product.mp hc
  have H (i : Fin (h+1)) : ∃ w : ℝ, (w:UnitAddCircle)=gridCenter C i ∧ |x i-w|≤1/(K:ℝ) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · obtain ⟨w,hw,hd⟩ := grid_neighbour_lift C.2 _ hy
      exact ⟨w,by simpa [gridCenter,angleOffset] using hw,hd.trans (one_div_le_one_div_of_le hK (by exact_mod_cast hKV))⟩
    · obtain ⟨w,hw,hd⟩ := grid_neighbour_lift (C.1 j) _ (Fintype.mem_piFinset.mp hθ j)
      exact ⟨w,by simpa only [gridCenter,angleOffset,← Fin.succAbove_last_apply j,Fin.insertNth_apply_succAbove] using hw,hd⟩
  choose w hw hd using H
  let z : Space (h+1) := WithLp.toLp 2 w
  refine ⟨z,funext (fun i ↦ by simpa [toTorus,z] using hw i),?_⟩
  have hs : ‖x-z‖^2≤(h+1:ℕ)*(1/(K:ℝ))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply (sum_le_sum (g := fun _ ↦ (1/(K:ℝ))^2) (fun i _ ↦ ?_)).trans_eq
    · simp
    · change (x i-w i)^2≤_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  have hh : 1≤((h+1:ℕ):ℝ) := by exact_mod_cast (show 1≤h+1 by omega)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hs.trans
  calc
    _ ≤ (((h+1:ℕ):ℝ)*(h+1:ℕ))*(1/(K:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hh) (sq_nonneg _)
    _ = _ := by ring

def gridBox {h K V : ℕ} (C : GridCell h K V) : Set (UnitAddTorus (Fin (h+1))) :=
  Set.univ.pi fun i ↦ closedBall (gridCenter C i) (if i=Fin.last h then 1/(V:ℝ) else 1/(K:ℝ))

theorem measurable_gridBox {h K V : ℕ} (C : GridCell h K V) : MeasurableSet (gridBox C) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_closedBall)

theorem gridBox_volume {h K V : ℕ} [NeZero K] [NeZero V] (C : GridCell h K V) :
    (torusMeasure (h+1)).real (gridBox C)≤(2/(K:ℝ))^h*(2/(V:ℝ)) := by
  have hK : 0<(K:ℝ) := by exact_mod_cast NeZero.pos K
  have hV : 0<(V:ℝ) := by exact_mod_cast NeZero.pos V
  have hH : (volume : Measure UnitAddCircle)=AddCircle.haarAddCircle := by simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  simp only [measureReal_def,gridBox,torusMeasure,Measure.pi_pi,← hH,AddCircle.volume_closedBall,ENNReal.toReal_prod]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last,ite_false,ite_true,prod_const,card_univ,Fintype.card_fin,
    ENNReal.toReal_ofReal (le_min (by norm_num : (0:ℝ)≤1) (mul_nonneg (by norm_num : (0:ℝ)≤2) (one_div_nonneg.mpr hK.le))),
    ENNReal.toReal_ofReal (le_min (by norm_num : (0:ℝ)≤1) (mul_nonneg (by norm_num : (0:ℝ)≤2) (one_div_nonneg.mpr hV.le)))]
  simp only [← mul_div_assoc,mul_one]
  rw [mul_div_assoc]
  apply mul_le_mul (pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (min_le_right ..) _) (min_le_right ..)
  · exact le_min zero_le_one (by positivity)
  · positivity

theorem adjacentCell_in_box {h K V : ℕ} [NeZero K] [NeZero V] (C : GridCell h K V) (x : UnitAddTorus (Fin (h+1))) :
    C∈adjacentCells K V (fun i : Fin h ↦ centeredPosition (x i.castSucc)) (centeredPosition (x (Fin.last h))) → x∈gridBox C := by
  intro hc
  obtain ⟨hθ,hy⟩ := mem_product.mp hc
  intro i _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [ite_true,gridCenter,angleOffset,Fin.insertNth_apply_same,mem_closedBall]
    have H := grid_neighbour_close C.2 _ hy
    simpa only [show (centeredPosition (x (Fin.last h)):UnitAddCircle)=x (Fin.last h) from AddCircle.coe_equivIoc] using H
  · simp only [gridCenter,angleOffset,← Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove,mem_closedBall,Fin.succAbove_ne,ite_false]
    have H := grid_neighbour_close (C.1 j) _ (Fintype.mem_piFinset.mp hθ j)
    simpa only [Fin.succAbove_last_apply,show (centeredPosition (x j.castSucc):UnitAddCircle)=x j.castSucc from AddCircle.coe_equivIoc] using H

/-- Integrated bounded overlap retains the cell volume and squares the
sum of amplitudes within a cell only once. -/
theorem grid_square_integral_of_integrable {h K V : ℕ} [NeZero K] [NeZero V]
    (f : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℂ) (A : GridCell h K V → ℝ)
    (hi₀ : Integrable (fun x ↦ ‖∑ C, f C x‖^2) (torusMeasure (h+1)))
    (hb : ∀ C x, ‖f C x‖≤A C) (hs : ∀ C x, f C x≠0 →
      C∈adjacentCells K V (fun i : Fin h ↦ centeredPosition (x i.castSucc)) (centeredPosition (x (Fin.last h)))) :
    (∫ x, ‖∑ C, f C x‖^2 ∂torusMeasure (h+1)) ≤
      (2:ℝ)^(h+1)*((2/(K:ℝ))^h*(2/(V:ℝ)))*(∑ C, (A C)^2) := by
  classical
  let μ := torusMeasure (h+1)
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let T (x : UnitAddTorus (Fin (h+1))) := adjacentCells K V (fun i : Fin h ↦ centeredPosition (x i.castSucc)) (centeredPosition (x (Fin.last h)))
  let g (C : GridCell h K V) := (gridBox C).indicator (fun _ ↦ (A C)^2)
  have hgi (C : GridCell h K V) : Integrable (g C) μ := (integrable_const _).indicator (measurable_gridBox C)
  have hg (C : GridCell h K V) (x) : ‖f C x‖^2≤g C x := by
    by_cases hx : f C x=0
    · rw [hx,norm_zero,zero_pow (by decide : 2≠0)]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    · rw [show g C x=(A C)^2 from Set.indicator_of_mem (adjacentCell_in_box C x (hs C x hx)) _]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb C x) 2
  have hi (x : UnitAddTorus (Fin (h+1))) :
      ‖∑ C, f C x‖^2≤(2:ℝ)^(h+1)*(∑ C, g C x) := by
    have he : (∑ C, f C x)=∑ C ∈ T x, f C x :=
      (sum_subset (subset_univ _) (fun C _ hC ↦ not_ne_iff.mp (fun he ↦ hC (hs C x he)))).symm
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    apply (sq_sum_le_card_mul_sum_sq (s := T x) (f := fun C ↦ ‖f C x‖)).trans
    have ht : ((T x).card:ℝ)≤(2:ℝ)^(h+1) := by exact_mod_cast adjacentCells_card (h := h) K V _ _
    apply mul_le_mul ht _ (sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity)
    exact (sum_le_sum fun C _ ↦ hg C x).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun C _ _ ↦ (sq_nonneg _).trans (hg C x)))
  calc
    _ ≤ ∫ x, (2:ℝ)^(h+1)*(∑ C, g C x) ∂μ := integral_mono
      hi₀
      ((integrable_finsetSum _ (fun C _ ↦ hgi C)).const_mul _) hi
    _ = (2:ℝ)^(h+1)*∑ C, μ.real (gridBox C)*(A C)^2 := by
      rw [integral_const_mul,integral_finsetSum _ (fun C _ ↦ hgi C)]
      congr 1; apply sum_congr rfl; intro C _
      simp only [g,integral_indicator (measurable_gridBox C),setIntegral_const,smul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      exact sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_right (gridBox_volume C) (sq_nonneg _)

theorem grid_square_integral {h K V : ℕ} [NeZero K] [NeZero V]
    (f : GridCell h K V → C(UnitAddTorus (Fin (h+1)),ℂ)) (A : GridCell h K V → ℝ)
    (hb : ∀ C x, ‖f C x‖≤A C) (hs : ∀ C x, f C x≠0 →
      C∈adjacentCells K V (fun i : Fin h ↦ centeredPosition (x i.castSucc)) (centeredPosition (x (Fin.last h)))) :
    (∫ x, ‖∑ C, f C x‖^2 ∂torusMeasure (h+1)) ≤
      (2:ℝ)^(h+1)*((2/(K:ℝ))^h*(2/(V:ℝ)))*(∑ C, (A C)^2) :=
by
  let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
  exact grid_square_integral_of_integrable (fun C ↦ f C) A
    (((continuous_finsetSum _ (fun C _ ↦ (f C).continuous)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hb hs

end ShallowSobolev
