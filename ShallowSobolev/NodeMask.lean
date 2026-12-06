module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-! # A smooth cutoff at finitely many offset nodes

Convolve the indicator of the union of the unit intervals about the rescaled
nodes with a fixed nonnegative kernel. Each derivative then costs only the
inverse length scale, even when many nodes coincide.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped Convolution ENNReal ContDiff

namespace ShallowSobolev

private def maskBump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

private def kernel : ℝ → ℝ := maskBump.normed volume

private theorem kernel_smooth : ContDiff ℝ ∞ kernel := maskBump.contDiff_normed

private theorem kernel_compact : HasCompactSupport kernel := maskBump.hasCompactSupport_normed

private theorem kernel_zero {x : ℝ} (h : 1 ≤ |x|) : kernel x = 0 := by
  apply Function.notMem_support.mp
  rw [show Function.support kernel = ball 0 1 from maskBump.support_normed_eq]
  simpa [Real.dist_eq] using not_lt.mpr h

private def maskRegion {N : ℕ} (Y : Fin N → ℝ) (r : ℝ) : Set ℝ :=
  ⋃ i, closedBall (Y i) r

private theorem region_measurable {N : ℕ} (Y : Fin N → ℝ) (r : ℝ) :
    MeasurableSet (maskRegion Y r) := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall

private def smoothIndicator (E : Set ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  convolution (E.indicator (fun _ ↦ (1:ℝ))) f (ContinuousLinearMap.mul ℝ ℝ) volume

private theorem smoothIndicator_apply {E : Set ℝ} (hE : MeasurableSet E) (f : ℝ → ℝ) (x : ℝ) :
    smoothIndicator E f x = ∫ y in E, f (x-y) := by
  rw [smoothIndicator,convolution_def,← integral_indicator hE]
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by by_cases hy : y ∈ E <;> simp [hy]

private theorem local_indicator {E : Set ℝ} (hE : MeasurableSet E) :
    LocallyIntegrable (E.indicator (fun _ ↦ (1:ℝ))) volume :=
  (continuous_const.locallyIntegrable (μ := volume)).indicator hE

private theorem smooth_indicator {E : Set ℝ} (hE : MeasurableSet E) :
    ContDiff ℝ ∞ (smoothIndicator E kernel) :=
  kernel_compact.contDiff_convolution_right _ (local_indicator hE) kernel_smooth

private theorem kernel_derivatives (b : ℕ) : HasCompactSupport (iteratedDeriv b kernel) ∧
    ContDiff ℝ ∞ (iteratedDeriv b kernel) := by
  induction b with
  | zero => simpa using And.intro kernel_compact kernel_smooth
  | succ b ih =>
    rw [iteratedDeriv_succ]
    exact ⟨ih.1.deriv,(contDiff_infty_iff_deriv.mp ih.2).2⟩

private theorem indicator_derivatives {E : Set ℝ} (hE : MeasurableSet E) (b : ℕ) :
    iteratedDeriv b (smoothIndicator E kernel) = smoothIndicator E (iteratedDeriv b kernel) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact funext fun x ↦ ((kernel_derivatives b).1.hasDerivAt_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) (local_indicator hE) ((kernel_derivatives b).2.of_le (by simp)) x).deriv

private theorem unit_mask_bounds {N : ℕ} (Y : Fin N → ℝ) :
    let E := maskRegion Y 1
    (∀ x, 0 ≤ smoothIndicator E kernel x ∧ smoothIndicator E kernel x ≤ 1) ∧
    (∀ i, smoothIndicator E kernel (Y i) = 1) ∧
    (∀ x ∉ maskRegion Y 2, smoothIndicator E kernel x = 0) := by
  let E := maskRegion Y 1
  have hE := region_measurable Y 1
  have hI (x : ℝ) : Integrable (fun y ↦ kernel (x-y)) := maskBump.integrable_normed.comp_sub_left x
  have hm (x : ℝ) : (∫ y, kernel (x-y)) = 1 :=
    (integral_sub_left_eq_self kernel volume x).trans maskBump.integral_normed
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [smoothIndicator_apply hE]
    exact ⟨integral_nonneg fun y ↦ maskBump.nonneg_normed (x-y),
      (setIntegral_le_integral (hI x) (Eventually.of_forall fun y ↦ maskBump.nonneg_normed (x-y))).trans_eq (hm x)⟩
  · rw [smoothIndicator_apply hE]
    apply Eq.trans _ (hm (Y i))
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply kernel_zero
    by_contra! h
    exact hy (mem_iUnion_of_mem i (show y ∈ closedBall (Y i) 1 by
      simpa [Real.dist_eq,abs_sub_comm] using h.le))
  · rw [smoothIndicator_apply hE]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have hdist : 2 < dist x (Y i) := lt_of_not_ge (fun hh ↦ hx (mem_iUnion_of_mem i hh))
    apply kernel_zero
    have htri := dist_triangle x y (Y i)
    have hyi : dist y (Y i) ≤ 1 := hi
    rw [Real.dist_eq x y] at htri
    linarith

/-- For every scale `r > 0` the cutoff equals one at every node, has support
of length at most `4 N r`, and its derivative of order `b` costs `r⁻¹ ^ b`.
The constants are independent of the node locations and of their number. -/
theorem smooth_node_mask :
    ∃ A : ℕ → ℝ, (∀ b, 0 ≤ A b) ∧ ∀ (N : ℕ) (Y : Fin N → ℝ) (r : ℝ), 0 < r →
      ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, 0 ≤ H x ∧ H x ≤ 1) ∧ (∀ i, H (Y i) = 1) ∧
        HasCompactSupport H ∧ volume.real (tsupport H) ≤ 4*N*r ∧
        ∀ b x, |iteratedDeriv b H x| ≤ A b * r⁻¹^b := by
  let A (b : ℕ) := ∫ y, ‖iteratedDeriv b kernel y‖
  refine ⟨A,fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _),fun N Y r hr ↦ ?_⟩
  let W (i : Fin N) := r⁻¹ * Y i
  let E := maskRegion W 1
  let U := smoothIndicator E kernel
  let H (x : ℝ) := U (r⁻¹*x)
  have hE := region_measurable W 1
  have hU : ContDiff ℝ ∞ U := smooth_indicator hE
  obtain ⟨hb,hn,hs⟩ := unit_mask_bounds W
  have hclosed : IsClosed (maskRegion Y (2*r)) := isClosed_iUnion_of_finite (fun _ ↦ isClosed_closedBall)
  have hsub : tsupport H ⊆ maskRegion Y (2*r) := by
    apply closure_minimal _ hclosed
    intro x hx
    by_contra h
    apply hx
    apply hs
    intro hx'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    apply h (mem_iUnion_of_mem i ?_)
    have hi' : |r⁻¹ * (x-Y i)| ≤ 2 := by
      rw [mul_sub]; exact (show dist (r⁻¹*x) (r⁻¹*Y i) ≤ 2 from hi)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul,div_le_iff₀ hr] at hi'
    exact hi'
  have hcompact : HasCompactSupport H :=
    (isCompact_iUnion (fun i : Fin N ↦ isCompact_closedBall (Y i) (2*r))).of_isClosed_subset (isClosed_tsupport _) hsub
  refine ⟨H,hU.comp (contDiff_const.mul contDiff_id),fun x ↦ hb _,hn,hcompact,?_,?_⟩
  · have hv : volume (maskRegion Y (2*r)) ≤ ENNReal.ofReal (4*N*r) := by
      calc
        _ ≤ ∑ i : Fin N, volume (closedBall (Y i) (2*r)) := measure_iUnion_fintype_le _ _
        _ = _ := by
          simp only [Real.volume_closedBall,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
          rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
          congr 1; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hv)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · intro b x
    have hd := kernel_derivatives b
    have hi : Integrable (iteratedDeriv b kernel) := hd.2.continuous.integrable_of_hasCompactSupport hd.1
    have hle (t : ℝ) : |iteratedDeriv b U t| ≤ A b := by
      change |iteratedDeriv b (smoothIndicator E kernel) t| ≤ _
      rw [indicator_derivatives hE,smoothIndicator_apply hE,← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        (setIntegral_le_integral (hi.norm.comp_sub_left t) (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_eq
        (integral_sub_left_eq_self (fun y ↦ ‖iteratedDeriv b kernel y‖) volume t)
    rw [show H = (fun x ↦ U (r⁻¹*x)) from rfl,iteratedDeriv_comp_const_mul (hU.of_le (by simp)) r⁻¹,abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _),mul_comm (A b)]
    exact mul_le_mul_of_nonneg_left (hle _) (by positivity)

end ShallowSobolev
