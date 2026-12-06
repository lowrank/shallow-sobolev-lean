module

public import ShallowSobolev.NodeMask
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The moment matrix for offset interpolation

Multiplying a fixed positive bump by the monomials gives a nonsingular moment
matrix. Removing a set of sufficiently small length leaves its inverse
uniformly bounded. The radius and the coefficient bounds depend only on the
number of prescribed moments and the fixed data.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Finset Polynomial
open scoped Topology ContDiff Matrix

namespace ShallowSobolev

def momentBump : ContDiffBump (0 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def momentBasis (i : ℕ) (x : ℝ) := momentBump x*x^i

theorem momentBasis_smooth (i : ℕ) : ContDiff ℝ ∞ (momentBasis i) :=
  momentBump.contDiff.mul (contDiff_id.pow _)

theorem momentBasis_compact (i : ℕ) : HasCompactSupport (momentBasis i) :=
  momentBump.hasCompactSupport.mul_right

theorem momentBasis_support (i : ℕ) : tsupport (momentBasis i) ⊆ closedBall 0 (1/2:ℝ) := by
  apply tsupport_mul_subset_left.trans
  exact momentBump.tsupport_eq.le

private theorem momentBasis_bound (i : ℕ) (x : ℝ) : |momentBasis i x| ≤ 1 := by
  by_cases hx : x ∈ closedBall 0 (1/2:ℝ)
  · have hh : |x| ≤ 1/2 := by simpa [Real.dist_eq] using hx
    simpa [momentBasis,abs_mul,abs_pow, abs_of_nonneg momentBump.nonneg] using
      mul_le_mul momentBump.le_one (pow_le_one₀ (abs_nonneg x) (by linarith : |x| ≤ 1) (n := i))
        (pow_nonneg (abs_nonneg _) _) zero_le_one
  · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (momentBasis_support i hm)),abs_zero]; norm_num

private theorem gram_integrable (i : ℕ) :
    Integrable (momentBasis i) := (momentBasis_smooth i).continuous.integrable_of_hasCompactSupport (momentBasis_compact i)

private def gram (R : ℕ) (H : ℝ → ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  fun j i ↦ ∫ x, momentBasis ((i:ℕ)+(j:ℕ)) x*(1-H x)

private theorem gram_nonsingular (R : ℕ) : (gram R 0).det ≠ 0 := by
  classical
  intro h
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let P := ofFn R v
  have hP : P ≠ 0 := fun hp ↦ hv (injective_ofFn R (hp.trans (ofFn_zero R).symm))
  have hev (x : ℝ) : P.eval x = ∑ i : Fin R, v i*x^(i:ℕ) := by
    simp only [P,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial]
  have hcont : Continuous (fun x ↦ P.eval x) := by
    simp_rw [hev]; fun_prop
  have hi (j : ℕ) : Integrable (fun x ↦ P.eval x * momentBasis j x) :=
    (hcont.mul (momentBasis_smooth j).continuous).integrable_of_hasCompactSupport (momentBasis_compact j).mul_left
  have hz (j : Fin R) : (∫ x, P.eval x * momentBasis j x) = 0 := by
    calc
      _ = ∫ x, ∑ i : Fin R, v i * momentBasis ((i:ℕ)+j) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          dsimp only
          rw [hev,Finset.sum_mul]; apply Finset.sum_congr rfl
          intro i _; simp only [momentBasis,pow_add]; ring
      _ = ∑ i : Fin R, v i * ∫ x, momentBasis ((i:ℕ)+j) x := by
        rw [integral_finsetSum _ (fun i _ ↦ (gram_integrable _).const_mul (v i))]
        simp only [integral_const_mul]
      _ = 0 := by
        simpa [gram,Matrix.mulVec,dotProduct,mul_comm] using congrFun hker j
  have hquad : (∫ x, momentBump x*(P.eval x)^2) = 0 := by
    calc
      _ = ∫ x, ∑ i : Fin R, v i * (P.eval x * momentBasis i x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          dsimp only
          conv_lhs => rw [pow_two]; arg 2; arg 2; rw [hev]
          rw [Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; unfold momentBasis; ring
      _ = ∑ i : Fin R, v i * ∫ x, P.eval x * momentBasis i x := by
        rw [integral_finsetSum Finset.univ (fun (i : Fin R) _ ↦ (hi (i:ℕ)).const_mul (v i))]
        simp only [integral_const_mul]
      _ = 0 := by simp [hz]
  obtain ⟨x,hx,hroot⟩ := (Ioo_infinite (show -(1/2:ℝ)<1/2 by norm_num)).exists_notMem_finite
    (P.finite_setOfPred_isRoot hP)
  have hφ : 0 < momentBump x := momentBump.pos_of_mem_ball (by
    simpa [Real.dist_eq,abs_lt,momentBump] using hx)
  have hp : P.eval x ≠ 0 := hroot
  have hh := (momentBump.continuous.mul (hcont.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) (momentBump.hasCompactSupport.mul_right) (fun t ↦ mul_nonneg momentBump.nonneg (sq_nonneg _))
    (mul_ne_zero hφ.ne' (pow_ne_zero _ hp))
  exact hh.ne' hquad

attribute [local instance] Matrix.seminormedAddCommGroup

private theorem inverse_near {R : ℕ} (A : Matrix (Fin R) (Fin R) ℝ) (hA : A.det ≠ 0) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ B : Matrix (Fin R) (Fin R) ℝ,
      (∀ i j, |B i j-A i j| < δ) → B.det ≠ 0 ∧ ∀ i j, |B⁻¹ i j| ≤ M := by
  have hdet : ∀ᶠ B : Matrix (Fin R) (Fin R) ℝ in 𝓝 A, B.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually_ne hA
  have hinv := continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA)
  let M := ‖A⁻¹‖+1
  have hM : ‖A⁻¹‖ < M := by dsimp [M]; linarith
  have hh := hdet.and ((continuous_norm.continuousAt.comp hinv).eventually_lt continuousAt_const hM)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ,M,hδ,(norm_nonneg _).trans_lt hM, fun B hB ↦ ?_⟩
  have hball : B ∈ ball A δ := by
    rw [mem_ball,dist_eq_norm,Matrix.norm_lt_iff hδ]
    exact hB
  obtain ⟨hn,hb⟩ := hd hball
  exact ⟨hn,fun i j ↦ ((Matrix.norm_entry_le_entrywise_sup_norm B⁻¹ (i := i) (j := j))).trans hb.le⟩

/-- The coefficient vector cancels the prescribed moments after multiplying
the correction by `1-H`. All its entries have a bound independent of `H`. -/
theorem bounded_moment_correction (R : ℕ) (v : Fin R → ℝ) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ H : ℝ → ℝ, Continuous H → HasCompactSupport H →
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) → volume.real (tsupport H) < δ →
      ∃ c : Fin R → ℝ, (∀ i, |c i| ≤ D) ∧ ∀ j : Fin R,
        ∑ i : Fin R, c i * ∫ x, momentBasis ((i:ℕ)+j) x*(1-H x) = v j := by
  obtain ⟨δ,M,hδ,hM,hnear⟩ := inverse_near _ (gram_nonsingular R)
  refine ⟨δ,∑ i, M*|v i|,hδ,Finset.sum_nonneg (fun i _ ↦ mul_nonneg hM.le (abs_nonneg _)),fun H hH hk hh hm ↦ ?_⟩
  have hd (j i : Fin R) : |gram R H j i-gram R 0 j i| < δ := by
    let f := momentBasis ((i:ℕ)+j)
    have hi := gram_integrable ((i:ℕ)+j)
    have hii : Integrable (fun x ↦ f x*H x) :=
      ((momentBasis_smooth _).continuous.mul hH).integrable_of_hasCompactSupport (momentBasis_compact _).mul_right
    have he : gram R H j i - gram R 0 j i = -(∫ x in tsupport H, f x*H x) := by
      have heq : (fun x ↦ f x*(1-H x)) = (fun x ↦ f x-f x*H x) := funext fun x ↦ by ring
      simp only [gram,Pi.zero_apply,sub_zero,mul_one]
      change (∫ x, f x*(1-H x))-(∫ x, f x) = _
      rw [heq,integral_sub hi hii,setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx,mul_zero])]
      ring
    rw [he,abs_neg,← Real.norm_eq_abs]
    exact (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (C := 1) (fun x _ ↦ by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh x).1]
      exact (mul_le_mul (momentBasis_bound _ _) (hh x).2 (hh x).1 zero_le_one).trans_eq (one_mul _))).trans_lt (by simpa using hm)
  obtain ⟨hn,hb⟩ := hnear _ hd
  let B := gram R H
  let c := B⁻¹ *ᵥ v
  have hsolve : B *ᵥ c = v := by
    dsimp [c]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  refine ⟨c,fun i ↦ ?_,fun j ↦ ?_⟩
  · change |∑ j, B⁻¹ i j*v j| ≤ ∑ j, M*|v j|
    exact (Finset.abs_sum_le_sum_abs (fun j ↦ B⁻¹ i j*v j) Finset.univ).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _))
  · simpa only [B,gram,Matrix.mulVec,dotProduct,mul_comm] using congrFun hsolve j

end ShallowSobolev
