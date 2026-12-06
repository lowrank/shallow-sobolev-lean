module

public import ShallowSobolev.MomentCorrection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Interpolation with vanishing offset moments

On the reference interval, start with the given smooth window. Subtract a
linear combination of masked monomials times a fixed bump. The mask preserves
all the nodal values and the moment equations determine bounded coefficients.
The product rule retains the derivative cost of one inverse spacing per order.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Finset
open scoped Topology ContDiff

namespace ShallowSobolev

private structure DerivativeBound (f : ℝ → ℝ) (Q : ℝ) (A : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ b x, |iteratedDeriv b f x| ≤ A b*Q^b

private theorem fixed_derivatives {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ A : ℕ → ℝ, (∀ b, 0 ≤ A b) ∧ ∀ Q : ℝ, 1 ≤ Q → DerivativeBound f Q A := by
  choose A hA h using hk.exists_bound_iteratedFDeriv hf
  refine ⟨A,hA,fun Q hQ ↦ ⟨hf,fun b x ↦ ?_⟩⟩
  have ha := h b b le_rfl x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at ha
  exact ha.trans (le_mul_of_one_le_right (hA b) (one_le_pow₀ hQ))

private theorem DerivativeBound.sub {f g : ℝ → ℝ} {Q : ℝ} {A B : ℕ → ℝ}
    (hf : DerivativeBound f Q A) (hg : DerivativeBound g Q B) :
    DerivativeBound (fun x ↦ f x-g x) Q (fun b ↦ A b+B b) := by
  refine ⟨hf.smooth.sub hg.smooth,fun b x ↦ ?_⟩
  rw [iteratedDeriv_fun_sub (hf.smooth.of_le (by simp)).contDiffAt (hg.smooth.of_le (by simp)).contDiffAt,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.bound b x) (hg.bound b x))

private theorem DerivativeBound.mul {f g : ℝ → ℝ} {Q : ℝ} {A B : ℕ → ℝ}
    (hf : DerivativeBound f Q A) (hg : DerivativeBound g Q B) :
    DerivativeBound (fun x ↦ f x*g x) Q (fun b ↦ ∑ j ∈ range (b+1), b.choose j*A j*B (b-j)) := by
  refine ⟨hf.smooth.mul hg.smooth,fun b x ↦ ?_⟩
  rw [iteratedDeriv_fun_mul (hf.smooth.of_le (by simp)).contDiffAt (hg.smooth.of_le (by simp)).contDiffAt,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have he : j+(b-j)=b := by have := mem_range.mp hj; omega
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (b.choose j))]
  calc
    _ ≤ ((b.choose j : ℝ)*(A j*Q^j))*(B (b-j)*Q^(b-j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound _ _) (Nat.cast_nonneg _)) (hg.bound _ _)
        (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hf.bound j x)))
    _ = _ := by rw [show Q^b=Q^j*Q^(b-j) by rw [← pow_add,he]]; ring

private theorem DerivativeBound.const_mul {f : ℝ → ℝ} {Q c D : ℝ} {A : ℕ → ℝ}
    (hf : DerivativeBound f Q A) (hc : |c| ≤ D) :
    DerivativeBound (fun x ↦ c*f x) Q (fun b ↦ D*A b) := by
  refine ⟨contDiff_const.mul hf.smooth,fun b x ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field,abs_mul,mul_assoc]
  exact mul_le_mul hc (hf.bound _ _) (abs_nonneg _) ((abs_nonneg _).trans hc)

private theorem sum_derivatives {ι : Type*} [Fintype ι] {Q : ℝ} {f : ι → ℝ → ℝ} {A : ι → ℕ → ℝ}
    (H : ∀ i, DerivativeBound (f i) Q (A i)) :
    DerivativeBound (fun x ↦ ∑ i, f i x) Q (fun b ↦ ∑ i, A i b) := by
  refine ⟨ContDiff.sum fun i _ ↦ (H i).smooth,fun b x ↦ ?_⟩
  rw [iteratedDeriv_fun_sum (fun i _ ↦ ((H i).smooth.of_le (by simp)).contDiffAt),Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (H i).bound b x)

/-- The offset interpolation lemma on the reference interval. The derivative
constants are chosen before the number and location of the nodes. -/
theorem offset_moment_interpolation (R : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ Ioo (-1:ℝ) 1) :
    ∃ A : ℕ → ℝ, ∀ (N : ℕ) (Y : Fin N → ℝ), 1 ≤ N →
      ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧ tsupport C ⊆ Ioo (-1:ℝ) 1 ∧
        (∀ i, C (Y i) = η (Y i)) ∧ (∀ j < R, (∫ x, x^j*C x) = 0) ∧
        ∀ b x, |iteratedDeriv b C x| ≤ A b*(N:ℝ)^b := by
  classical
  let v (j : Fin R) := ∫ x, x^(j:ℕ)*η x
  obtain ⟨δ,D,hδ,_,hsolve⟩ := bounded_moment_correction R v
  obtain ⟨B,_,hmask⟩ := smooth_node_mask
  have hηc : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hηs.trans Ioo_subset_Icc_self)
  obtain ⟨E,_,hE⟩ := fixed_derivatives hη hηc
  choose U _ hU using fun i : Fin R ↦ fixed_derivatives (momentBasis_smooth (i:ℕ)) (momentBasis_compact _)
  let S (b : ℕ) := ∑ i : Fin R, D*U i b
  let M (b : ℕ) := 1+B b*(8/δ)^b
  let A (b : ℕ) := E b+ ∑ j ∈ range (b+1), (b.choose j:ℝ)*M j*S (b-j)
  refine ⟨A,fun N Y hN ↦ ?_⟩
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hN'
  let r := δ/(8*N)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨H,hH,hb,hY,hc,hsize,hd⟩ := hmask N Y r hr
  have hs : volume.real (tsupport H) < δ := hsize.trans_lt (by
    dsimp [r]; field_simp; nlinarith [mul_pos hn hδ])
  obtain ⟨c,hc',hm⟩ := hsolve H hH.continuous hc hb hs
  let P (x : ℝ) := ∑ i : Fin R, c i*momentBasis i x
  let C (x : ℝ) := η x - (1-H x)*P x
  have hP : DerivativeBound P N S :=
    sum_derivatives (fun i ↦ (hU i N hN').const_mul (hc' i))
  have hHd : DerivativeBound H N (fun b ↦ B b*(8/δ)^b) := ⟨hH,fun b x ↦ (hd b x).trans_eq (by
    rw [mul_assoc,← mul_pow]; congr 2; dsimp [r]; field_simp)⟩
  have h1 : DerivativeBound (fun _ ↦ (1:ℝ)) N (fun _ ↦ 1) := by
    refine ⟨contDiff_const,fun b x ↦ ?_⟩
    cases b with
    | zero => simp
    | succ b => simp [iteratedDeriv_const,pow_nonneg hn.le]
  have hC : DerivativeBound C N A := (hE N hN').sub ((h1.sub hHd).mul hP)
  refine ⟨C,hC.smooth,?_,fun i ↦ by simp [C,hY],?_,hC.bound⟩
  · let K := tsupport η ∪ closedBall 0 (1/2:ℝ)
    have hcl : IsClosed K := (isClosed_tsupport _).union isClosed_closedBall
    apply (closure_minimal (t := K) ?_ hcl).trans
    · refine union_subset hηs ?_
      intro x hx
      have hh : |x| ≤ 1/2 := by simpa [Real.dist_eq] using hx
      exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
    · intro x hx
      by_contra hh
      have hzero (i : Fin R) : momentBasis i x=0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hh (Or.inr (momentBasis_support _ h)))
      exact hx (by simp [C,P,hzero,image_eq_zero_of_notMem_tsupport (f := η) (fun h ↦ hh (Or.inl h))])
  · intro j hj
    let a : Fin R := ⟨j,hj⟩
    have hi : Integrable (fun x : ℝ ↦ x^j*η x) :=
      ((continuous_id.pow _).mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
    let g (i : Fin R) (x : ℝ) := momentBasis ((i:ℕ)+j) x*(1-H x)
    have hg (i : Fin R) : Integrable (g i) :=
      ((momentBasis_smooth _).continuous.mul (continuous_const.sub hH.continuous)).integrable_of_hasCompactSupport
        (momentBasis_compact _).mul_right
    calc
      _ = ∫ x, x^j*η x-∑ i : Fin R, c i*g i x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          dsimp only [C,P,g]
          rw [mul_sub,← mul_assoc,Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _; simp only [momentBasis,pow_add]; ring
      _ = v a - ∑ i : Fin R, c i*∫ x, g i x := by
        rw [integral_sub hi (integrable_finsetSum _ (fun i _ ↦ (hg i).const_mul _)),
          integral_finsetSum _ (fun i _ ↦ (hg i).const_mul _)]
        simp only [integral_const_mul,v,a]
      _ = 0 := sub_eq_zero.mpr (hm a).symm

end ShallowSobolev
