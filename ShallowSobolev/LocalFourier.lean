module

public import ShallowSobolev.OffsetInterpolation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Fourier coefficients of the local interpolant

Subtracting the Taylor polynomial of the character uses each vanishing
moment once. Translation and dilation then give the bound in physical
coordinates, uniformly in the center, the node count, and the interval size.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Finset
open scoped ContDiff

namespace ShallowSobolev

def offsetCharacter (ξ x : ℝ) : ℂ := Complex.exp (((ξ*x:ℝ):ℂ)*Complex.I)

def offsetCoefficient (f : ℝ → ℝ) (ξ : ℝ) : ℂ := ∫ x, offsetCharacter ξ x*(f x:ℂ)

private theorem norm_offsetCharacter (ξ x : ℝ) : ‖offsetCharacter ξ x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem bound_on_unit_interval (F : ℝ → ℂ) {K : ℝ}
    (hs : ∀ x ∉ Icc (-1:ℝ) 1, F x=0) (hb : ∀ x ∈ Icc (-1:ℝ) 1, ‖F x‖ ≤ K) :
    ‖∫ x, F x‖ ≤ 2*K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hb).trans_eq ?_
  simp [Real.volume_real_Icc]; ring

private theorem coefficient_of_zero_moments {R : ℕ} {f : ℝ → ℝ} {D : ℝ}
    (hf : Continuous f) (hs : tsupport f ⊆ Ioo (-1:ℝ) 1) (hD : ∀ x, |f x| ≤ D)
    (hm : ∀ j < R, (∫ x, x^j*f x)=0) (ξ : ℝ) :
    ‖offsetCoefficient f ξ‖ ≤ (2*Real.exp 1*D)*min 1 (|ξ|^R) := by
  have hk : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)
  have hzero (x : ℝ) (hx : x ∉ Icc (-1:ℝ) 1) : f x=0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (Ioo_subset_Icc_self (hs h))
  have hpos : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hlarge : ‖offsetCoefficient f ξ‖ ≤ 2*D := by
    apply bound_on_unit_interval
    · intro x hx; simp [hzero x hx]
    · intro x _; simpa only [norm_mul,norm_offsetCharacter,one_mul,Complex.norm_real,Real.norm_eq_abs] using hD x
  have ha : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  by_cases hz : 1 ≤ |ξ|
  · rw [min_eq_left (one_le_pow₀ hz),mul_one]
    exact hlarge.trans (by nlinarith [mul_le_mul_of_nonneg_right ha hpos])
  · have hw : |ξ| ≤ 1 := le_of_not_ge hz
    rw [min_eq_right (pow_le_one₀ (abs_nonneg _) hw)]
    let z (x : ℝ) : ℂ := ((ξ*x:ℝ):ℂ)*Complex.I
    let T (x : ℝ) := ∑ j ∈ range R, (z x)^j/(j.factorial:ℂ)
    let F (x : ℝ) := (Complex.exp (z x)-T x)*(f x:ℂ)
    have hf' : HasCompactSupport (fun x ↦ (f x:ℂ)) := hk.comp_left (g := Complex.ofReal) rfl
    have hc : Continuous (fun x ↦ (f x:ℂ)) := Complex.continuous_ofReal.comp hf
    have ht : Continuous T := by dsimp [T,z]; fun_prop
    have hT : (∫ x, T x*(f x:ℂ)) = 0 := by
      let c (j : ℕ) := ((ξ:ℂ)*Complex.I)^j/(j.factorial:ℂ)
      have hfun (x : ℝ) : T x*(f x:ℂ) = ∑ j ∈ range R, c j*((x^j*f x:ℝ):ℂ) := by
        dsimp [T]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl
        intro j _; dsimp [z,c]
        push_cast
        rw [show (ξ:ℂ)*x*Complex.I=(ξ*Complex.I)*(x:ℂ) by ring,mul_pow]; ring
      simp_rw [hfun]
      have hi (j : ℕ) : Integrable (fun x ↦ ((x^j*f x:ℝ):ℂ)) :=
        (Complex.continuous_ofReal.comp ((continuous_id.pow j).mul hf)).integrable_of_hasCompactSupport
          (hk.mul_left.comp_left (g := Complex.ofReal) rfl)
      rw [integral_finsetSum _ (fun j _ ↦ (hi j).const_mul (c j))]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [integral_const_mul,integral_complex_ofReal,hm j (mem_range.mp hj)]; simp
    have he : offsetCoefficient f ξ = ∫ x, F x := by
      have hF : F = (fun x ↦ offsetCharacter ξ x*(f x:ℂ)-T x*(f x:ℂ)) := funext fun _ ↦ sub_mul ..
      have hi₁ : Integrable (fun x ↦ offsetCharacter ξ x*(f x:ℂ)) :=
        ((show Continuous (offsetCharacter ξ) by unfold offsetCharacter; fun_prop).mul hc).integrable_of_hasCompactSupport hf'.mul_left
      have hi₂ : Integrable (fun x ↦ T x*(f x:ℂ)) := (ht.mul hc).integrable_of_hasCompactSupport hf'.mul_left
      rw [hF]
      change _ = ∫ x, offsetCharacter ξ x*(f x:ℂ)-T x*(f x:ℂ)
      rw [integral_sub hi₁ hi₂,hT,sub_zero]
      rfl
    rw [he]
    refine (bound_on_unit_interval F (K := |ξ|^R*Real.exp 1*D) (fun x hx ↦ by simp [F,hzero x hx]) ?_).trans_eq (by ring)
    intro x hx
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    have hn : ‖z x‖ ≤ |ξ| := by
      simpa [z,norm_mul,abs_mul] using mul_le_of_le_one_right (abs_nonneg ξ) hx'
    have hrem := Complex.norm_exp_sub_sum_le_norm_mul_exp (z x) R
    have hb := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn R) (Real.exp_le_exp.mpr (hn.trans hw))
      (Real.exp_pos _).le (pow_nonneg (abs_nonneg _) _)
    exact (norm_mul _ _).le.trans (mul_le_mul (hrem.trans hb) (by simpa using hD x) (norm_nonneg _)
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le))

private theorem offset_rescale_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {V : ℝ} (hV : 0 < V) (y : ℝ) :
    (∫ x, f (V*(x-y))) = V⁻¹ • ∫ x, f x := by
  calc
    _ = ∫ t, f (V*t) := integral_sub_right_eq_self (fun t ↦ f (V*t)) y
    _ = _ := by rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hV)]

/-- The rescaled offset lemma, including its low-frequency Fourier estimate.
It applies at every real frequency, including the discrete frequencies of
the periodization. -/
theorem local_offset_interpolation (R : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ Ioo (-1:ℝ) 1) :
    ∃ (A : ℕ → ℝ) (K : ℝ), ∀ (V y : ℝ) (N : ℕ) (Y : Fin N → ℝ), 0 < V → 1 ≤ N →
      ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧ tsupport C ⊆ (fun x ↦ V*(x-y)) ⁻¹' Ioo (-1:ℝ) 1 ∧
        (∀ i, C (Y i)=η (V*(Y i-y))) ∧ (∀ j < R, (∫ x, (x-y)^j*C x)=0) ∧
        (∀ b x, |iteratedDeriv b C x| ≤ A b*(V*N)^b) ∧
        ∀ ξ, ‖offsetCoefficient C ξ‖ ≤ (K/V)*min 1 ((|ξ|/V)^R) := by
  obtain ⟨A,hA⟩ := offset_moment_interpolation R hη hηs
  refine ⟨A,2*Real.exp 1*A 0,fun V y N Y hV hN ↦ ?_⟩
  obtain ⟨g,hg,hs,hy,hm,hd⟩ := hA N (fun i ↦ V*(Y i-y)) hN
  let C (x : ℝ) := g (V*(x-y))
  have hc : Continuous (fun x : ℝ ↦ V*(x-y)) := continuous_const.mul (continuous_id.sub continuous_const)
  refine ⟨C,hg.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)),?_,hy,?_,?_,?_⟩
  · apply (closure_minimal (t := (fun x ↦ V*(x-y)) ⁻¹' tsupport g) ?_ ((isClosed_tsupport g).preimage hc)).trans
    · exact preimage_mono hs
    · exact fun _ hx ↦ subset_tsupport _ hx
  · intro j hj
    have he (x : ℝ) : (x-y)^j*C x = (V⁻¹^j)*((V*(x-y))^j*g (V*(x-y))) := by
      dsimp only [C]; rw [mul_pow,inv_pow]; field_simp
    simp_rw [he]
    rw [integral_const_mul,offset_rescale_integral (fun t ↦ t^j*g t) hV y,hm j hj,smul_zero,mul_zero]
  · intro b x
    have he : C = fun t ↦ (fun u ↦ g (V*u)) (t-y) := rfl
    rw [he,iteratedDeriv_comp_sub_const (f := fun u ↦ g (V*u)) (n := b),iteratedDeriv_comp_const_mul (hg.of_le (by simp)) V,
      abs_mul,abs_of_pos (pow_pos hV _),mul_pow]
    exact (mul_le_mul_of_nonneg_left (hd b _) (pow_nonneg hV.le b)).trans_eq (by ring)
  · intro ξ
    let G (t : ℝ) := offsetCharacter (ξ/V) t*(g t:ℂ)
    have he (x : ℝ) : offsetCharacter ξ x*(C x:ℂ)=offsetCharacter ξ y*G (V*(x-y)) := by
      have heq : ξ*x=ξ*y+(ξ/V)*(V*(x-y)) := by field_simp; ring
      simp only [C,G,offsetCharacter,heq,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
    unfold offsetCoefficient
    simp_rw [he]
    rw [integral_const_mul,offset_rescale_integral G hV y,norm_mul,norm_offsetCharacter,one_mul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hV)]
    have bound := coefficient_of_zero_moments hg.continuous hs (fun x ↦ by simpa using hd 0 x) hm (ξ/V)
    rw [abs_div,abs_of_pos hV] at bound
    exact (mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hV.le)).trans_eq (by ring)

end ShallowSobolev
