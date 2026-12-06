module

public import ShallowSobolev.TiltedAverage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Offset energy of a periodic profile

On the unit circle, every nonconstant Fourier mode has derivative
multiplier of modulus at least one plus the absolute frequency. Thus
only the constant mode needs the undifferentiated term in the bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped Real ContDiff

namespace ShallowSobolev

theorem periodic_iteratedDeriv {f : ℝ → ℂ} {T : ℝ} (hf : Function.Periodic f T) (b : ℕ) :
    Function.Periodic (iteratedDeriv b f) T := by
  have he : (fun x ↦ f (x+T))=f := funext hf
  intro x
  exact congrFun (show (fun u ↦ iteratedDeriv b f (u+T))=iteratedDeriv b f by rw [← iteratedDeriv_comp_add_const,he]) x

private theorem interval_bessel (f : ℝ → ℂ) (hf : Continuous f) (S : Finset ℤ) :
    (∑ m ∈ S, ‖fourierCoeffOn (show (0:ℝ)<1 by norm_num) f m‖^2) ≤ ∫ x in (0:ℝ)..1, ‖f x‖^2 := by
  have hL : MemLp f 2 (volume.restrict (Ioc 0 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    exact ((hf.norm.pow 2).continuousOn.integrableOn_compact (K := Set.Icc 0 1) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have H := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) hL
  simpa using (H.summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans_eq H.tsum_eq

theorem periodic_offset_multiplier {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hT : Function.Periodic f 1) (b : ℕ) {m : ℤ} (hm : m≠0) :
    fourierCoeffOn (show (0:ℝ)<1 by norm_num) (iteratedDeriv b f) m=
      (2*(Real.pi:ℂ)*Complex.I*(m:ℂ))^b*fourierCoeffOn (show (0:ℝ)<1 by norm_num) f m := by
  induction b with
  | zero => simp
  | succ b ih =>
    let g := iteratedDeriv b f
    have hg : Differentiable ℝ g := (hf.of_le (by simp) : ContDiff ℝ (b+1:ℕ) f).differentiable_iteratedDeriv' b
    have hg' : Continuous (deriv g) := iteratedDeriv_succ (n := b) (f := f) ▸ hf.continuous_iteratedDeriv (b+1) (by simp)
    have hper : g 1=g 0 := by simpa using periodic_iteratedDeriv hT b 0
    have H := fourierCoeffOn_of_hasDerivAt (by norm_num : (0:ℝ)<1) hm
      (fun x _ ↦ (hg x).hasDerivAt)
      (hg'.intervalIntegrable 0 1)
    have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    have hm' : (m:ℂ)≠0 := by exact_mod_cast hm
    rw [hper,sub_self,mul_zero] at H
    push_cast at H
    field_simp [hpi,hm',Complex.I_ne_zero] at H
    rw [iteratedDeriv_succ,pow_succ']
    change fourierCoeffOn _ (deriv g) m=_
    rw [mul_assoc (2*(Real.pi:ℂ)*Complex.I*(m:ℂ)),← ih]
    change fourierCoeffOn _ (deriv g) m=2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*fourierCoeffOn _ g m
    linear_combination -H

/-- A finite weighted Parseval estimate in the offset coordinate, for every
smooth periodic profile and every derivative order. -/
theorem periodic_offset_energy {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hT : Function.Periodic f 1)
    (b : ℕ) (S : Finset ℤ) :
    (∑ m ∈ S, (1+|(m:ℝ)|)^(2*b)*‖fourierCoeffOn (show (0:ℝ)<1 by norm_num) f m‖^2) ≤
      (∫ x in (0:ℝ)..1, ‖f x‖^2)+(∫ x in (0:ℝ)..1, ‖iteratedDeriv b f x‖^2) := by
  let g := iteratedDeriv b f
  have hg : Continuous g := hf.continuous_iteratedDeriv b (by simp)
  apply le_trans _ (add_le_add (interval_bessel f hf.continuous S) (interval_bessel g hg S))
  rw [← sum_add_distrib]
  apply sum_le_sum; intro m _
  by_cases hm : m=0
  · simp only [hm,Int.cast_zero,abs_zero,add_zero,one_pow,one_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
  · have hm1 : (1:ℝ)≤|(m:ℝ)| := by exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hm) : 1≤|m|)
    have hb : 1+|(m:ℝ)|≤2*Real.pi*|(m:ℝ)| := by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (abs_nonneg (m:ℝ))]
    have He := congrArg (fun z : ℂ ↦ ‖z‖^2) (periodic_offset_multiplier hf hT b hm)
    simp only [norm_mul,norm_pow,Complex.norm_I,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast,mul_pow,← pow_mul] at He
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    change _≤‖fourierCoeffOn _ (iteratedDeriv b f) m‖^2
    rw [He]
    convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb (2*b))
      (sq_nonneg ‖fourierCoeffOn (by norm_num : (0:ℝ)<1) f m‖) using 1; ring

end ShallowSobolev
