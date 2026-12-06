module

public import ShallowSobolev.OffsetEnergy
public import ShallowSobolev.ChartDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The mixed angular and offset energy of a finite separated profile

After expanding the finite mask polynomial, the lifted test is a finite
sum of products of a Schwartz angular function and a smooth periodic
offset function. The offset Fourier projection therefore commutes with
every angular derivative. Parseval can be applied after summing all
the functions in a cell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset FourierTransform
open scoped SchwartzMap ContDiff Real InnerProductSpace

namespace ShallowSobolev

def tensorProfile {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (x : Space h) (y : ℝ) : ℂ := ∑ i ∈ S, f i x*b i y

def tensorProjection {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (m : ℤ) : 𝓢(Space h,ℂ) := ∑ i ∈ S, fourierCoeffOn (show (0:ℝ)<1 by norm_num) (b i) m • f i

theorem tensorProjection_value {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (hb : ∀ i ∈ S, Continuous (b i)) (m : ℤ) (x : Space h) :
    tensorProjection S f b m x = fourierCoeffOn (show (0:ℝ)<1 by norm_num) (tensorProfile S f b x) m := by
  rw [fourierCoeffOn_eq_integral]
  simp only [tensorProjection,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,tensorProfile,
    sub_zero,div_one,one_smul,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl; intro i _
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero,div_one,one_smul,smul_eq_mul]
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr; intro y _; ring
  · intro i hi
    exact (((fourier (-m)).continuous.comp continuous_quotient_mk').mul (continuous_const.mul (hb i hi))).intervalIntegrable 0 1

theorem tensorProjection_angular {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (m : ℤ) (i : Fin h) :
    angularDerivative i (tensorProjection S f b m)=tensorProjection S (fun j ↦ angularDerivative i (f j)) b m := by
  let D := LineDeriv.lineDerivOpCLM ℂ 𝓢(Space h,ℂ) (EuclideanSpace.single i (1:ℝ))
  change D (∑ j ∈ S, _ • f j)=∑ j ∈ S, _ • D (f j)
  rw [map_sum]; apply sum_congr rfl; intro j _; rw [map_smul]

theorem tensorProfile_offset_deriv {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (hb : ∀ i ∈ S, ContDiff ℝ ∞ (b i)) (p : ℕ) (x : Space h) (y : ℝ) :
    iteratedDeriv p (tensorProfile S f b x) y=tensorProfile S f (fun i ↦ iteratedDeriv p (b i)) x y := by
  unfold tensorProfile
  rw [iteratedDeriv_fun_sum (fun i hi ↦ ((contDiff_const.mul (hb i hi)).of_le (by simp)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

theorem tensor_slice_integrable {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (hb : ∀ i ∈ S, Continuous (b i)) {D : Set (Space h)} (hD : IsCompact D)
    (hs : ∀ i ∈ S, tsupport (f i) ⊆ D) :
    Integrable (fun x ↦ ∫ y in (0:ℝ)..1, ‖tensorProfile S f b x y‖^2) := by
  have hc : Continuous (fun z : Space h × ℝ ↦ tensorProfile S f b z.1 z.2) :=
    continuous_finsetSum _ (fun i hi ↦ ((f i).continuous.comp continuous_fst).mul ((hb i hi).comp continuous_snd))
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc.norm.pow 2) 0 1).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' hD hD.isClosed
  intro x hx
  have he (i : ι) (hi : i∈S) : f i x=0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hs i hi ht))
  have hzero (y : ℝ) : tensorProfile S f b x y=0 := sum_eq_zero fun i hi ↦ by rw [he i hi,zero_mul]
  simp only [hzero,norm_zero,zero_pow (by decide : 2≠0),intervalIntegral.integral_zero]

def offsetPhysicalEnergy {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ) (p : ℕ) : ℝ :=
  ∫ x, (∫ y in (0:ℝ)..1, ‖tensorProfile S f b x y‖^2)+
    (∫ y in (0:ℝ)..1, ‖tensorProfile S f (fun i ↦ iteratedDeriv p (b i)) x y‖^2)

def mixedPhysicalEnergy {ι : Type*} {h : ℕ} (S : Finset ι) (K : ℝ) (b : ι → ℝ → ℂ) (p : ℕ) :
    ℕ → (ι → 𝓢(Space h,ℂ)) → ℝ
  | 0, f => offsetPhysicalEnergy S f b p
  | l+1, f => mixedPhysicalEnergy S K b p l f+((2*Real.pi*K)^2)⁻¹*
      ∑ i : Fin h, mixedPhysicalEnergy S K b p l (fun j ↦ angularDerivative i (f j))

set_option maxHeartbeats 700000 in
theorem tensor_mixed_energy {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (b : ι → ℝ → ℂ)
    (hb : ∀ i ∈ S, ContDiff ℝ ∞ (b i)) (hp : ∀ i ∈ S, Function.Periodic (b i) 1)
    {D : Set (Space h)} (hD : IsCompact D) (hs : ∀ i ∈ S, tsupport (f i) ⊆ D)
    (K : ℝ) (p l : ℕ) (M : Finset ℤ) :
    (∑ m ∈ M, (1+|(m:ℝ)|)^(2*p)*angularDerivativeEnergy K l (tensorProjection S f b m)) ≤
      mixedPhysicalEnergy S K b p l f := by
  let w (m : ℤ) := (1+|(m:ℝ)|)^(2*p)
  have hw (m : ℤ) : 0≤w m := by dsimp [w]; positivity
  induction l generalizing f with
  | zero =>
    let P := tensorProjection S f b
    have hin (m : ℤ) : Integrable (fun x ↦ w m*‖P m x‖^2) :=
      ((memLp_two_iff_integrable_sq_norm (P m).continuous.aestronglyMeasurable).mp ((P m).memLp 2 volume)).const_mul (w m)
    change (∑ m ∈ M, w m*(∫ x, ‖P m x‖^2))≤offsetPhysicalEnergy S f b p
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum M (fun m _ ↦ hin m)]
    apply integral_mono (integrable_finsetSum _ (fun m _ ↦ hin m))
      ((tensor_slice_integrable S f b (fun i hi ↦ (hb i hi).continuous) hD hs).add
        (tensor_slice_integrable S f _ (fun i hi ↦ (hb i hi).continuous_iteratedDeriv p (by simp)) hD hs))
    intro x
    have hF : ContDiff ℝ ∞ (tensorProfile S f b x) := ContDiff.sum (fun i hi ↦ contDiff_const.mul (hb i hi))
    have hT : Function.Periodic (tensorProfile S f b x) 1 := by
      intro y; apply sum_congr rfl; intro i hi; rw [hp i hi y]
    have he (m : ℤ) := tensorProjection_value S f b (fun i hi ↦ (hb i hi).continuous) m x
    simpa only [P,w,he,Pi.add_apply,tensorProfile_offset_deriv S f b hb] using periodic_offset_energy hF hT p M
  | succ l ih =>
    let V := ((2*Real.pi*K)^2)⁻¹
    have H₀ := ih f hs
    have Hi (i : Fin h) := ih (fun j ↦ angularDerivative i (f j)) (fun j hj ↦ (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans (hs j hj))
    simp only [angularDerivativeEnergy,mixedPhysicalEnergy,tensorProjection_angular,mul_add,sum_add_distrib]
    apply add_le_add H₀
    simp_rw [mul_left_comm ((1+|(_ : ℝ)|)^(2*p)) ((2*Real.pi*K)^2)⁻¹,Finset.mul_sum]
    rw [sum_comm]
    apply sum_le_sum; intro i _
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Hi i) (by positivity)

end ShallowSobolev
