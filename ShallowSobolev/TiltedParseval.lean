module

public import ShallowSobolev.TiltedEstimate
public import ShallowSobolev.DyadicProjection
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Shifted Parseval on the angular chart

Modulation shifts the angular Fourier lattice without changing its Bessel
bound. Applying this identity to angular derivatives accounts for the
polynomial frequency weight occurring in the slope average.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter FourierTransform Finset UnitAddTorus Real LineDeriv
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

theorem chart_integral {h : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space h → E) (hf : Continuous f) (hs : ∀ x ∉ physicalCube h 1, f x=0) :
    (∫ t, f (fromTorus 1 t)) = ∫ x, f x := by
  rw [← integral_map (measurable_fromTorus h 1).aemeasurable hf.aestronglyMeasurable,
    fromTorus_map (by norm_num : 0<(1:ℝ))]
  simp only [one_pow,inv_one,ENNReal.ofReal_one,one_smul]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hs

private theorem chart_memLp {h : ℕ} {g : Space h → ℂ} (hg : Continuous g) (hk : HasCompactSupport g) :
    MemLp (fun t ↦ g (fromTorus 1 t)) 2 volume := by
  apply (memLp_map_measure_iff hg.aestronglyMeasurable (measurable_fromTorus h 1).aemeasurable).mp
  rw [fromTorus_map (by norm_num : 0<(1:ℝ))]
  simpa only [one_pow,inv_one,ENNReal.ofReal_one,one_smul] using
    (hg.memLp_of_hasCompactSupport (μ := volume) (p := 2) hk).restrict (physicalCube h 1)

theorem wave_continuous {h : ℕ} (u : Space h) : Continuous (spatialWave u) := by
  unfold spatialWave; fun_prop

theorem wave_shift {h : ℕ} (a v x : Space h) :
    conj (spatialWave a x)*spatialWave v x = Complex.exp (((-2*π*⟪x,a-v⟫_ℝ:ℝ):ℂ)*Complex.I) := by
  unfold spatialWave
  rw [← Complex.exp_conj,← Complex.exp_add,inner_sub_right]
  congr 1; push_cast; simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]; ring

set_option maxHeartbeats 650000 in
/-- Bessel's inequality on every translate of the angular frequency lattice,
with constant one and the original spatial energy. -/
theorem shifted_chart_bessel {h : ℕ} (f : 𝓢(Space h,ℂ)) (hs : tsupport f ⊆ physicalCube h 1)
    (v : Space h) (S : Finset (Fin h → ℤ)) :
    ∑ a ∈ S, ‖𝓕 f (latticePoint 1 a-v)‖^2 ≤ ∫ x, ‖f x‖^2 := by
  let g (x : Space h) := spatialWave v x*f x
  have hg : Continuous g := (wave_continuous _).mul f.continuous
  have hfc : HasCompactSupport (f : Space h → ℂ) := by
    have hb (x : Space h) (hx : x ∈ physicalCube h 1) : ‖x‖ ≤ h+1 := by
      have he := EuclideanSpace.real_norm_sq_eq x
      have hle : ∑ i, (x i)^2 ≤ ∑ _ : Fin h, (1:ℝ) := by
        apply Finset.sum_le_sum; intro i _
        have hi := hx i
        change -(1/2:ℝ) < x i ∧ x i ≤ 1/2 at hi
        nlinarith [mul_nonneg (show 0 ≤ 1-x i by linarith [hi.2]) (show 0 ≤ 1+x i by linarith [hi.1])]
      simp at hle; nlinarith [sq_nonneg (h:ℝ),norm_nonneg x]
    exact (isCompact_closedBall (0 : Space h) (h+1)).of_isClosed_subset (isClosed_tsupport _) fun x hx ↦
      mem_closedBall_zero_iff.mpr (hb _ (hs hx))
  have hgk : HasCompactSupport g := hfc.mul_left
  have hmc := chart_memLp hg hgk
  let U := hmc.toLp _
  have hzero (x : Space h) (hx : x ∉ physicalCube h 1) : f x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
  have hcoeff (a : Fin h → ℤ) : mFourierCoeff U a = 𝓕 f (latticePoint 1 a-v) := by
    let a' := latticePoint 1 a
    calc
      _ = ∫ t, conj (spatialWave a' (fromTorus 1 t))*g (fromTorus 1 t) := by
        apply integral_congr_ae
        filter_upwards [hmc.coeFn_toLp] with t ht
        have he : U t = g (fromTorus 1 t) := ht
        have hw : mFourier a t = spatialWave a' (fromTorus 1 t) := by
          simpa only [toTorus_fromTorus (by norm_num : 0<(1:ℝ))] using mFourier_toTorus 1 a (fromTorus 1 t)
        simp only [mFourier_neg,smul_eq_mul,he,hw]
      _ = ∫ x, conj (spatialWave a' x)*g x := chart_integral _
        ((continuous_star.comp (wave_continuous a')).mul hg) (fun x hx ↦ by simp [g,hzero x hx])
      _ = _ := by
        rw [SchwartzMap.fourier_coe,Real.fourier_eq']
        apply integral_congr_ae
        exact .of_forall fun x ↦ by dsimp only [g]; rw [← mul_assoc,wave_shift,smul_eq_mul]
  have hnorm : ‖U‖^2 = ∫ x, ‖f x‖^2 := by
    calc
      _ = ∫ t, ‖U t‖^2 := by simp only [← real_inner_self_eq_norm_sq, ← MeasureTheory.L2.inner_def]
      _ = ∫ t, ‖f (fromTorus 1 t)‖^2 := by
        apply integral_congr_ae
        filter_upwards [hmc.coeFn_toLp] with t ht
        change ‖hmc.toLp _ t‖^2 = _
        rw [ht]; change ‖spatialWave v _*f _‖^2 = _
        rw [norm_mul,show ‖spatialWave v (fromTorus 1 t)‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
      _ = _ := chart_integral _ (f.continuous.norm.pow 2) (fun x hx ↦ by simp [hzero x hx])
  simp_rw [← hcoeff]
  exact ((periodic_parseval U).summable.sum_le_tsum S (fun a _ ↦ sq_nonneg _)).trans_eq
    ((periodic_parseval U).tsum_eq.trans hnorm)

def angularDerivative {h : ℕ} (i : Fin h) (f : 𝓢(Space h,ℂ)) : 𝓢(Space h,ℂ) :=
  ∂_{(EuclideanSpace.single i (1:ℝ))} f

private theorem angular_derivative_multiplier {h : ℕ} (i : Fin h) (f : 𝓢(Space h,ℂ)) (x : Space h) :
    ‖𝓕 (angularDerivative i f) x‖^2=(2*π)^2*(x i)^2*‖𝓕 f x‖^2 := by
  let e := EuclideanSpace.single i (1:ℝ)
  have ht : (fun u : Space h ↦ ⟪u,e⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  rw [angularDerivative,SchwartzMap.fourier_lineDerivOp_eq]
  change ‖(2*(π:ℂ)*Complex.I) • ((SchwartzMap.smulLeftCLM ℂ (fun u : Space h ↦ ⟪u,e⟫_ℝ) (𝓕 f)) x)‖^2=_
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul,norm_smul]
  simp [e,EuclideanSpace.inner_single_right,Real.norm_eq_abs,abs_of_pos pi_pos,mul_pow,mul_assoc]

/-- The sum of the squared angular derivative energies, with one factor
`(2πK)⁻²` for every derivative. The recursion includes the multiplicities
in the expansion of the Fourier weight. -/
def angularDerivativeEnergy {h : ℕ} (K : ℝ) : ℕ → 𝓢(Space h,ℂ) → ℝ
  | 0, f => ∫ x, ‖f x‖^2
  | l+1, f => angularDerivativeEnergy K l f+((2*π*K)^2)⁻¹*
      ∑ i : Fin h, angularDerivativeEnergy K l (angularDerivative i f)

/-- The weighted shifted lattice sum is controlled by angular derivatives on
the original chart. The shift is arbitrary and the constant is one. -/
theorem shifted_chart_weighted {h : ℕ} {K : ℝ} (hK : 0<K) (l : ℕ) (f : 𝓢(Space h,ℂ))
    (hs : tsupport f ⊆ physicalCube h 1) (v : Space h) (S : Finset (Fin h → ℤ)) :
    ∑ a ∈ S, (1+(‖latticePoint 1 a-v‖/K)^2)^l * ‖𝓕 f (latticePoint 1 a-v)‖^2 ≤ angularDerivativeEnergy K l f := by
  induction l generalizing f with
  | zero => simpa [angularDerivativeEnergy] using shifted_chart_bessel f hs v S
  | succ l ih =>
    let x (a : Fin h → ℤ) := latticePoint 1 a-v
    let W (a : Fin h → ℤ) := (1+(‖x a‖/K)^2)^l
    let B := ((2*π*K)^2)⁻¹
    let F (g : 𝓢(Space h,ℂ)) (a : Fin h → ℤ) := W a*‖𝓕 g (x a)‖^2
    have decomp (a : Fin h → ℤ) : (1+(‖x a‖/K)^2)^(l+1)*‖𝓕 f (x a)‖^2 =
        F f a+B*∑ i : Fin h, F (angularDerivative i f) a := by
      simp only [F,angular_derivative_multiplier]
      rw [show (∑ i : Fin h, W a*((2*π)^2*(x a i)^2*‖𝓕 f (x a)‖^2)) =
        (W a*(2*π)^2*‖𝓕 f (x a)‖^2)*(∑ i, (x a i)^2) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring,
        ← EuclideanSpace.real_norm_sq_eq]
      rw [pow_succ]; change W a * _ * _ = _
      dsimp only [B]; field_simp [hK.ne',pi_ne_zero]
    change (∑ a ∈ S, (1+(‖x a‖/K)^2)^(l+1)*‖𝓕 f (x a)‖^2) ≤ _
    simp_rw [decomp]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm,angularDerivativeEnergy]
    exact add_le_add (ih f hs) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦
      ih _ ((SchwartzMap.tsupport_lineDerivOp_subset _ f).trans hs))) (by dsimp [B]; positivity))

end ShallowSobolev
