module

public import ShallowSobolev.MixedGridEnergy
public import ShallowSobolev.TiltedSpectrum

/-! # The shifted Fourier transform of the lifted grid profile -/

@[expose] public noncomputable section

open MeasureTheory Set Finset FourierTransform UnitAddTorus
open scoped SchwartzMap Real InnerProductSpace

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

theorem tensor_shear_coefficient {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ)
    (hs : ∀ i∈S, tsupport (f i) ⊆ physicalCube h 1)
    (hg : ∀ i, Continuous (g i)) (hp : ∀ i, Function.Periodic (g i) 1) (ζ : Space h) (v : Fin (h+1) → ℤ) :
    let F := fun x ↦ tensorProfile S f g (fromTorus 1 (angularPart x)) (tiltOffset ζ x)
    let a := fun j : Fin h ↦ v j.castSucc
    let m := v (Fin.last h)
    mFourierCoeff F v=𝓕 (tensorProjection S f g m) (latticePoint 1 a-(m:ℝ) • ζ) := by
  let a := fun j : Fin h ↦ v j.castSucc
  let m := v (Fin.last h)
  let B (i : ι) : C(UnitAddCircle,ℂ) := ⟨(hp i).lift,continuous_coinduced_dom.mpr (hg i)⟩
  let t (x : UnitAddTorus (Fin (h+1))) := fromTorus 1 (angularPart x)
  let y := tiltOffset ζ
  let P (i : ι) (x : UnitAddTorus (Fin (h+1))) := f i (t x)*g i (y x)
  have hθ : Measurable (angularPart (h := h)) := (continuous_pi (fun j : Fin h ↦ continuous_apply j.castSucc)).measurable
  have ht : Measurable t := (measurable_fromTorus h 1).comp hθ
  have hc : Measurable centeredPosition := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-(1/2:ℝ))).measurable
  have hy : Measurable y := by
    change Measurable (fun x : UnitAddTorus (Fin (h+1)) ↦ centeredPosition (x (Fin.last h))+⟪ζ,t x⟫_ℝ)
    exact (hc.comp (measurable_pi_apply (Fin.last h))).add ((show Continuous (fun z : Space h ↦ ⟪ζ,z⟫_ℝ) from continuous_const.inner continuous_id).measurable.comp ht)
  have hind (i : ι) : Integrable (fun z ↦ mFourier (-v) z*P i z) (torusMeasure (h+1)) := by
    let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
    apply (integrable_const (μ := torusMeasure (h+1)) (SchwartzMap.seminorm ℝ 0 0 (f i)*‖B i‖)).mono'
      ((mFourier (-v)).continuous.measurable.mul (((f i).continuous.measurable.comp ht).mul ((hg i).measurable.comp hy))).aestronglyMeasurable
    apply Filter.Eventually.of_forall; intro z
    change ‖mFourier (-v) z*(f i (t z)*g i (y z))‖≤_
    simp only [norm_mul,show ‖mFourier (-v) z‖=1 by simp [mFourier,fourier_apply,norm_prod],one_mul]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ (f i) _) ((B i).norm_coe_le_norm (y z)) (norm_nonneg _) (by positivity)
  have hP (i : ι) : P i=cellPacket (f i) (B i) 0 0 0 ζ := by
    funext x
    have h := congrArg (B i) (show ((y x:ℝ):UnitAddCircle)=x (Fin.last h)+((⟪ζ,t x⟫_ℝ:ℝ):UnitAddCircle) by
      simp only [y,tiltOffset,t,AddCircle.coe_add,show ((centeredPosition (x (Fin.last h)):ℝ):UnitAddCircle)=x (Fin.last h) from AddCircle.coe_equivIoc])
    change f i (t x)*B i ((y x:ℝ):UnitAddCircle)=_
    simp only [h,cellPacket,mFourier_zero,fourier_zero,ContinuousMap.one_apply,one_mul,mul_one,t]
  have he (i : ι) : fourierCoeff (B i) m=fourierCoeffOn (show (0:ℝ)<1 by norm_num) (g i) m := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0,fourierCoeffOn_eq_integral]
    simp only [zero_add,sub_zero,div_one,one_smul,smul_eq_mul]
    apply intervalIntegral.integral_congr; intro y _
    simp only [fourier_coe_apply,sub_zero,Complex.ofReal_one,div_one]; rfl
  have hsingle (i : ι) (hi : i∈S) : mFourierCoeff (P i) v=fourierCoeffOn (show (0:ℝ)<1 by norm_num) (g i) m*𝓕 (f i) (latticePoint 1 a-(m:ℝ) • ζ) := by
    rw [hP]
    simpa only [sub_zero,he i,a,m] using cellPacket_coefficient (f i) (hs i hi) (B i) 0 0 0 ζ v
  have hsum : mFourierCoeff (fun x ↦ ∑ i∈S, P i x) v=∑ i∈S, mFourierCoeff (P i) v := by
    simp only [mFourierCoeff,smul_eq_mul,Finset.mul_sum]; exact integral_finsetSum S (fun i _ ↦ hind i)
  change mFourierCoeff (fun x ↦ ∑ i∈S, P i x) v=_
  rw [hsum,tensorProjection,FourierTransform.fourier_sum]
  simp only [_root_.sum_apply,FourierTransform.fourier_smul,_root_.smul_apply,smul_eq_mul]
  exact sum_congr rfl hsingle

theorem tensorProjection_support {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ)
    {D : Set (Space h)} (hD : IsClosed D) (hs : ∀ i∈S, tsupport (f i) ⊆ D) (m : ℤ) :
    tsupport (tensorProjection S f g m) ⊆ D := by
  apply closure_minimal _ hD
  intro x hx; by_contra h
  apply hx
  simp only [tensorProjection,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact sum_eq_zero (fun i hi ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hc ↦ h (hs i hi hc)),mul_zero])

theorem sampled_tensor_energy {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ)
    (hs : ∀ i∈S, tsupport (f i) ⊆ tsupport (chartCutoff h)) (hg : ∀ i, Continuous (g i)) (hp : ∀ i, Function.Periodic (g i) 1)
    (ζ : Space h) (p l : ℕ) {K : ℝ} (hK : 0<K) (M : Finset ℤ) (T : Finset (Fin h → ℤ)) :
    let U := fun x ↦ tensorProfile S f g (fromTorus 1 (angularPart x)) (tiltOffset ζ x)
    (∑ m∈M,(1+|(m:ℝ)|)^(2*p)*∑ a∈T, tiltWeight l K (latticePoint 1 a) m ζ*
      ‖mFourierCoeff U (Fin.snoc (α := fun _ ↦ ℤ) a m)‖^2) ≤
    ∑ m∈M,(1+|(m:ℝ)|)^(2*p)*angularDerivativeEnergy K l (tensorProjection S f g m) := by
  apply sum_le_sum; intro m _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have H := shifted_chart_weighted hK l (tensorProjection S f g m)
    ((tensorProjection_support S f g (isClosed_tsupport _) hs m).trans (chartCutoff_cube h)) ((m:ℝ) • ζ) T
  apply le_trans (le_of_eq ?_) H
  apply sum_congr rfl; intro a _
  rw [tensor_shear_coefficient S f g (fun i hi ↦ (hs i hi).trans (chartCutoff_cube h)) hg hp]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,tiltWeight]

end ShallowSobolev
