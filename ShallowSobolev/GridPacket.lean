module

public import ShallowSobolev.GridTest
public import ShallowSobolev.TiltedParseval

/-! # Fourier coefficients of a tilted cell

An angular chart window, a periodic offset kernel, and one character of the
heavy-cell polynomial give a product of two Fourier transforms. The angular
frequency is shifted by the difference between the output and carrier
frequencies, independently of the offset mode in the heavy-cell polynomial.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus FourierTransform
open scoped Real InnerProductSpace SchwartzMap ComplexConjugate

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

theorem mFourier_angleOffset {h : ℕ} (v : Fin (h+1) → ℤ) (θ : UnitAddTorus (Fin h)) (t : UnitAddCircle) :
    mFourier v (angleOffset θ t)=mFourier (fun i ↦ v i.castSucc) θ * fourier (v (Fin.last h)) t := by
  change (∏ i, fourier (v i) (angleOffset θ t i))=_
  rw [Fin.prod_univ_castSucc]
  simp only [angleOffset,Fin.insertNth_apply_same,← Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
  rfl

theorem angleOffset_embedding (h : ℕ) : MeasurableEmbedding
    (fun z : UnitAddTorus (Fin h) × UnitAddCircle ↦ angleOffset z.1 z.2) :=
  (MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) ↦ UnitAddCircle) (Fin.last h)).symm).measurableEmbedding

private theorem offset_packet_integral (q m l : ℤ) (s : UnitAddCircle) (B : UnitAddCircle → ℂ) :
    (∫ t : UnitAddCircle, fourier (-m) t*fourier q t*fourier l (t+s)*B (t+s) ∂AddCircle.haarAddCircle)=
      fourier (m-q) s*fourierCoeff B (m-q-l) := by
  rw [fourierCoeff,← integral_const_mul,← integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    (fun t : UnitAddCircle ↦ fourier (m-q) s*(fourier (-(m-q-l)) t • B t)) s]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
  simp only [fourier_point_add,smul_eq_mul]
  rw [show -(m-q-l) = -m+q+l by omega]
  simp only [fourier_add]
  have cancel : fourier (m-q) s*(fourier (-m) s*fourier q s)=1 := by
    rw [← fourier_add,← fourier_add,show m-q+(-m+q)=0 by omega,fourier_zero]
  linear_combination -(fourier (-m) t*fourier q t*fourier l t*fourier l s*B (t+s)) * cancel

private theorem angular_packet_integral {h : ℕ} (A : 𝓢(Space h,ℂ)) (hs : tsupport A ⊆ physicalCube h 1)
    (a a₀ : Fin h → ℤ) (r : ℤ) (ζ : Space h) :
    (∫ θ : UnitAddTorus (Fin h), (mFourier (-a) θ*mFourier a₀ θ)*
      A (fromTorus 1 θ)*fourier r ((⟪ζ,fromTorus 1 θ⟫_ℝ:ℝ):UnitAddCircle)) =
      𝓕 A (latticePoint 1 (a-a₀)-(r:ℝ) • ζ) := by
  let v := latticePoint 1 (a-a₀)
  let w := (r:ℝ) • ζ
  let g (x : Space h) := conj (spatialWave v x)*A x*spatialWave w x
  have hg : Continuous g := ((continuous_star.comp (wave_continuous _)).mul A.continuous).mul (wave_continuous _)
  have he (θ : UnitAddTorus (Fin h)) :
      (mFourier (-a) θ*mFourier a₀ θ)*A (fromTorus 1 θ)*fourier r ((⟪ζ,fromTorus 1 θ⟫_ℝ:ℝ):UnitAddCircle)=g (fromTorus 1 θ) := by
    rw [← mFourier_add,show -a+a₀= -(a-a₀) by abel,mFourier_neg]
    have H := mFourier_toTorus 1 (a-a₀) (fromTorus 1 θ)
    rw [toTorus_fromTorus (by norm_num)] at H
    rw [H,fourier_coe_apply]
    unfold g w spatialWave
    simp only [real_inner_smul_right,real_inner_comm ζ (fromTorus 1 θ),Complex.ofReal_one,div_one]
    congr 2; push_cast; ring
  simp only [he]
  rw [chart_integral g hg (fun x hx ↦ by
    have hz : A x=0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
    simp [g,hz]),SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro x
  change conj (spatialWave v x)*A x*spatialWave w x=_
  rw [mul_right_comm,wave_shift]; rfl

def cellPacket {h : ℕ} (A : 𝓢(Space h,ℂ)) (B : C(UnitAddCircle,ℂ)) (a₀ : Fin h → ℤ) (q l : ℤ)
    (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) : ℂ :=
  let θ := angularPart x
  let t := x (Fin.last h)
  let y := t+((⟪ζ,fromTorus 1 θ⟫_ℝ:ℝ):UnitAddCircle)
  mFourier a₀ θ*A (fromTorus 1 θ)*fourier q t*fourier l y*B y

/-- The exact coefficient identity for every angular and offset lattice mode. -/
theorem cellPacket_coefficient {h : ℕ} (A : 𝓢(Space h,ℂ)) (hs : tsupport A ⊆ physicalCube h 1)
    (B : C(UnitAddCircle,ℂ)) (a₀ : Fin h → ℤ) (q l : ℤ) (ζ : Space h) (v : Fin (h+1) → ℤ) :
    let a := fun i ↦ v i.castSucc
    let m := v (Fin.last h)
    mFourierCoeff (cellPacket A B a₀ q l ζ) v=
      fourierCoeff B (m-q-l)*𝓕 A (latticePoint 1 (a-a₀)-((m-q:ℤ):ℝ) • ζ) := by
  let a (i : Fin h) := v i.castSucc
  let m := v (Fin.last h)
  let s (θ : UnitAddTorus (Fin h)) : UnitAddCircle := ((⟪ζ,fromTorus 1 θ⟫_ℝ:ℝ):UnitAddCircle)
  let H (θ : UnitAddTorus (Fin h)) (t : UnitAddCircle) :=
    ((mFourier (-a) θ*mFourier a₀ θ)*A (fromTorus 1 θ))*
      (fourier (-m) t*fourier q t*fourier l (t+s θ)*B (t+s θ))
  let shift (x : Space h) : UnitAddCircle := ((⟪ζ,x⟫_ℝ:ℝ):UnitAddCircle)
  have hsc : Continuous shift := by unfold shift; fun_prop
  have hsmeas : Measurable s := hsc.measurable.comp (measurable_fromTorus h 1)
  let μ := (torusMeasure h).prod (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let : IsProbabilityMeasure (torusMeasure h) := by dsimp [torusMeasure]; infer_instance
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hint : Integrable (Function.uncurry H) μ := by
    let t (z : UnitAddTorus (Fin h) × UnitAddCircle) := z.2+s z.1
    have ht : Measurable t := measurable_snd.add (hsmeas.comp measurable_fst)
    have hmeas : Measurable (Function.uncurry H) := by
      apply Measurable.mul
      · exact ((((mFourier (-a)).continuous.measurable.mul (mFourier a₀).continuous.measurable).mul
          (A.continuous.measurable.comp (measurable_fromTorus h 1))).comp measurable_fst)
      · exact (((((fourier (-m)).continuous.measurable.comp measurable_snd).mul
          ((fourier q).continuous.measurable.comp measurable_snd)).mul ((fourier l).continuous.measurable.comp ht)).mul
          (B.continuous.measurable.comp ht))
    let C := SchwartzMap.seminorm ℝ 0 0 A
    apply (integrable_const (μ := μ) (C*‖B‖)).mono' hmeas.aestronglyMeasurable
    apply Filter.Eventually.of_forall; intro z
    change ‖H z.1 z.2‖≤C*‖B‖
    simp only [H,norm_mul]
    have hm (i : ℤ) (x : UnitAddCircle) : ‖fourier i x‖=1 := by simp [fourier_apply]
    have ha (u : Fin h → ℤ) (θ : UnitAddTorus (Fin h)) : ‖mFourier u θ‖=1 := by simp [mFourier,fourier_apply,norm_prod]
    simp only [hm,ha,one_mul]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ A _) (B.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  have hθ (θ : UnitAddTorus (Fin h)) (t : UnitAddCircle) : angularPart (angleOffset θ t)=θ := by
    funext i; simp only [angularPart,angleOffset,← Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
  change (∫ x, mFourier (-v) x • cellPacket A B a₀ q l ζ x ∂torusMeasure (h+1))=_
  rw [← (angleOffset_preserves h).integral_comp (angleOffset_embedding h)]
  have he (z : UnitAddTorus (Fin h) × UnitAddCircle) :
      mFourier (-v) (angleOffset z.1 z.2) • cellPacket A B a₀ q l ζ (angleOffset z.1 z.2) = H z.1 z.2 := by
    rw [mFourier_angleOffset]
    simp only [Pi.neg_apply,smul_eq_mul,cellPacket,hθ,H,s,a,m]
    simp only [angleOffset,Fin.insertNth_apply_same,show (-fun i : Fin h ↦ v i.castSucc)=(fun i ↦ -v i.castSucc) from rfl]
    ring
  change (∫ z, mFourier (-v) (angleOffset z.1 z.2) • cellPacket A B a₀ q l ζ (angleOffset z.1 z.2) ∂μ)=_
  simp only [he]
  rw [show (∫ z, H z.1 z.2 ∂μ) = ∫ θ, ∫ t, H θ t ∂AddCircle.haarAddCircle ∂torusMeasure h from
    integral_prod _ hint]
  simp only [H,integral_const_mul,offset_packet_integral]
  simp_rw [← mul_assoc,integral_mul_const]
  change (∫ θ, (mFourier (-a) θ*mFourier a₀ θ)*A (fromTorus 1 θ)*fourier (m-q) (s θ))*fourierCoeff B (m-q-l)=_
  rw [angular_packet_integral A hs a a₀ (m-q) ζ,mul_comm]

end ShallowSobolev
