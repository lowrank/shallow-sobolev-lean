module

public import ShallowSobolev.RawCarrier
public import ShallowSobolev.TensorShear
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # A finite separated representation of each corrected cell

Expanding the mask proves that the profile is a finite tensor sum.
Its derivative estimates use the unexpanded expression for the cell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset UnitAddTorus
open scoped ContDiff Real InnerProductSpace SchwartzMap

namespace ShallowSobolev

structure ChartTensor (h : ℕ) where
  Index : Type
  terms : Finset Index
  angle : Index → 𝓢(Space h,ℂ)
  offset : Index → ℝ → ℂ
  support : ∀ i∈terms, tsupport (angle i) ⊆ tsupport (chartCutoff h)
  smooth : ∀ i, ContDiff ℝ ∞ (offset i)
  periodic : ∀ i, Function.Periodic (offset i) 1

def ChartTensor.value {h : ℕ} (F : ChartTensor h) := tensorChart F.terms F.angle F.offset

def ChartTensor.weightedSum {h : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℝ) (F : ι → ChartTensor h) : ChartTensor h where
  Index := (j : ι) × (F j).Index
  terms := S.sigma (fun j ↦ (F j).terms)
  angle i := (F i.1).angle i.2
  offset i y := (c i.1:ℂ)*(F i.1).offset i.2 y
  support i hi := (F i.1).support _ (mem_sigma.mp hi).2
  smooth i := contDiff_const.mul ((F i.1).smooth i.2)
  periodic i y := congrArg (fun t : ℂ ↦ (c i.1:ℂ)*t) ((F i.1).periodic i.2 y)

theorem ChartTensor.weightedSum_value {h : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℝ) (F : ι → ChartTensor h) (z : Space (h+1)) :
    (ChartTensor.weightedSum S c F).value z=∑ i∈S, c i • (F i).value z := by
  simp only [ChartTensor.value,tensorChart,tensorProfile,ChartTensor.weightedSum,sum_sigma',Finset.smul_sum,Complex.real_smul]
  apply sum_congr rfl; intro i _; ring

private theorem smooth_wave {h : ℕ} (v : Space h) : ContDiff ℝ ∞ (spatialWave v) := by
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul contDiff_const).cexp

private theorem smooth_character (r : ℤ) : ContDiff ℝ ∞ (fun y : ℝ ↦ fourier r (y:UnitAddCircle)) := by
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one]; exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem rawCell_tensor {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q R : ℕ) (hq : 0<q) (hD : 4*q≤D)
    (ζ : Space h) (g : ℝ → ℝ) (hs : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1) :
    ∃ A : ChartTensor h, A.value=rawCell F C q R (carrierDirection q ζ) g := by
  let z := gridClass D Q C.2
  obtain ⟨S,a,he,_,_⟩ := maskWindow_spectrum F q R hq hD z
  let o (w : Fin (h+1) → ℤ) (y : ℝ) := a w*(fourier (q:ℤ) (y:UnitAddCircle)*fourier (w (Fin.last h)) (y:UnitAddCircle))*(g y:ℂ)
  let v (w : Fin (h+1) → ℤ) := latticePoint 1 (fun j : Fin h ↦ w j.castSucc)
  let u := -((q:ℝ) • ζ)
  let ang (w : Fin (h+1) → ℤ) (x : Space h) := chartCell C.1 x*spatialWave u x*spatialWave (v w) x
  have ha (w) : tsupport (ang w) ⊆ tsupport (chartCutoff h) :=
    tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans (chartCell_support C.1))
  let b (w : Fin (h+1) → ℤ) : 𝓢(Space h,ℂ) :=
    (show HasCompactSupport (ang w) from (chartCutoff_compact h).of_isClosed_subset (isClosed_tsupport _) (ha w)).toSchwartzMap
      (((chartCell_smooth C.1).mul (smooth_wave _)).mul (smooth_wave _))
  have ho (w) : ContDiff ℝ ∞ (o w) :=
    (contDiff_const.mul ((smooth_character _).mul (smooth_character _))).mul (Complex.ofRealCLM.contDiff.comp hs)
  let A : ChartTensor h := ⟨_,S,b,o,fun w _ ↦ ha w,ho,fun w y ↦ by
    unfold o; simp [hp y]⟩
  refine ⟨A,?_⟩
  funext x
  let X := chartHead h x
  let y := chartLast h x
  have hj : joinSpace X y=x := joinSpace_parts _
  have Hmask := congrArg (fun U : C(UnitAddTorus (Fin (h+1)),ℂ) ↦ U (toTorus 1 x)) he
  change (gridMask (q/boxDenominator (h+1) R) R F z (toTorus 1 x):ℂ)=_ at Hmask
  rw [torusPolynomial_apply,← hj,toTorus_joinSpace] at Hmask
  simp only [mFourier_angleOffset,mFourier_toTorus] at Hmask
  change (∑ w∈S, ang w X*o w y)=chartCell C.1 X*charFun (Measure.dirac (carrierDirection q ζ)) x*_*_
  have hc := carrierDirection_factor q ζ X y
  rw [hj] at hc
  have hx : toTorus 1 x=angleOffset (toTorus 1 X) (y:UnitAddCircle) := (congrArg (toTorus 1) hj).symm.trans (toTorus_joinSpace X y)
  rw [hc,hx,Hmask]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl; intro w _
  dsimp only [o,ang,u,v]; ring

end ShallowSobolev
