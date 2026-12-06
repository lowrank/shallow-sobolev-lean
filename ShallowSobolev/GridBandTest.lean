module

public import ShallowSobolev.GridBandLeakage

/-! # Identifying the Fourier band with the nodal test

The real part of the difference between the main band and the corrections
is exactly the interpolating test. This identity holds at the angular
seam and for every slope, including slopes other than the one where
the kernels were chosen.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

theorem grouped_grid_difference {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (κ : GridCell h K (D*Q) → ℝ → ℝ) (P : ZMod Q → UnitAddTorus (Fin (h+1)) → ℝ)
    (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    let θ := (fromTorus 1 (angularPart x)).ofLp
    let y := tiltOffset ζ x
    let z := tiltedPoint ζ x
    gridDifference κ (fun C ↦ P (gridClass D Q C.2)) ζ x =
      (∑ g, groupedWindow D Q g (y:UnitAddCircle)*P g z)-
      ∑ C : GridCell h K (D*Q), angularPartition C.1 θ*P (gridClass D Q C.2) z*periodicCell (offsetCenter C.2) (κ C) y := by
  classical
  let θ := (fromTorus 1 (angularPart x)).ofLp
  let y := tiltOffset ζ x
  let z := tiltedPoint ζ x
  have he : (∑ g, groupedWindow D Q g (y:UnitAddCircle)*P g z)=
      ∑ v : ZMod (D*Q), P (gridClass D Q v) z*gridPartition (D*Q) v y := by
    simp only [groupedWindow_eq_grid,Finset.sum_mul,sum_filter]
    rw [sum_comm]; apply sum_congr rfl; intro v _
    simp [mul_comm]
  dsimp only; rw [he,Fintype.sum_prod_type]
  change (∑ i, angularPartition i θ * (∑ v, P (gridClass D Q v) z*(gridPartition (D*Q) v y- _)))=_
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_mul,angularPartition_sum,one_mul]
  congr 1; apply sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply sum_congr rfl; intro v _; ring

theorem grid_band_test_eq {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (q R : ℕ) (κ : GridCell h K (D*Q) → ℝ → ℝ)
    (B : GridCell h K (D*Q) → C(UnitAddCircle,ℂ))
    (hB : ∀ C y, B C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ)) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    ((mainGridBand F q R ζ-correctionGridBand F q R B ζ) x).re=
      gridTest κ (fun C ↦ gridMask (q/boxDenominator (h+1) R) R F (gridClass D Q C.2)) (angularCutoff h) q ζ x := by
  let θ := angularPart x
  let θ' := (fromTorus 1 θ).ofLp
  let y := tiltOffset ζ x
  let z := tiltedPoint ζ x
  let P := gridMask (q/boxDenominator (h+1) R) R F
  let t := fourier (q:ℤ) (x (Fin.last h))
  let a := angularCutoff h θ
  let c := (a:ℂ)*t
  let M := ∑ g, groupedWindow D Q g (y:UnitAddCircle)*P g z
  let Y := ∑ C : GridCell h K (D*Q), angularPartition C.1 θ'*P (gridClass D Q C.2) z*periodicCell (offsetCenter C.2) (κ C) y
  have hMain (g : ZMod Q) : maskedPacket (complexWindow (angularCutoff h)) (complexWindow (groupedWindow D Q g))
      (maskWindow F q R g) q ζ x = c*((groupedWindow D Q g (y:UnitAddCircle)*P g z:ℝ):ℂ) := by
    change (a:ℂ)*t*(P g (chartShear ζ x):ℂ)*(groupedWindow D Q g ((chartShear ζ x) (Fin.last h)):ℂ)=_
    by_cases ha : a=0
    · simp [c,ha]
    · rw [chartShear_agrees ζ x ha]; dsimp only [c,z,tiltedPoint,angleOffset]
      simp only [Fin.insertNth_apply_same,Complex.ofReal_mul,y]; ring
  have hCorr (C : GridCell h K (D*Q)) :
      maskedPacket (cellAngular C.1) (B C) (maskWindow F q R (gridClass D Q C.2)) q ζ x=
        c*((angularPartition C.1 θ'*P (gridClass D Q C.2) z*periodicCell (offsetCenter C.2) (κ C) y:ℝ):ℂ) := by
    let g := gridClass D Q C.2
    change cellAngular C.1 θ*t*(P g (chartShear ζ x):ℂ)*B C ((chartShear ζ x) (Fin.last h))=_
    by_cases ha : a=0
    · simp [cellAngular_zero C.1 θ ha,c,ha]
    · rw [chartShear_agrees ζ x ha,hB,cellAngular_chart]
      have he : chartCellSchwartz C.1 (fromTorus 1 θ)=((a*angularPartition C.1 θ':ℝ):ℂ) := by
        change ((chartCutoff h (fromTorus 1 θ)*_:ℝ):ℂ)=_; dsimp only [a]; rw [angularCutoff_chart]
      rw [he]
      dsimp only [c,z,tiltedPoint,angleOffset,g]
      simp only [Fin.insertNth_apply_same,Complex.ofReal_mul,y]; ring
  have hM : mainGridBand F q R ζ x=c*(M:ℂ) := by
    rw [mainGridBand,ContinuousMap.sum_apply]; simp only [hMain,← mul_sum,M,Complex.ofReal_sum]
  have hY : correctionGridBand F q R B ζ x=c*(Y:ℂ) := by
    rw [correctionGridBand,ContinuousMap.sum_apply]; simp only [hCorr,← mul_sum,Y,Complex.ofReal_sum]
  rw [ContinuousMap.sub_apply,hM,hY,← mul_sub,← Complex.ofReal_sub]
  change (c*((M-Y:ℝ):ℂ)).re=a*t.re*_
  rw [show M-Y=gridDifference κ (fun C ↦ P (gridClass D Q C.2)) ζ x from (grouped_grid_difference κ P ζ x).symm]
  simp only [c,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_zero,P]

end ShallowSobolev
