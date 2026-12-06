module

public import ShallowSobolev.MixedDirections
public import ShallowSobolev.GridBandTest

/-! # The carrier in the physical coordinates of a tilted cell -/

@[expose] public noncomputable section

open MeasureTheory Set Finset UnitAddTorus
open scoped Real ContDiff SchwartzMap InnerProductSpace

namespace ShallowSobolev

theorem joinSpace_parts {h : ℕ} (x : Space (h+1)) : joinSpace (chartHead h x) (chartLast h x)=x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.snoc (α := fun _ ↦ ℝ) (chartHead h x).ofLp (chartLast h x) (Fin.last h)=_
    rw [Fin.snoc_last]; rfl
  · change Fin.snoc (α := fun _ ↦ ℝ) (chartHead h x).ofLp (chartLast h x) j.castSucc=_
    rw [Fin.snoc_castSucc]; rfl

theorem inner_joinSpace {h : ℕ} (x u : Space h) (y v : ℝ) :
    ⟪joinSpace u v,joinSpace x y⟫_ℝ=⟪u,x⟫_ℝ+v*y := by
  simp only [PiLp.inner_apply,Real.inner_apply,joinSpace,Fin.sum_univ_castSucc,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem norm_joinSpace_le {h : ℕ} (x : Space h) (y : ℝ) : ‖joinSpace x y‖≤‖x‖+|y| := by
  have he := inner_joinSpace x x y y
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [mul_nonneg (norm_nonneg x) (abs_nonneg y),sq_abs y]

theorem toTorus_joinSpace {h : ℕ} (x : Space h) (y : ℝ) :
    toTorus 1 (joinSpace x y)=angleOffset (toTorus 1 x) (y:UnitAddCircle) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [joinSpace,toTorus,WithLp.ofLp_toLp,Fin.snoc_last,div_one,angleOffset,Fin.insertNth_apply_same]
  · simp only [joinSpace,toTorus,WithLp.ofLp_toLp,Fin.snoc_castSucc,div_one]
    rw [angleOffset,← Fin.succAbove_last_apply j,Fin.insertNth_apply_succAbove]; simp [toTorus]

def carrierDirection {h : ℕ} (q : ℕ) (ζ : Space h) : Space (h+1) :=
  (2*Real.pi*(q:ℝ)) • joinSpace (-ζ) 1

theorem carrierDirection_norm {h : ℕ} (q : ℕ) (ζ : Space h) (hζ : ‖ζ‖≤1) :
    ‖carrierDirection q ζ‖≤(4*Real.pi)*(q:ℝ) := by
  rw [carrierDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*Real.pi*(q:ℝ))]
  apply (mul_le_mul_of_nonneg_left (norm_joinSpace_le (-ζ) 1) (by positivity)).trans
  rw [norm_neg,abs_one]
  nlinarith [mul_le_mul_of_nonneg_left hζ (by positivity : 0≤2*Real.pi*(q:ℝ))]

theorem carrierDirection_factor {h : ℕ} (q : ℕ) (ζ x : Space h) (y : ℝ) :
    charFun (Measure.dirac (carrierDirection q ζ)) (joinSpace x y)=
      spatialWave (-((q:ℝ) • ζ)) x*fourier (q:ℤ) (y:UnitAddCircle) := by
  rw [charFun_dirac,carrierDirection,real_inner_smul_left,inner_joinSpace,inner_neg_left,
    spatialWave,inner_neg_right,real_inner_smul_right,real_inner_comm x ζ,fourier_coe_apply,← Complex.exp_add]
  congr 1; push_cast; ring

theorem toTorus_tilt {h : ℕ} (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    toTorus 1 (joinSpace (fromTorus 1 (angularPart x)) (tiltOffset ζ x))=tiltedPoint ζ x := by
  rw [toTorus_joinSpace,toTorus_fromTorus (by norm_num)]; rfl

theorem carrierDirection_tilt {h : ℕ} (q : ℕ) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    charFun (Measure.dirac (carrierDirection q ζ)) (joinSpace (fromTorus 1 (angularPart x)) (tiltOffset ζ x))=
      fourier (q:ℤ) (x (Fin.last h)) := by
  rw [carrierDirection_factor]
  let θ := fromTorus 1 (angularPart x)
  let t := centeredPosition (x (Fin.last h))
  have he : (t:UnitAddCircle)=x (Fin.last h) := AddCircle.coe_equivIoc
  change spatialWave (-((q:ℝ) • ζ)) θ*fourier (q:ℤ) ((t+⟪ζ,θ⟫_ℝ:ℝ):UnitAddCircle)=_
  rw [← he,fourier_coe_apply,fourier_coe_apply,spatialWave,inner_neg_right,real_inner_smul_right,real_inner_comm θ ζ,← Complex.exp_add]
  congr 1; push_cast; ring

/-- The periodized cell correction evaluated in the tilted coordinates.
Its offset function is a real periodic function on the line. -/
def cellOffsetDifference {V : ℕ} (v : ZMod V) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  gridPartition V v y-periodicCell (offsetCenter v) g (y:UnitAddCircle)

theorem raw_grid_sum {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (q R : ℕ) (κ : GridCell h K (D*Q) → ℝ → ℝ)
    (B : GridCell h K (D*Q) → C(UnitAddCircle,ℂ))
    (hB : ∀ C y, B C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ)) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    let b := joinSpace (fromTorus 1 (angularPart x)) (tiltOffset ζ x)
    (mainGridBand F q R ζ-correctionGridBand F q R B ζ) x =
      ∑ C : GridCell h K (D*Q), rawCell F C q R (carrierDirection q ζ) (cellOffsetDifference C.2 (κ C)) b := by
  let θ := angularPart x
  let X := fromTorus 1 θ
  let t := fourier (q:ℤ) (x (Fin.last h))
  let y := tiltOffset ζ x
  let z := tiltedPoint ζ x
  let P := gridMask (q/boxDenominator (h+1) R) R F
  let c := (angularCutoff h θ:ℂ)*t
  let a (i : Fin h → ZMod K) := angularPartition i X.ofLp
  have hchart (i : Fin h → ZMod K) : chartCell i X=((angularCutoff h θ:ℂ)*(a i:ℂ)) := by
    change ((chartCutoff h (fromTorus 1 θ)*a i:ℝ):ℂ)=_
    rw [angularCutoff_chart,Complex.ofReal_mul]
  have hcell (C : GridCell h K (D*Q)) : rawCell F C q R (carrierDirection q ζ) (cellOffsetDifference C.2 (κ C)) (joinSpace X y)=
      c*(((a C.1*P (gridClass D Q C.2) z*cellOffsetDifference C.2 (κ C) y:ℝ):ℂ)) := by
    unfold rawCell; rw [head_joinSpace,last_joinSpace,hchart,carrierDirection_tilt,toTorus_tilt]
    simp only [c,t,P,z,Complex.ofReal_mul]; ring
  have hmain (j : ZMod Q) : maskedPacket (complexWindow (angularCutoff h)) (complexWindow (groupedWindow D Q j)) (maskWindow F q R j) q ζ x=
      c*((groupedWindow D Q j (y:UnitAddCircle)*P j z:ℝ):ℂ) := by
    change (angularCutoff h θ:ℂ)*t*(P j (chartShear ζ x):ℂ)*(groupedWindow D Q j ((chartShear ζ x) (Fin.last h)):ℂ)=_
    by_cases ha : angularCutoff h θ=0
    · simp [c,ha]
    · rw [chartShear_agrees ζ x ha]
      simp only [c,z,tiltedPoint,angleOffset,Fin.insertNth_apply_same,y,Complex.ofReal_mul]; ring
  have hcorr (C : GridCell h K (D*Q)) :
      maskedPacket (cellAngular C.1) (B C) (maskWindow F q R (gridClass D Q C.2)) q ζ x=
      c*((a C.1*P (gridClass D Q C.2) z*periodicCell (offsetCenter C.2) (κ C) y:ℝ):ℂ) := by
    change cellAngular C.1 θ*t*(P (gridClass D Q C.2) (chartShear ζ x):ℂ)*B C ((chartShear ζ x) (Fin.last h))=_
    by_cases ha : angularCutoff h θ=0
    · simp [cellAngular_zero C.1 θ ha,c,ha]
    · rw [chartShear_agrees ζ x ha,hB,cellAngular_chart]
      change chartCell C.1 X*t*_*_=_
      rw [hchart]
      simp only [c,z,tiltedPoint,angleOffset,Fin.insertNth_apply_same,y,Complex.ofReal_mul]; ring
  let M := ∑ j, groupedWindow D Q j (y:UnitAddCircle)*P j z
  let Y := ∑ C : GridCell h K (D*Q), a C.1*P (gridClass D Q C.2) z*periodicCell (offsetCenter C.2) (κ C) y
  have hM : mainGridBand F q R ζ x=c*(M:ℂ) := by
    rw [mainGridBand,ContinuousMap.sum_apply]; simp only [hmain,← mul_sum,M,Complex.ofReal_sum]
  have hY : correctionGridBand F q R B ζ x=c*(Y:ℂ) := by
    rw [correctionGridBand,ContinuousMap.sum_apply]; simp only [hcorr,← mul_sum,Y,Complex.ofReal_sum]
  have hdiff := grouped_grid_difference κ P ζ x
  change gridDifference κ (fun C ↦ P (gridClass D Q C.2)) ζ x=M-Y at hdiff
  dsimp only
  change (mainGridBand F q R ζ-correctionGridBand F q R B ζ) x=∑ C, rawCell F C q R (carrierDirection q ζ) (cellOffsetDifference C.2 (κ C)) (joinSpace X y)
  rw [ContinuousMap.sub_apply,hM,hY,← mul_sub,← Complex.ofReal_sub,← hdiff]
  simp only [hcell,← mul_sum,← Complex.ofReal_sum]
  congr 2
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; dsimp [a,X,θ,y,z,cellOffsetDifference,gridDifference]; ring

end ShallowSobolev
