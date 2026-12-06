module

public import ShallowSobolev.CarrierFunctional
public import ShallowSobolev.HeavyGrid
public import ShallowSobolev.GridPacket

/-! # The target response lost by imposing the heavy-cell constraints

The angular cutoff lies in the positive half of every coordinate chart.
On its support the centered coordinate is the continuous circle norm.
Using this lift gives a global continuous shear that preserves Haar
measure and agrees with the original tilt on the support of the test.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus Set
open scoped InnerProductSpace Real

namespace ShallowSobolev

theorem angularPart_angleOffset {h : ℕ} (θ : UnitAddTorus (Fin h)) (t : UnitAddCircle) :
    angularPart (angleOffset θ t)=θ := by
  funext i; rw [angularPart,angleOffset,← Fin.succAbove_last_apply i,Fin.insertNth_apply_succAbove]

def foldedLift {h : ℕ} (θ : UnitAddTorus (Fin h)) : Space h := WithLp.toLp 2 fun i ↦ ‖θ i‖

theorem foldedLift_continuous (h : ℕ) : Continuous (foldedLift (h := h)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_apply i).norm)

theorem foldedLift_eq {h : ℕ} (θ : UnitAddTorus (Fin h)) (hθ : angularCutoff h θ≠0) :
    foldedLift θ=fromTorus 1 θ := by
  rw [angularCutoff_chart] at hθ
  have hs := chartCutoff_support h (subset_tsupport _ hθ)
  ext i
  let u := centeredPosition (θ i)
  have he : (u:UnitAddCircle)=θ i := AddCircle.coe_equivIoc
  have hu := hs i
  change 1*u ∈ Icc (1/16:ℝ) (7/16) at hu
  rw [one_mul] at hu
  change ‖θ i‖=1*u
  rw [one_mul,← he,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_of_nonneg (by linarith [hu.1]),abs_one]; linarith [hu.2]),
    abs_of_nonneg (by linarith [hu.1])]

def chartShear {h : ℕ} (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) : UnitAddTorus (Fin (h+1)) :=
  angleOffset (angularPart x) (x (Fin.last h)+((⟪ζ,foldedLift (angularPart x)⟫_ℝ:ℝ):UnitAddCircle))

theorem chartShear_continuous {h : ℕ} (ζ : Space h) : Continuous (chartShear ζ) := by
  have hθ : Continuous (angularPart (h := h)) := continuous_pi fun i ↦ continuous_apply i.castSucc
  let f (u : Space h) : UnitAddCircle := ((⟪ζ,u⟫_ℝ:ℝ):UnitAddCircle)
  have hc : Continuous f := by unfold f; fun_prop
  exact (continuous_angleOffset h).comp (hθ.prodMk ((continuous_apply (Fin.last h)).add (hc.comp ((foldedLift_continuous h).comp hθ))))

theorem chartShear_agrees {h : ℕ} (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) (hx : angularCutoff h (angularPart x)≠0) :
    chartShear ζ x=tiltedPoint ζ x := by
  simp only [chartShear,tiltedPoint,tiltOffset,foldedLift_eq _ hx,AddCircle.coe_add]
  rw [show (centeredPosition (x (Fin.last h)):UnitAddCircle)=x (Fin.last h) from AddCircle.coe_equivIoc]

theorem chartShear_integral {h : ℕ} (ζ : Space h) (U : UnitAddTorus (Fin (h+1)) → ℝ) (hU : Continuous U) :
    (∫ x, U (chartShear ζ x) ∂torusMeasure (h+1))=∫ x, U x ∂torusMeasure (h+1) := by
  let μ := (torusMeasure h).prod (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let : IsProbabilityMeasure (torusMeasure h) := by dsimp [torusMeasure]; infer_instance
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let T (z : UnitAddTorus (Fin h) × UnitAddCircle) := angleOffset z.1 z.2
  have h₁ : Integrable (fun z ↦ U (chartShear ζ (T z))) μ :=
    ((hU.comp (chartShear_continuous ζ)).comp (continuous_angleOffset h)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun z ↦ U (T z)) μ :=
    (hU.comp (continuous_angleOffset h)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← (angleOffset_preserves h).integral_comp (angleOffset_embedding h) (fun x ↦ U (chartShear ζ x)),
    ← (angleOffset_preserves h).integral_comp (angleOffset_embedding h) U]
  change (∫ z, U (chartShear ζ (T z)) ∂μ)=∫ z, U (T z) ∂μ
  rw [integral_prod _ h₁,integral_prod _ h₂]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro θ
  let a : UnitAddCircle := ((⟪ζ,foldedLift θ⟫_ℝ:ℝ):UnitAddCircle)
  have he (t : UnitAddCircle) : chartShear ζ (T (θ,t))=angleOffset θ (t+a) := by
    dsimp only [chartShear,T]; rw [angularPart_angleOffset]; simp only [angleOffset,Fin.insertNth_apply_same,a]
  simp only [he]; exact integral_add_right_eq_self (μ := AddCircle.haarAddCircle) (fun t ↦ U (angleOffset θ t)) a

def heavyDeficit {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q)))
    (q R : ℕ) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  ∑ z : ZMod Q, groupedWindow D Q z (x (Fin.last h))*(1-gridMask (q/boxDenominator (h+1) R) R H z x)

theorem heavyDeficit_continuous {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q))) (q R : ℕ) :
    Continuous (heavyDeficit H q R) := by
  apply continuous_finsetSum; intro z _
  exact ((groupedWindow D Q z).continuous.comp (continuous_apply (Fin.last h))).mul ((continuous_const (y := (1:ℝ))).sub ((nodePolynomial_continuous (gridBoxFrequency (h+1) (q/boxDenominator (h+1) R)) (groupCenters H z)).pow R))

theorem heavyDeficit_nonneg {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q)))
    (q R : ℕ) (x : UnitAddTorus (Fin (h+1))) : 0≤heavyDeficit H q R x := by
  apply sum_nonneg; intro z _
  obtain ⟨y,hy⟩ := Quotient.exists_rep (x (Fin.last h))
  apply mul_nonneg _ (sub_nonneg.mpr (gridMask_bounds ..).2)
  rw [← hy]; exact (groupedWindow_apply D Q z y).symm ▸ gridPartition_nonneg ..

/-- Loss from restoring all the heavy projection factors at one frequency
in the actual signed radial target functional. -/
theorem heavy_target_loss {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (hQ : 3≤Q) (k L r q R : ℕ)
    (hq : 0<q) (hD : 4*q≤D) (hD' : D≤8*q) (H : Finset (GridCell h K (D*Q))) (ζ : Space h) :
    let f := fun x ↦ chartCarrier h k q x*heavyDeficit H q R (tiltedPoint ζ x)
    let C := (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)
    |carrierFunctional k L r f| ≤ C*((8*R*(boxDenominator (h+1) R:ℝ)^(h+1))*H.card/(((D*Q:ℕ):ℝ)*(q:ℝ)^h)) := by
  let E := heavyDeficit H q R
  let C := (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)
  let f (x : UnitAddTorus (Fin (h+1))) := chartCarrier h k q x*E (chartShear ζ x)
  have hθ : Continuous (angularPart (h := h)) := continuous_pi fun i ↦ continuous_apply i.castSucc
  have hf : Continuous f := (continuous_const.mul (((angularCutoff h).continuous.comp hθ).mul
    (Complex.continuous_re.comp ((fourier (q:ℤ)).continuous.comp (continuous_apply _))))).mul
      ((heavyDeficit_continuous H q R).comp (chartShear_continuous ζ))
  have he (x : UnitAddTorus (Fin (h+1))) : chartCarrier h k q x*E (tiltedPoint ζ x)=f x := by
    by_cases hx : angularCutoff h (angularPart x)=0
    · simp [f,chartCarrier,hx]
    · rw [← chartShear_agrees ζ x hx]
  change |carrierFunctional k L r (fun x ↦ chartCarrier h k q x*E (tiltedPoint ζ x))|≤C*_
  rw [funext he]
  apply (carrierFunctional_abs_le k L r f hf).trans (mul_le_mul_of_nonneg_left _ (by positivity))
  calc
    _ ≤ ∫ x, E (chartShear ζ x) ∂torusMeasure (h+1) := by
      let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
      apply integral_mono (hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((heavyDeficit_continuous H q R).comp (chartShear_continuous ζ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      change |chartCarrier h k q x*E (chartShear ζ x)|≤E (chartShear ζ x)
      have hx := angularCutoff_bounds h (angularPart x)
      have hc : |(fourier (q:ℤ) (x (Fin.last h))).re|≤1 := (Complex.abs_re_le_norm _).trans (by simp [fourier_apply])
      have he0 : 0≤E (chartShear ζ x) := heavyDeficit_nonneg ..
      simp only [abs_mul,chartCarrier,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hx.1,abs_of_nonneg he0]
      exact mul_le_of_le_one_left (heavyDeficit_nonneg ..) ((mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hc)
    _ = ∫ x, E x ∂torusMeasure (h+1) := chartShear_integral ζ E (heavyDeficit_continuous ..)
    _ ≤ _ := by
      let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
      unfold E heavyDeficit
      rw [integral_finsetSum (μ := torusMeasure (h+1)) (f := fun z x ↦ groupedWindow D Q z (x (Fin.last h))*(1-gridMask (q/boxDenominator (h+1) R) R H z x)) _ (fun z _ ↦ (((groupedWindow D Q z).continuous.comp (continuous_apply (Fin.last h))).mul
        (continuous_const.sub ((nodePolynomial_continuous (gridBoxFrequency (h+1) (q/boxDenominator (h+1) R)) (groupCenters H z)).pow R))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      exact heavy_grid_diagonal hQ q R hq hD hD' H

end ShallowSobolev
