module

public import ShallowSobolev.GridVolume
public import ShallowSobolev.GridPacket
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Cell overlap in the lifted angular and offset coordinates -/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped Real

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

private theorem centered_measurable : Measurable centeredPosition :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-(1/2:ℝ))).measurable

theorem physical_grid_square {h K V : ℕ} [NeZero K] [NeZero V]
    (f : GridCell h K V → Space h → ℝ → ℂ) (A : GridCell h K V → ℝ)
    (hc : ∀ C, Continuous (Function.uncurry (f C)))
    (hp : ∀ C x, Function.Periodic (f C x) 1)
    (hs : ∀ C x, x∉physicalCube h 1 → ∀ y, f C x y=0)
    (hb : ∀ C x y, ‖f C x y‖≤A C)
    (ha : ∀ C (x : Space h) (y : ℝ), f C x y≠0 → C∈adjacentCells K V x.ofLp y) :
    (∫ x, ∫ y in (0:ℝ)..1, ‖∑ C, f C x y‖^2) ≤
      (2:ℝ)^(h+1)*((2/(K:ℝ))^h*(2/(V:ℝ)))*(∑ C, (A C)^2) := by
  classical
  let U (x : Space h) (y : ℝ) := ‖∑ C, f C x y‖^2
  let G (C : GridCell h K V) (z : UnitAddTorus (Fin (h+1))) :=
    f C (fromTorus 1 (angularPart z)) (centeredPosition (z (Fin.last h)))
  let T (z : UnitAddTorus (Fin (h+1))) := ‖∑ C, G C z‖^2
  let : IsProbabilityMeasure (torusMeasure h) := by dsimp [torusMeasure]; infer_instance
  have hμ : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
  have hθ : Measurable (angularPart (h := h)) := (continuous_pi (fun j : Fin h ↦ continuous_apply j.castSucc)).measurable
  have hG (C : GridCell h K V) : Measurable (G C) := (hc C).measurable.comp
    (((measurable_fromTorus h 1).comp hθ).prodMk (centered_measurable.comp (measurable_pi_apply _)))
  have hT : Integrable T (torusMeasure (h+1)) := by
    apply (integrable_const (μ := torusMeasure (h+1)) ((∑ C, A C)^2)).mono'
      (((Finset.measurable_fun_sum _ (fun C _ ↦ hG C)).norm.pow_const 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall; intro z
    rw [Real.norm_of_nonneg (show 0≤T z by dsimp [T]; positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans (sum_le_sum (fun C _ ↦ hb C _ _))) _
  have H := grid_square_integral_of_integrable G A hT (fun C z ↦ hb C _ _) (fun C z hz ↦ by
    simpa only [fromTorus,one_smul,WithLp.ofLp_toLp,angularPart] using ha C _ _ hz)
  change (∫ z, T z ∂torusMeasure (h+1))≤_ at H
  have hU : Continuous (Function.uncurry U) := (continuous_finsetSum _ (fun C _ ↦ hc C)).norm.pow 2
  rw [← chart_integral (fun x ↦ ∫ y in (0:ℝ)..1, U x y)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hU 0 1) (fun x hx ↦ by simp [U,fun C y ↦ hs C x hx y])]
  apply le_trans (le_of_eq ?_) H
  have hprod : Integrable (fun z : UnitAddTorus (Fin h) × UnitAddCircle ↦ T (angleOffset z.1 z.2))
      ((torusMeasure h).prod AddCircle.haarAddCircle) := (angleOffset_preserves h).integrable_comp_of_integrable hT
  rw [← (angleOffset_preserves h).integral_comp (angleOffset_embedding h),integral_prod _ hprod]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro θ
  let x := fromTorus 1 θ
  let W (t : UnitAddCircle) := T (angleOffset θ t)
  have hθ' (t : UnitAddCircle) : angularPart (angleOffset θ t)=θ := by
    funext i; simp only [angularPart,angleOffset,← Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
  have hW (y : ℝ) : W (y:UnitAddCircle)=U x y := by
    have he (C : GridCell h K V) : f C x (centeredPosition (y:UnitAddCircle))=f C x y :=
      congrArg (hp C x).lift (show ((centeredPosition (y:UnitAddCircle):ℝ):UnitAddCircle)=(y:UnitAddCircle) from AddCircle.coe_equivIoc)
    have hh (C : GridCell h K V) : G C (angleOffset θ (y:UnitAddCircle))=f C x y := by
      change f C (fromTorus 1 (angularPart (angleOffset θ (y:UnitAddCircle)))) _=_
      rw [hθ']; simp only [angleOffset,Fin.insertNth_apply_same]; exact he C
    change ‖∑ C, G C (angleOffset θ (y:UnitAddCircle))‖^2=‖∑ C, f C x y‖^2
    simp only [hh]
  change (∫ y in (0:ℝ)..1, U x y)=∫ t, W t ∂AddCircle.haarAddCircle
  simp_rw [← hW]
  have hv := AddCircle.intervalIntegral_preimage 1 0 W
  rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at hv
  simpa only [zero_add] using hv

end ShallowSobolev
