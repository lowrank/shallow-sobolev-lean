module

public import ShallowSobolev.SphereProjection
public import ShallowSobolev.NodePolynomial

/-! # The weighted angular chart

Each Cartesian coordinate of the projected sphere is written as the cosine
of an angle. The angle measure, after multiplication by the squared angular
window, is dominated by normalized Haar measure on the angular torus.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ShallowSobolev

def unitAngle (x : ℝ) : UnitAddCircle := ((Real.arccos x / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem continuous_unitAngle : Continuous unitAngle := by unfold unitAngle; fun_prop

private def angleInterval : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)

private theorem one_angle_lintegral (F : UnitAddCircle → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (unitAngle x) ∂angleInterval) ≤ ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ t, F t ∂AddCircle.haarAddCircle := by
  let c := 2 * Real.pi
  have hpos : 0 < c := by dsimp [c]; positivity
  let f (t : ℝ) := Real.cos (c*t)
  let I := Icc (0 : ℝ) (1/2)
  have hct {t : ℝ} (ht : t ∈ I) : c*t ∈ Icc 0 Real.pi := by
    refine ⟨mul_nonneg hpos.le ht.1, ?_⟩
    calc
      _ ≤ c * (1/2) := mul_le_mul_of_nonneg_left ht.2 hpos.le
      _ = _ := by dsimp [c]; ring
  have hi : f '' I = Icc (-1 : ℝ) 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, _, rfl⟩
      exact Real.cos_mem_Icc _
    intro x hx
    refine ⟨Real.arccos x / c, ⟨div_nonneg (Real.arccos_nonneg _) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hpos]
      dsimp [c]
      linarith [Real.arccos_le_pi x]
    · change Real.cos (c * (Real.arccos x / c)) = x
      rw [show c * (Real.arccos x / c) = Real.arccos x by field_simp, Real.cos_arccos hx.1 hx.2]
  have hinj : InjOn f I := fun t ht r hr he ↦
    (mul_left_cancel₀ hpos.ne') (Real.injOn_cos (hct ht) (hct hr) he)
  have hd (x : ℝ) : HasDerivAt f (-Real.sin (c*x) * c) x := by
    simpa [f, Function.comp_def] using! (Real.hasDerivAt_cos (c*x)).comp x ((hasDerivAt_id x).const_mul c)
  have hs := lintegral_image_eq_lintegral_abs_deriv_mul isClosed_Icc.measurableSet
    (fun t (_ : t ∈ I) ↦ (hd t).hasDerivWithinAt) hinj (fun x ↦ F (unitAngle x))
  rw [hi] at hs
  change (∫⁻ x in Icc (-1 : ℝ) 1, F (unitAngle x)) ≤ _
  rw [hs]
  calc
    _ ≤ ∫⁻ t in I, ENNReal.ofReal c * F (t : UnitAddCircle) := by
      apply setLIntegral_mono' isClosed_Icc.measurableSet
      intro t ht
      have hc : unitAngle (f t) = (t : UnitAddCircle) := by
        unfold unitAngle f
        rw [Real.arccos_cos (hct ht).1 (hct ht).2]
        exact congrArg ((↑) : ℝ → UnitAddCircle) (mul_div_cancel_left₀ _ hpos.ne')
      rw [hc]
      gcongr
      rw [abs_mul, abs_neg, abs_of_pos hpos]
      exact mul_le_of_le_one_left hpos.le (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
    _ = ENNReal.ofReal c * ∫⁻ t in I, F (t : UnitAddCircle) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      gcongr
      have hmap := (AddCircle.measurePreserving_mk 1 0).lintegral_comp hF
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, zero_add,
        Measure.restrict_congr_set Ioc_ae_eq_Icc] at hmap
      rw [← hmap]
      apply lintegral_mono_set
      exact Icc_subset_Icc_right (by norm_num)

theorem offset_angle_lintegral (F : UnitAddCircle → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in Ioc (-1:ℝ) 1, F (unitAngle x)) ≤ ENNReal.ofReal (2*Real.pi)*∫⁻ t, F t ∂AddCircle.haarAddCircle :=
  (lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl).trans (one_angle_lintegral F hF)

private theorem pi_measure_le_smul {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : ℝ≥0∞) (hμ : μ ≤ c • ν) (h : ℕ) :
    Measure.pi (fun _ : Fin h ↦ μ) ≤ c^h • Measure.pi (fun _ : Fin h ↦ ν) := by
  induction h with
  | zero =>
    rw [pow_zero, one_smul, Measure.pi_of_empty (fun _ : Fin 0 ↦ μ), Measure.pi_of_empty (fun _ : Fin 0 ↦ ν)]
  | succ h ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) ↦ X) 0
    have eμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (h+1) ↦ μ) 0).symm e
    have eν := (measurePreserving_piFinSuccAbove (fun _ : Fin (h+1) ↦ ν) 0).symm e
    have hh := Measure.prod_mono hμ ih
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_succ'] at hh
    have hm := Measure.map_mono hh e.symm.measurable
    simpa only [eμ.map_eq, Measure.map_smul _ e.symm.measurable.aemeasurable, eν.map_eq] using! hm

private theorem angularCube_lintegral (h : ℕ) {F : UnitAddTorus (Fin h) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Fin h → ℝ in Set.univ.pi (fun _ ↦ Icc (-1 : ℝ) 1), F (fun i ↦ unitAngle (y i))) ≤
      ENNReal.ofReal (2 * Real.pi)^h * ∫⁻ z, F z ∂torusMeasure h := by
  let c := ENNReal.ofReal (2 * Real.pi)
  let μ := angleInterval.map unitAngle
  have : IsFiniteMeasure angleInterval := by
    dsimp [angleInterval]; infer_instance
  have hdom : μ ≤ c • (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    apply Measure.le_iff.mpr
    intro S hS
    have he := one_angle_lintegral (S.indicator fun _ ↦ (1 : ℝ≥0∞)) (measurable_const.indicator hS)
    change angleInterval.map unitAngle S ≤ _
    rw [Measure.map_apply continuous_unitAngle.measurable hS, Measure.smul_apply]
    simpa only [← indicator_comp_right, Function.comp_def, lintegral_indicator hS,
      lintegral_indicator (continuous_unitAngle.measurable hS), lintegral_const, Measure.restrict_apply_univ,
      one_mul, smul_eq_mul, c] using he
  have hp := pi_measure_le_smul μ AddCircle.haarAddCircle c hdom h
  rw [show (volume : Measure (Fin h → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.restrict_pi_pi]
  change (∫⁻ y, F ((fun y i ↦ unitAngle (y i)) y) ∂Measure.pi (fun _ : Fin h ↦ angleInterval)) ≤ _
  let g (y : Fin h → ℝ) : UnitAddTorus (Fin h) := fun i ↦ unitAngle (y i)
  have hg : Measurable g := Measurable.of_eval fun i ↦ continuous_unitAngle.measurable.comp (measurable_pi_apply i)
  change (∫⁻ y, F (g y) ∂Measure.pi (fun _ : Fin h ↦ angleInterval)) ≤ _
  rw [← lintegral_map hF hg]
  dsimp only [g]
  rw [Measure.pi_map_pi (fun _ ↦ continuous_unitAngle.measurable.aemeasurable)]
  exact (lintegral_mono' hp le_rfl).trans_eq (lintegral_smul_measure _ _)

def sphereAngles {h : ℕ} (u : UnitNormal h) : UnitAddTorus (Fin h) :=
  fun i ↦ unitAngle (u.val i.castSucc)

/-- Projection with a single absolute normal coordinate already has bounded
density with respect to Haar measure in the angle coordinates. -/
theorem sphereAngles_abs_lintegral (h : ℕ) {F : UnitAddTorus (Fin h) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u : UnitNormal h, ENNReal.ofReal |u.val (Fin.last h)| * F (sphereAngles u)
      ∂(volume : Measure (Space (h+1))).toSphere) ≤
    ((2 * (h+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi)^h) * ∫⁻ z, F z ∂torusMeasure h := by
  let I := Set.univ.pi (fun _ : Fin h ↦ Icc (-1 : ℝ) 1)
  let B (y : Fin h → ℝ) := F (fun i ↦ unitAngle (y i))
  have hB : Measurable B := hF.comp (Measurable.of_eval fun i ↦ continuous_unitAngle.measurable.comp (measurable_pi_apply i))
  have hI : MeasurableSet I := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)
  have hb (u : UnitNormal h) (j : Fin (h+1)) : |u.val j| ≤ 1 := by
    simpa only [← Real.norm_eq_abs, ← mem_sphere_zero_iff_norm.mp u.property] using PiLp.norm_apply_le u.val j
  calc
    _ ≤ ∫⁻ u : UnitNormal h, ENNReal.ofReal |u.val (Fin.last h)| * (I.indicator B) (angularProjection u)
        ∂(volume : Measure (Space (h+1))).toSphere := by
      apply lintegral_mono
      intro u
      have hi : angularProjection u ∈ I := fun i _ ↦ abs_le.mp (hb u i.castSucc)
      change _ ≤ ENNReal.ofReal |u.val (Fin.last h)| * I.indicator B (angularProjection u)
      rw [indicator_of_mem hi]
      change ENNReal.ofReal _ * B (angularProjection u) ≤ ENNReal.ofReal _ * B (angularProjection u)
      exact le_rfl
    _ ≤ _ := (sphere_projection_lintegral h (I.indicator B) (hB.indicator hI)).trans (by
      rw [lintegral_indicator hI, mul_assoc (2 * ((h+1 : ℕ) : ℝ≥0∞))]
      exact mul_le_mul_right (angularCube_lintegral h hF) _)

/-- Both the angular window in the target pairing and its square in the test
norm are covered by the same measure domination. -/
theorem sphereAngles_pow_lintegral (h j : ℕ) {F : UnitAddTorus (Fin h) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u : UnitNormal h, ENNReal.ofReal (|u.val (Fin.last h)|^(j+1)) * F (sphereAngles u)
      ∂(volume : Measure (Space (h+1))).toSphere) ≤
    ((2 * (h+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi)^h) * ∫⁻ z, F z ∂torusMeasure h := by
  apply le_trans _ (sphereAngles_abs_lintegral h hF)
  apply lintegral_mono; intro u
  apply mul_le_mul_left; apply ENNReal.ofReal_le_ofReal
  have hb : |u.val (Fin.last h)|≤1 := by
    simpa only [← Real.norm_eq_abs,← mem_sphere_zero_iff_norm.mp u.property] using PiLp.norm_apply_le u.val (Fin.last h)
  simpa only [pow_succ,one_mul] using mul_le_mul_of_nonneg_right
    (pow_le_one₀ (abs_nonneg _) hb (n := j)) (abs_nonneg _)

/-- The squared angular window times surface measure is dominated by a fixed
multiple of Haar measure in the arccos coordinates used by the network nodes. -/
theorem sphereAngles_lintegral (h : ℕ) {F : UnitAddTorus (Fin h) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u : UnitNormal h, ENNReal.ofReal ((u.val (Fin.last h))^4) * F (sphereAngles u)
      ∂(volume : Measure (Space (h+1))).toSphere) ≤
    ((2 * (h+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi)^h) * ∫⁻ z, F z ∂torusMeasure h := by
  simpa only [show 3+1=4 by decide,Even.pow_abs (by decide : Even 4)] using sphereAngles_pow_lintegral h 3 hF

end ShallowSobolev
