module

public import ShallowSobolev.PolarInversion
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Weighted projection of the sphere

The angular window cancels the singularity at the equator. To bound the
projected measure, integrate over the unit ball in polar coordinates and then
change the last Cartesian coordinate to the radius on each half-line.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ShallowSobolev

private theorem radius_lintegral (a : ℝ) (G : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ, ENNReal.ofReal (|t| / Real.sqrt (t^2+a^2)) * G (Real.sqrt (t^2+a^2))) ≤
      2 * ∫⁻ r : ℝ, G r := by
  let R (t : ℝ) := Real.sqrt (t^2+a^2)
  have hd (t : ℝ) (ht : t ≠ 0) : HasDerivAt R (t / R t) t := by
    have hpos : 0 < t^2+a^2 := by positivity
    have hx := ((hasDerivAt_pow 2 t).add_const (a^2)).sqrt hpos.ne'
    convert hx using 1
    dsimp [R]
    field_simp
  let W (t : ℝ) := ENNReal.ofReal (|t| / R t) * G (R t)
  have hset (S : Set ℝ) (hs : MeasurableSet S) (hn : ∀ t ∈ S, t ≠ 0) (hinj : InjOn R S) :
      (∫⁻ t in S, W t) ≤ ∫⁻ r, G r := by
    have he := lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun t ht ↦ (hd t (hn t ht)).hasDerivWithinAt) hinj G
    have ha (t : ℝ) : |t / R t| = |t| / R t := by rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [ha] at he
    exact he.symm.le.trans (setLIntegral_le_lintegral _ _)
  have hr (x y : ℝ) (he : R x = R y) : x^2 = y^2 := by
    have hh := congrArg (· ^ 2) he
    dsimp only [R] at hh
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hh
    linarith
  have hneg := hset (Iio 0) measurableSet_Iio (fun _ h ↦ h.ne) (by
    intro x hx y hy hxy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr x y hxy) with he | he
    · exact he
    · linarith [show x < 0 from hx, show y < 0 from hy])
  have hpos := hset (Ioi 0) measurableSet_Ioi (fun _ h ↦ h.ne') (by
    intro x hx y hy hxy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr x y hxy) with he | he
    · exact he
    · linarith [show 0 < x from hx, show 0 < y from hy])
  change (∫⁻ t, W t) ≤ _
  have he : (∫⁻ t, W t) = (∫⁻ t in Iio 0, W t) + ∫⁻ t in Ioi 0, W t := by
    rw [← lintegral_union (f := W) (A := Iio (0 : ℝ)) (B := Ioi 0) measurableSet_Ioi (Set.disjoint_left.mpr (fun _ hl hr ↦ (lt_asymm hl hr))), Iio_union_Ioi, restrict_compl_singleton]
  rw [he, two_mul]
  exact add_le_add hneg hpos

private def lastChart (h : ℕ) : ℝ × (Fin h → ℝ) ≃ᵐ Space (h+1) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) ↦ ℝ) (Fin.last h)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (h+1) → ℝ)))

private theorem lastChart_preserves (h : ℕ) : MeasurePreserving (lastChart h) volume volume :=
  (PiLp.volume_preserving_toLp _).comp (MeasurePreserving.symm _
    (volume_preserving_piFinSuccAbove (fun _ : Fin (h+1) ↦ ℝ) (Fin.last h)))

private theorem lastChart_norm (h : ℕ) (b : ℝ) (y : Fin h → ℝ) :
    ‖lastChart h (b,y)‖ = Real.sqrt (b^2 + ‖WithLp.toLp 2 y‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (lastChart h (b,y)))]
  congr 1
  change ‖WithLp.toLp 2 ((Fin.last h).insertNth (α := fun _ ↦ ℝ) b y)‖^2 = _
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, (Fin.last h).sum_univ_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

def angularProjection {h : ℕ} (x : Space (h+1)) : Fin h → ℝ := fun i ↦ x i.castSucc

private theorem measurable_projection (h : ℕ) : Measurable (angularProjection (h := h)) :=
  Measurable.of_eval fun i : Fin h ↦ (PiLp.continuous_apply 2 _ i.castSucc).measurable

private theorem contraction_lintegral {h : ℕ} (F : (Fin h → ℝ) → ℝ≥0∞) (hF : Measurable F)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ y : Fin h → ℝ, F (r⁻¹ • y)) ≤ ∫⁻ y, F y := by
  rw [← lintegral_map hF (measurable_const_smul r⁻¹),
    Measure.map_addHaar_smul volume (inv_ne_zero hr.1.ne'), lintegral_smul_measure]
  simp only [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hr.1.le _)]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ hr.1.le hr.2.le))

theorem sphere_projection_lintegral (h : ℕ) (F : (Fin h → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u : UnitNormal h, ENNReal.ofReal |u.val (Fin.last h)| * F (angularProjection u)
      ∂(volume : Measure (Space (h+1))).toSphere) ≤ (2 * (h+1 : ℕ) : ℝ≥0∞) * ∫⁻ y, F y := by
  let A (u : UnitNormal h) := ENNReal.ofReal |u.val (Fin.last h)| * F (angularProjection u)
  let B (x : Space (h+1)) := ENNReal.ofReal (|x (Fin.last h)| / ‖x‖) *
    (Ioo (0 : ℝ) 1).indicator (fun r ↦ F (r⁻¹ • angularProjection x)) ‖x‖
  let W (r : Ioi (0 : ℝ)) : ℝ≥0∞ := if r.1 < 1 then 1 else 0
  have hA : Measurable A := by
    apply Measurable.mul _ (hF.comp ((measurable_projection h).comp measurable_subtype_coe))
    exact ENNReal.measurable_ofReal.comp (((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).abs.measurable)
  have hW : Measurable W := Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const measurable_const
  have hB : Measurable B := by
    have he (x : Space (h+1)) : (Ioo (0 : ℝ) 1).indicator (fun r ↦ F (r⁻¹ • angularProjection x)) ‖x‖ =
        ((fun x : Space (h+1) ↦ ‖x‖) ⁻¹' Ioo (0 : ℝ) 1).indicator (fun y ↦ F (‖y‖⁻¹ • angularProjection y)) x := by
      by_cases hx : ‖x‖ ∈ Ioo (0 : ℝ) 1 <;> simp [hx]
    unfold B
    simp_rw [he]
    apply Measurable.mul
    · exact ENNReal.measurable_ofReal.comp ((PiLp.continuous_apply 2 _ (Fin.last h)).abs.measurable.div measurable_norm)
    · exact (hF.comp (measurable_norm.inv.smul (measurable_projection h))).indicator (measurable_norm measurableSet_Ioo)
  let C : ℝ≥0∞ := ENNReal.ofReal (1 / ((h : ℝ)+1))
  have hC : ∫⁻ r, W r ∂Measure.volumeIoiPow h = C := by
    let t : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
    have he : W = (Iio t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by funext r; rfl
    rw [he, lintegral_indicator measurableSet_Iio]
    simp [C, Measure.volumeIoiPow_apply_Iio, t]
  have hrad (z : PolarDomain h) : B (polarPoint z) = A z.1 * W z.2 := by
    have hr : 0 < z.2.1 := z.2.property
    have hn : ‖polarPoint z‖ = z.2.1 := by simp [polarPoint, norm_smul, mem_sphere_zero_iff_norm.mp z.1.property, abs_of_pos hr]
    have hpr : angularProjection (polarPoint z) = z.2.1 • angularProjection z.1 := rfl
    change ENNReal.ofReal (|z.2.1 * z.1.val (Fin.last h)| / ‖polarPoint z‖) * _ = _
    simp only [hn, hpr, abs_mul, abs_of_pos hr, mul_div_cancel_left₀ _ hr.ne', smul_smul, A, W]
    by_cases hx : z.2.1 < 1 <;> simp [indicator, hr, hx, hr.ne']
  have hcart : (∫⁻ x, B x) = (∫⁻ u, A u ∂(volume : Measure (Space (h+1))).toSphere) * C := by
    rw [← (polarPoint_preserves h).lintegral_comp_emb (polarPoint_embedding h) B]
    simp only [hrad, polarMeasure, lintegral_prod_mul hA.aemeasurable hW.aemeasurable, hC]
  have hlast (t : ℝ) (y : Fin h → ℝ) : (lastChart h (t,y)) (Fin.last h) = t :=
    (Fin.last h).insertNth_apply_same (α := fun _ ↦ ℝ) t y
  have hpr (t : ℝ) (y : Fin h → ℝ) : angularProjection (lastChart h (t,y)) = y := by
    funext i
    change (Fin.last h).insertNth (α := fun _ ↦ ℝ) t y i.castSucc = y i
    rw [← Fin.succAbove_last_apply i, Fin.insertNth_apply_succAbove]
  let G (y : Fin h → ℝ) (r : ℝ) := (Ioo (0 : ℝ) 1).indicator (fun t ↦ F (t⁻¹ • y)) r
  have hG : Measurable (Function.uncurry G) := by
    change Measurable ((Prod.snd ⁻¹' Ioo (0 : ℝ) 1).indicator (fun z : (Fin h → ℝ) × ℝ ↦ F (z.2⁻¹ • z.1)))
    exact (hF.comp (measurable_snd.inv.smul measurable_fst)).indicator (measurable_snd measurableSet_Ioo)
  have hbound : (∫⁻ x, B x) ≤ 2 * ∫⁻ y, F y := by
    rw [← (lastChart_preserves h).lintegral_comp_emb (lastChart h).measurableEmbedding B]
    rw [show (volume : Measure (ℝ × (Fin h → ℝ))) = volume.prod volume from rfl,
      lintegral_prod_symm (fun a ↦ B (lastChart h a)) (hB.comp (lastChart h).measurable).aemeasurable]
    calc
      _ ≤ ∫⁻ y : Fin h → ℝ, 2 * ∫⁻ r, G y r := by
        apply lintegral_mono
        intro y
        simpa only [B, hlast, lastChart_norm, hpr, G] using radius_lintegral ‖WithLp.toLp 2 y‖ (G y)
      _ = 2 * ∫⁻ r : ℝ, ∫⁻ y, G y r := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_lintegral_swap hG.aemeasurable]
      _ ≤ 2 * ∫⁻ y, F y := by
        gcongr
        calc
          _ ≤ ∫⁻ r : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ ∫⁻ y, F y) r := by
            apply lintegral_mono
            intro r
            by_cases hr : r ∈ Ioo (0 : ℝ) 1
            · simpa only [G, indicator_of_mem hr] using contraction_lintegral F hF hr
            · simp [G, hr]
          _ = _ := by simp [lintegral_indicator measurableSet_Ioo, Real.volume_Ioo]
  have hc' : C * ((h+1 : ℕ) : ℝ≥0∞) = 1 := by
    dsimp [C]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
  rw [hcart] at hbound
  have he := mul_le_mul_left (a := ((h+1 : ℕ) : ℝ≥0∞)) hbound
  change (∫⁻ u, A u ∂_) ≤ _
  calc
    _ = ((∫⁻ u, A u ∂(volume : Measure (Space (h+1))).toSphere) * C) * ((h+1 : ℕ) : ℝ≥0∞) := by rw [mul_assoc, hc', mul_one]
    _ ≤ (2 * ∫⁻ y, F y) * ((h+1 : ℕ) : ℝ≥0∞) := he
    _ = _ := by ac_rfl

end ShallowSobolev
