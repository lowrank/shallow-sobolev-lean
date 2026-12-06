module

public import ShallowSobolev.TorusResponse
import Mathlib.MeasureTheory.Integral.Prod

/-! # The radial target in angle and offset coordinates

Combining the target and test windows doubles the integer window parameter.
The offset change of variables gives the even trigonometric weight used in
the diagonal pairing.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus Set Polynomial
open scoped Real InnerProductSpace

namespace ShallowSobolev

/-- All the offset frequencies of the critical target, including the fixed
window in the ridge evaluation. -/
theorem criticalDensity_weight (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (b : ℝ) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    criticalDensity h k I q b * positivePower (L+1/2) (1-b^2) =
      (Real.sqrt I.card)⁻¹ * ∑ i ∈ I, ((q i:ℝ)^β)⁻¹*offsetCarrier (2*L) (q i) b := by
  dsimp only
  rw [criticalDensity,normalizedEndpointDensity,endpointOffsetDensity,mul_assoc,Finset.sum_mul]
  congr 1
  apply sum_congr rfl; intro i _
  rw [offsetCarrier_eq_weightedOffset]
  simp only [weightedOffset,positivePower]
  let x := max (1-b^2) 0
  let L := criticalWindow (h+1) k
  have he : x^(L:ℝ)*x^((L:ℝ)+1/2) = x^(((2*L:ℕ):ℝ)+1/2) := by
    rw [← Real.rpow_add_of_nonneg (le_max_right _ _) (Nat.cast_nonneg _) (by positivity)]
    congr 1; push_cast; ring
  change _ * (x^(L:ℝ)*_) * x^((L:ℝ)+1/2) = _ * (x^(((2*L:ℕ):ℝ)+1/2)*_)
  rw [← he]; ring

theorem parameter_integrable {h : ℕ} {f : criticalParameters h → ℝ} (hf : Continuous f) :
    Integrable f (criticalParameterMeasure h) := by
  let σ := (volume : Measure (Space (h+1))).toSphere
  have H := hf.continuousOn.integrableOn_compact (μ := σ.prod (volume : Measure ℝ))
    (isCompact_univ.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
  have HE : criticalParameterMeasure h = (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioc (-1:ℝ) 1) := by
    simp only [criticalParameterMeasure,← Measure.prod_restrict,Measure.restrict_univ,σ]
  rw [HE]
  exact H.mono_set (Set.prod_mono_right Ioc_subset_Icc_self)

theorem continuous_parameter_angles (h : ℕ) : Continuous (fun t : criticalParameters h ↦ nodeAngles t.1.val t.2) := by
  simp_rw [nodeAngles_eq_chart]
  have hθ : Continuous (sphereAngles (h := h)) := continuous_pi (fun i ↦ continuous_unitAngle.comp
    ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtype_val))
  exact (continuous_angleOffset h).comp ((hθ.comp continuous_fst).prodMk (continuous_unitAngle.comp continuous_snd))

theorem targetTorusResponse_formula {h k : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (v : UnitAddTorus (Fin (h+1)) → ℝ) (hv : Continuous v) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    targetTorusResponse k L I q c v =
      c*(-1:ℝ)^(k+1)*(Real.sqrt I.card)⁻¹*
        ∫ u : UnitNormal h, lastAngularWindow u*(∫ t in (0:ℝ)..Real.pi,
          Real.sin t^(4*L+2)*(∑ i ∈ I, ((q i:ℝ)^β)⁻¹*Real.cos ((q i:ℝ)*t))*
          signedOrbitAverage (k+1) v (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle)))
          ∂(volume : Measure (Space (h+1))).toSphere := by
  dsimp only
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  let C := c*(-1:ℝ)^(k+1)*(Real.sqrt I.card)⁻¹
  let V := signedOrbitAverage (k+1) v
  let E (b : ℝ) := ∑ i ∈ I, ((q i:ℝ)^β)⁻¹*offsetCarrier (2*L) (q i) b
  let F (u : UnitNormal h) (b : ℝ) := E b*V (nodeAngles u.val b)
  have hE : Continuous E := continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (offsetCarrier_continuous ..))
  have hV : Continuous V := signedOrbitAverage_continuous hv
  have hF : Continuous (Function.uncurry F) := (hE.comp continuous_snd).mul (hV.comp (continuous_parameter_angles h))
  have hA : Continuous (lastAngularWindow (h := h)) :=
    ((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2
  have he (u : UnitNormal h) (b : ℝ) :
      (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q b)*
        (coneRidgeWindow k L u b*V (nodeAngles u.val b)) = C*(lastAngularWindow u*F u b) := by
    have H := criticalDensity_weight h k I q b
    change criticalDensity h k I q b * positivePower (L+1/2) (1-b^2) = (Real.sqrt I.card)⁻¹*E b at H
    dsimp only [C,F,coneRidgeWindow]
    rw [show c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q b *
        (lastAngularWindow u*((-1:ℝ)^(k+1)*k.factorial*positivePower (L+1/2) (1-b^2))*V (nodeAngles u.val b)) =
        c*(-1:ℝ)^(k+1)*(criticalDensity h k I q b*positivePower (L+1/2) (1-b^2))*
          (lastAngularWindow u*V (nodeAngles u.val b)) by field_simp,H]
    ring
  have hangle (u : UnitNormal h) : (∫ b in Ioc (-1:ℝ) 1, F u b) = ∫ t in (0:ℝ)..Real.pi,
      Real.sin t^(4*L+2)*(∑ i ∈ I, ((q i:ℝ)^β)⁻¹*Real.cos ((q i:ℝ)*t))*
      V (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle)) := by
    have hb : Continuous (fun b : ℝ ↦ nodeAngles u.val b) := by
      simp_rw [nodeAngles_eq_chart]
      exact (continuous_angleOffset h).comp ((continuous_const (y := sphereAngles u)).prodMk continuous_unitAngle)
    have hFu : Continuous (F u) := hE.mul (hV.comp hb)
    have H := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := Real.pi)
      (fun t _ ↦ Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn hFu
    rw [Real.cos_zero,Real.cos_pi,intervalIntegral.integral_symm (-1:ℝ) 1] at H
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    have H' : (∫ t in (0:ℝ)..Real.pi, F u (Real.cos t)*Real.sin t)=∫ b in (-1:ℝ)..1, F u b := by
      simpa only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,neg_inj] using H
    rw [← H']; apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le Real.pi_pos.le] at ht
    have hsq : 1-Real.cos t^2 = Real.sin t^2 := by linarith [Real.sin_sq_add_cos_sq t]
    simp only [F,E,offsetCarrier,hsq,Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ht),
      nodeAngles_eq_chart,unitAngle,Real.arccos_cos ht.1 ht.2]
    rw [show 4*L+2=(2*(2*L)+1)+1 by omega,pow_succ]
    simp only [Finset.mul_sum,Finset.sum_mul]; apply sum_congr rfl; intro i _; ring
  have hraw : targetTorusResponse k L I q c v =
      ∫ t : criticalParameters h, C*(lastAngularWindow t.1*F t.1 t.2) ∂criticalParameterMeasure h :=
    integral_congr_ae (.of_forall fun t ↦ he t.1 t.2)
  change targetTorusResponse k L I q c v = C*_
  rw [hraw]
  rw [integral_const_mul]
  congr 1
  rw [criticalParameterMeasure,integral_prod _ (parameter_integrable (f := fun t : criticalParameters h ↦ lastAngularWindow t.1*F t.1 t.2) ((hA.comp continuous_fst).mul hF))]
  simp only [integral_const_mul,hangle]
  rfl

end ShallowSobolev
