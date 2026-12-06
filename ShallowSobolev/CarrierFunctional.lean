module

public import ShallowSobolev.ChartResponse
public import ShallowSobolev.ConeError

/-! # Individual frequency responses of the radial target

Each summand is a bounded functional on the full torus. Its offset
Fourier support is contained in the two copies of a fixed interval
about the carrier. The sum retains the target's Sobolev normalization.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset UnitAddTorus
open scoped Real ENNReal

namespace ShallowSobolev

def carrierFunctional {h : ℕ} (k L r : ℕ) (v : UnitAddTorus (Fin (h+1)) → ℝ) : ℝ :=
  (-1:ℝ)^(k+1)*∫ t : criticalParameters h, lastAngularWindow t.1*offsetCarrier (2*L) r t.2*
    signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2) ∂criticalParameterMeasure h

theorem target_carrier_sum {h k : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (v : C(UnitAddTorus (Fin (h+1)),ℝ)) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    targetTorusResponse k L I q c v =
      c*(Real.sqrt I.card)⁻¹*∑ j ∈ I, ((q j:ℝ)^β)⁻¹*carrierFunctional k L (q j) v := by
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  let A (j : ℕ) := ((q j:ℝ)^β)⁻¹
  let G (j : ℕ) (t : criticalParameters h) := lastAngularWindow t.1*offsetCarrier (2*L) (q j) t.2*
    signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2)
  let C := c*(Real.sqrt I.card)⁻¹
  let sign := (-1:ℝ)^(k+1)
  have hi (j : ℕ) : Integrable (fun t ↦ A j*G j t) (criticalParameterMeasure h) := by
    have hl : Continuous (lastAngularWindow (h := h)) := ((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2
    exact parameter_integrable (continuous_const.mul (((hl.comp continuous_fst).mul ((offsetCarrier_continuous ..).comp continuous_snd)).mul
      ((signedOrbitAverage_continuous v.continuous).comp (continuous_parameter_angles h))))
  have he (t : criticalParameters h) : (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2)*
      (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2)) =
      C*(sign*(∑ j ∈ I, A j*G j t)) := by
    let W := lastAngularWindow t.1*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2)
    calc
      _ = c*sign*W*(criticalDensity h k I q t.2*positivePower (L+1/2) (1-t.2^2)) := by
        dsimp only [coneRidgeWindow,sign,W]
        field_simp
      _ = _ := by
        rw [criticalDensity_weight]
        dsimp only [C,G,W,A,β,L]
        simp only [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring
  have ht : targetTorusResponse k L I q c v=∫ t : criticalParameters h, C*(sign*(∑ j ∈ I, A j*G j t))
      ∂criticalParameterMeasure h := integral_congr_ae (.of_forall he)
  change targetTorusResponse k L I q c v=C*_
  rw [ht,integral_const_mul,integral_const_mul,integral_finsetSum _ (fun j _ ↦ hi j),Finset.mul_sum]
  congr 1; apply sum_congr rfl; intro j _
  rw [integral_const_mul]; change sign*(A j*_)=A j*(sign*_); ring

theorem carrierFunctional_mode_zero {h : ℕ} (k L r : ℕ) (v : Fin (h+1) → ℤ) (c : ℂ)
    (hd : r+4*L+2<(v (Fin.last h)).natAbs ∨ (v (Fin.last h)).natAbs+4*L+2<r) :
    carrierFunctional k L r (realFourierMode v c)=0 := by
  let m := (v (Fin.last h)).natAbs
  let A := if (∑ i, (v i).natAbs)%2=(k+1)%2 then c.re else 0
  let W (u : UnitNormal h) := A*∏ i : Fin h, (fourier (v i.castSucc) (sphereAngles u i)).re
  let F (u : UnitNormal h) := lastAngularWindow u*W u
  let G (b : ℝ) := offsetCarrier (2*L) r b*Real.cos (m*Real.arccos b)
  have hz : (∫ b in Ioc (-1:ℝ) 1, G b)=0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    exact offset_product_off_diagonal _ _ _ (by dsimp only [m]; omega)
  have he (t : criticalParameters h) : lastAngularWindow t.1*offsetCarrier (2*L) r t.2*
      signedOrbitAverage (k+1) (realFourierMode v c) (nodeAngles t.1.val t.2)=F t.1*G t.2 := by
    have H := signedOrbitAverage_expansion ({0}:Finset ℕ) (k+1) (fun _ ↦ v) (fun _ ↦ c) (nodeAngles t.1.val t.2)
    simp only [sum_singleton] at H
    change signedOrbitAverage (k+1) (realFourierMode v c) _ = A*∏ i, _ at H
    rw [H,nodeAngles_eq_chart,Fin.prod_univ_castSucc]
    have hu (i : Fin h) : angleOffset (sphereAngles t.1) (unitAngle t.2) i.castSucc=sphereAngles t.1 i := by
      rw [angleOffset,← Fin.succAbove_last_apply i,Fin.insertNth_apply_succAbove]
    have hh : (fourier (v (Fin.last h)) (unitAngle t.2)).re=Real.cos (m*Real.arccos t.2) := by
      rw [unitAngle,fourier_coe_apply]
      have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
      rw [show 2*(Real.pi:ℂ)*Complex.I*((v (Fin.last h)):ℂ)*((Real.arccos t.2/(2*Real.pi):ℝ):ℂ)/↑(1:ℝ) =
        (((v (Fin.last h):ℝ)*Real.arccos t.2:ℝ):ℂ)*Complex.I by push_cast; field_simp,Complex.exp_ofReal_mul_I_re]
      dsimp only [m]
      cases v (Fin.last h) with
      | ofNat n => simp
      | negSucc n => simp only [Int.cast_negSucc,Int.natAbs_negSucc,neg_mul,Real.cos_neg]
    simp only [hu]
    simp only [angleOffset,Fin.insertNth_apply_same,hh,F,W,G]; ring
  rw [carrierFunctional,show (∫ t : criticalParameters h, _ ∂criticalParameterMeasure h)=∫ t : criticalParameters h,
    F t.1*G t.2 ∂criticalParameterMeasure h from integral_congr_ae (.of_forall he),
    criticalParameterMeasure,integral_prod_mul,hz,mul_zero,mul_zero]

/-- Domination of the actual parameter measure in all angular and offset
coordinates, with a single angular window in the pairing. -/
theorem parameter_angles_lintegral (h : ℕ) (f : UnitAddTorus (Fin (h+1)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t : criticalParameters h, ENNReal.ofReal (lastAngularWindow t.1)*f (nodeAngles t.1.val t.2)
      ∂criticalParameterMeasure h) ≤
      ((2*(h+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (2*Real.pi)^(h+1))*∫⁻ x, f x ∂torusMeasure (h+1) := by
  let c := ENNReal.ofReal (2*Real.pi)
  let S (θ : UnitAddTorus (Fin h)) := ∫⁻ b, f (angleOffset θ b) ∂AddCircle.haarAddCircle
  have hs : Measurable S := (hf.comp (continuous_angleOffset h).measurable).lintegral_prod_right'
  have hl : Continuous (lastAngularWindow (h := h)) := ((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2
  have ht : Measurable (fun t : criticalParameters h ↦ ENNReal.ofReal (lastAngularWindow t.1)*f (nodeAngles t.1.val t.2)) :=
    ((hl.comp continuous_fst).measurable.ennreal_ofReal).mul (hf.comp (continuous_parameter_angles h).measurable)
  rw [criticalParameterMeasure,lintegral_prod _ ht.aemeasurable]
  calc
    _ ≤ ∫⁻ u : UnitNormal h, c*(ENNReal.ofReal (lastAngularWindow u)*S (sphereAngles u)) ∂(volume : Measure (Space (h+1))).toSphere := by
      apply lintegral_mono; intro u
      change (∫⁻ b in Ioc (-1:ℝ) 1, ENNReal.ofReal (lastAngularWindow u)*f (nodeAngles u.val b))≤c*(ENNReal.ofReal (lastAngularWindow u)*S (sphereAngles u))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm]
      simp only [nodeAngles_eq_chart]
      exact mul_le_mul_right (offset_angle_lintegral _ (hf.comp ((continuous_angleOffset h).comp
        (continuous_const.prodMk continuous_id)).measurable)) _
    _ ≤ c*(((2*(h+1:ℕ):ℝ≥0∞)*c^h)*∫⁻ θ, S θ ∂torusMeasure h) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_right
      simpa only [lastAngularWindow,show 1+1=2 by decide,sq_abs] using sphereAngles_pow_lintegral h 1 hs
    _ = _ := by
      have he : (∫⁻ θ, S θ ∂torusMeasure h)=∫⁻ x, f x ∂torusMeasure (h+1) := by
        rw [← (angleOffset_preserves h).lintegral_comp hf]
        exact (lintegral_prod _ ((hf.comp (continuous_angleOffset h).measurable).aemeasurable)).symm
      rw [he,pow_succ]; dsimp only [c]; ring

private theorem average_integral {d : ℕ} (V : UnitAddTorus (Fin d) → ℝ) (hV : Continuous V) :
    (∫ x, orbitAverage V x ∂torusMeasure d)=∫ x, V x ∂torusMeasure d := by
  let μ := torusMeasure d
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  have H (g : NodeSymmetry d) : (∫ x, V (reflectedPoint g x) ∂μ)=∫ x, V x ∂μ := by
    have hp := reflectedPoint_preserves g
    rw [← integral_map hp.measurable.aemeasurable hV.aestronglyMeasurable,hp.map_eq]
  simp only [orbitAverage,smul_eq_mul,integral_const_mul]
  rw [integral_finsetSum (μ := μ) (f := fun g x ↦ V (reflectedPoint g x)) _ (fun g _ ↦ (hV.comp (reflectedPoint_continuous g)).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _))]
  simp only [H,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  rfl

/-- This bound applies to the heavy diagonal after the tilt, where the
available estimate is an integral of the rank deficit. -/
theorem carrierFunctional_abs_le {h : ℕ} (k L r : ℕ) (v : UnitAddTorus (Fin (h+1)) → ℝ) (hv : Continuous v) :
    |carrierFunctional k L r v| ≤ (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)*∫ x, |v x| ∂torusMeasure (h+1) := by
  let θ (t : criticalParameters h) := nodeAngles t.1.val t.2
  let w (t : criticalParameters h) := lastAngularWindow t.1
  let V := orbitAverage (fun x ↦ |v x|)
  let S := signedOrbitAverage (k+1) v
  let C := (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)
  have hw : Continuous w := (((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2).comp continuous_fst
  have hw0 (t) : 0≤w t := sq_nonneg _
  have hθ : Continuous θ := continuous_parameter_angles h
  have hV : Continuous V := orbitAverage_continuous hv.abs
  have hV0 (x) : 0≤V x := mul_nonneg (by positivity) (sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hS : Continuous S := signedOrbitAverage_continuous hv
  have hs (x) : |S x|≤V x := by
    dsimp only [S,V,signedOrbitAverage,orbitAverage,smul_eq_mul]
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(Fintype.card (NodeSymmetry (h+1)):ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact sum_le_sum fun g _ ↦ by cases g.2 <;> simp
  let μ := criticalParameterMeasure h
  let F (t : criticalParameters h) := w t*offsetCarrier (2*L) r t.2*S (θ t)
  let G (t : criticalParameters h) := w t*V (θ t)
  have hf : Continuous F := (hw.mul ((offsetCarrier_continuous ..).comp continuous_snd)).mul (hS.comp hθ)
  have hg : Continuous G := hw.mul (hV.comp hθ)
  have hG (t) : 0≤G t := mul_nonneg (hw0 t) (hV0 _)
  have hb : |∫ t, F t ∂μ|≤∫ t, G t ∂μ := by
    apply abs_integral_le_integral_abs.trans (integral_mono (parameter_integrable hf.abs) (parameter_integrable hg) ?_)
    intro t
    simp only [F,G,abs_mul,abs_of_nonneg (hw0 t)]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw0 t) (offsetCarrier_bound ..)) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hs _) (hw0 t))
  have hμ : (∫ t, G t ∂μ)≤C*∫ x, V x ∂torusMeasure (h+1) := by
    let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by dsimp [C]; positivity) (integral_nonneg hV0))).mp
    rw [ofReal_integral_eq_lintegral_ofReal (parameter_integrable hg) (.of_forall hG),
      ENNReal.ofReal_mul (by dsimp [C]; positivity),ofReal_integral_eq_lintegral_ofReal
        (hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (.of_forall hV0)]
    simp only [G,ENNReal.ofReal_mul (hw0 _)]
    have HH := parameter_angles_lintegral h (fun x ↦ ENNReal.ofReal (V x)) hV.measurable.ennreal_ofReal
    convert HH using 2
    dsimp only [C]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by norm_num)]
    simp [ENNReal.ofReal_add (Nat.cast_nonneg h) zero_le_one]
  change |(-1:ℝ)^(k+1)*(∫ t, F t ∂μ)|≤_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (hb.trans hμ).trans_eq (by rw [show (∫ x, V x ∂torusMeasure (h+1))=_ from average_integral _ hv.abs])

end ShallowSobolev
