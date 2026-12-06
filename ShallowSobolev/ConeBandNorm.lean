module

public import ShallowSobolev.CarrierLift
public import ShallowSobolev.AngularMeasure

/-! # Uniform norm of a band of angular and offset modes

The one-dimensional Bernstein bound is applied after fixing the normal. The
angular window and the offset chart then compare the resulting integral with
the squared norm of the original polynomial on the product torus.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial FourierTransform Set Metric
open scoped ENNReal Real

namespace ShallowSobolev

/-- Inserting the offset after the angular coordinates. -/
def angleOffset {h : ℕ} (θ : UnitAddTorus (Fin h)) (t : UnitAddCircle) : UnitAddTorus (Fin (h+1)) :=
  (Fin.last h).insertNth (α := fun _ ↦ UnitAddCircle) t θ

theorem continuous_angleOffset (h : ℕ) :
    Continuous (fun z : UnitAddTorus (Fin h) × UnitAddCircle ↦ angleOffset z.1 z.2) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [angleOffset, Fin.insertNth_apply_same] using continuous_snd (X := UnitAddTorus (Fin h)) (Y := UnitAddCircle)
  · simp only [angleOffset, ← Fin.succAbove_last_apply j, Fin.insertNth_apply_succAbove]
    exact (continuous_apply j).comp continuous_fst

theorem angleOffset_preserves (h : ℕ) :
    MeasurePreserving (fun z : UnitAddTorus (Fin h) × UnitAddCircle ↦ angleOffset z.1 z.2)
      ((torusMeasure h).prod AddCircle.haarAddCircle) (torusMeasure (h+1)) := by
  have : IsProbabilityMeasure (torusMeasure h) := by dsimp [torusMeasure]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) ↦ UnitAddCircle) (Fin.last h)
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (h+1) ↦ AddCircle.haarAddCircle) (Fin.last h)).symm e
  exact hp.comp (Measure.measurePreserving_swap (μ := torusMeasure h) (ν := AddCircle.haarAddCircle))

private theorem angle_half_period {U : UnitAddCircle → ℝ} (hc : Continuous U) (hn : ∀ t, 0 ≤ U t) :
    (∫ t in (0:ℝ)..Real.pi, U ((t/(2*Real.pi):ℝ):UnitAddCircle)) ≤
      (2*Real.pi) * ∫ t, U t ∂AddCircle.haarAddCircle := by
  let c := 2*Real.pi
  have hp : 0 < c := by dsimp [c]; positivity
  let f (x : ℝ) := U (x:UnitAddCircle)
  have hf : Continuous f := hc.comp (by fun_prop)
  have ha : Real.pi/c = 1/2 := by dsimp [c]; field_simp
  change (∫ t in (0:ℝ)..Real.pi, f (t/c)) ≤ _
  rw [intervalIntegral.integral_comp_div f hp.ne', zero_div, ha, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  calc
    _ ≤ ∫ t in (0:ℝ)..1, f t := intervalIntegral.integral_mono_interval le_rfl (by norm_num)
      (by norm_num) (ae_of_all _ fun x ↦ hn _) (hf.intervalIntegrable ..)
    _ = _ := by
      have hm := AddCircle.measurePreserving_mk 1 0
      have he := integral_map hm.aemeasurable (hc.aestronglyMeasurable (μ := Measure.map _ _))
      rw [hm.map_eq, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, zero_add] at he
      simpa only [intervalIntegral.integral_of_le zero_le_one] using he.symm

theorem angular_offset_energy {h : ℕ} (P : UnitNormal h → ℝ[X])
    {U : UnitAddTorus (Fin (h+1)) → ℝ} (hc : Continuous U)
    (he : ∀ (u : UnitNormal h) (t : ℝ), (P u).eval (Real.cos t) =
      U (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle))) :
    (∫⁻ u : UnitNormal h, ENNReal.ofReal ((lastAngularWindow u)^2) * ENNReal.ofReal (angleEnergy (P u))
        ∂(volume : Measure (Space (h+1))).toSphere) ≤
      (ENNReal.ofReal (2*Real.pi) * ((2 * (h+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi)^h)) *
      ∫⁻ z, ENNReal.ofReal ((U z)^2) ∂torusMeasure (h+1) := by
  let G (z : UnitAddTorus (Fin h) × UnitAddCircle) := ENNReal.ofReal (U (angleOffset z.1 z.2)^2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (((hc.comp (continuous_angleOffset h)).pow 2).measurable)
  let H (θ : UnitAddTorus (Fin h)) := ∫⁻ t, G (θ,t) ∂AddCircle.haarAddCircle
  have hH : Measurable H := hG.lintegral_prod_right'
  have hi (u : UnitNormal h) : ENNReal.ofReal (angleEnergy (P u)) ≤ ENNReal.ofReal (2*Real.pi) * H (sphereAngles u) := by
    let g (t : UnitAddCircle) := U (angleOffset (sphereAngles u) t)^2
    have hg : Continuous g := (((hc.comp (continuous_angleOffset h)).pow 2).comp (continuous_const.prodMk continuous_id))
    have hn (t : UnitAddCircle) : 0 ≤ g t := sq_nonneg _
    have hh := angle_half_period hg hn
    unfold angleEnergy
    simp only [he]
    apply (ENNReal.ofReal_le_ofReal hh).trans_eq
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi),
      ofReal_integral_eq_lintegral_ofReal (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (.of_forall hn)]
  have hchart := sphereAngles_lintegral h hH
  have hw (u : UnitNormal h) : (lastAngularWindow u)^2 = (u.val (Fin.last h))^4 := by dsimp [lastAngularWindow]; ring
  have htotal : (∫⁻ θ, H θ ∂torusMeasure h) = ∫⁻ z, ENNReal.ofReal ((U z)^2) ∂torusMeasure (h+1) := by
    have : IsProbabilityMeasure (torusMeasure h) := by dsimp [torusMeasure]; infer_instance
    rw [← (angleOffset_preserves h).lintegral_comp (by fun_prop : Measurable fun z ↦ ENNReal.ofReal ((U z)^2))]
    exact (lintegral_prod G hG.aemeasurable).symm
  calc
    _ ≤ ∫⁻ u : UnitNormal h, ENNReal.ofReal (2*Real.pi) * (ENNReal.ofReal ((u.val (Fin.last h))^4) * H (sphereAngles u))
          ∂(volume : Measure (Space (h+1))).toSphere := by
      apply lintegral_mono
      intro u
      change ENNReal.ofReal ((lastAngularWindow u)^2) * _ ≤ _
      rw [hw u]
      simpa only [mul_left_comm] using mul_le_mul_right (hi u) (ENNReal.ofReal ((u.val (Fin.last h))^4))
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by rw [mul_assoc, ← htotal]; exact mul_le_mul_right hchart _

theorem profile_deriv_norm {p : ℕ} {z : ℝ → ℂ} {v : ℝ → ℝ} (c : ℝ)
    (hv : ContDiff ℝ p v) (hc : HasCompactSupport v)
    (he : ∀ b, z b = (c:ℂ) * (((deriv^[p]) v b : ℝ):ℂ)) (r : ℝ) :
    ‖𝓕 z r‖^2 = c^2 * ((2*Real.pi)^(2*p) * |r|^(2*p) * ‖𝓕 (fun b ↦ (v b:ℂ)) r‖^2) := by
  rw [funext he, fourier_line_scale]
  rw [norm_mul, offset_derivative_fourier_norm p hv hc r]
  simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs c, Nat.mul_comm 2 p, pow_mul]

/-- The squared spatial norm of a supported polynomial test is controlled by
the squared torus norm of its angular and offset data, uniformly over the whole
band. Only the offset frequency Q enters the constant raised to the rate. -/
theorem cone_band_norm (h p L N : ℕ) (hp : p ≤ L) (hL : N ≤ L)
    (hN : 2*p+h ≤ 2*N) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℕ) (P : UnitNormal h → ℝ[X]) (U : UnitAddTorus (Fin (h+1)) → ℝ)
      (z : Space (h+1) → ℂ), Continuous U → (∀ u, (P u).natDegree ≤ Q) →
      (∀ (u : UnitNormal h) (t : ℝ), (P u).eval (Real.cos t) =
        U (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle))) →
      (∀ u b, radonProfile u z b = (lastAngularWindow u:ℂ) *
        (((deriv^[p]) (weightedOffset (L+1/2) (P u)) b : ℝ):ℂ)) →
      ∀ (hz : Integrable z) (hm : MemLp z 2 volume),
        (globalNorm 0 (hm.toLp z))^2 ≤ ENNReal.ofReal (K * ((Q:ℝ)+1)^(2*p+h)) *
          ∫⁻ x, ENNReal.ofReal ((U x)^2) ∂torusMeasure (h+1) := by
  let M := 2*p+h
  let σ : ℝ := L+1/2
  have hσ {j : ℕ} (hj : j ≤ L) : (j:ℝ) < σ := by
    have hh : (j:ℝ) ≤ L := by exact_mod_cast hj
    dsimp [σ]; linarith
  obtain ⟨B,hB,H⟩ := weightedOffset_fourier_band N (hσ hL) (Nat.cast_nonneg M)
    (show (M:ℝ) ≤ 2*N by exact_mod_cast hN)
  let D := (2*Real.pi)^(2*p)
  let T := 2*Real.pi * (((2*(h+1):ℕ):ℝ)*(2*Real.pi)^h)
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨D*B*T, by positivity, fun Q P U z hU hQ hE hprof hz hm ↦ ?_⟩
  let C := D*B*((Q:ℝ)+1)^M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (u : UnitNormal h) : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (|r|^h * ‖𝓕 (radonProfile u z) r‖^2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal ((lastAngularWindow u)^2) * ENNReal.ofReal (angleEnergy (P u))) := by
    let v := weightedOffset σ (P u)
    have hv : ContDiff ℝ p v := ((contDiff_positivePower p (hσ hp)).comp
      (contDiff_const.sub (contDiff_id.pow 2))).mul (by exact_mod_cast (P u).contDiff_aeval p)
    have hk : HasCompactSupport v := compact_weightedOffset (by dsimp [σ]; positivity) _
    let f (x : ℝ) : ℂ := v x
    let g (r : ℝ) := (1+|r|)^(M:ℝ) * ‖𝓕 f r‖^2
    have hg (r : ℝ) : 0 ≤ g r := by dsimp [g]; positivity
    obtain ⟨hi,he⟩ := H Q (P u) (hQ u)
    have hab (r : ℝ) : |r|^M ≤ (1+|r|)^(M:ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) M
    let c := D*(lastAngularWindow u)^2
    have hc : 0 ≤ c := mul_nonneg hD.le (sq_nonneg _)
    calc
      _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (c*g r) := by
        apply lintegral_mono
        intro r
        apply ENNReal.ofReal_le_ofReal
        rw [profile_deriv_norm (lastAngularWindow u) hv hk (hprof u) r]
        calc
          _ = c * (|r|^M * ‖𝓕 f r‖^2) := by dsimp only [c,D,M,f]; rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hab r) (sq_nonneg _)) hc
      _ ≤ ∫⁻ r, ENNReal.ofReal (c*g r) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (c * ∫ r, g r) := (ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
        (.of_forall fun r ↦ mul_nonneg hc (hg r))).symm.trans (by rw [integral_const_mul])
      _ ≤ ENNReal.ofReal (c * (B*((Q:ℝ)+1)^M * angleEnergy (P u))) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hc
        simpa only [g,f,v,Real.rpow_natCast] using! he
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC]
        congr 1; dsimp [C,c]; ring
  have hTval : ENNReal.ofReal T = ENNReal.ofReal (2*Real.pi) *
      ((2 * (h+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi)^h) := by
    dsimp only [T]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [globalNorm_sq_radon 0 hz hm]
  simp only [Real.rpow_zero,one_mul]
  calc
    _ ≤ _ := lintegral_mono hr
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul_right (angular_offset_energy P hU hE) (ENNReal.ofReal C)).trans_eq (by
      rw [← hTval, ← mul_assoc, ← ENNReal.ofReal_mul hC]
      congr 2
      dsimp only [C,M]; ring)

end ShallowSobolev
