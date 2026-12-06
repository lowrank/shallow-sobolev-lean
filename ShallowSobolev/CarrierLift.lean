module

public import ShallowSobolev.ProfileEnergy
public import ShallowSobolev.AngularModes
public import ShallowSobolev.CarrierEnergy

/-! # The single-frequency spatial target

The separated carrier has an actual real density on the ball. Its L² norm
comes from a positive angular mass and a positive-ray Fourier moment.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set FourierTransform Polynomial
open scoped ENNReal Real InnerProductSpace

namespace ShallowSobolev

theorem SupportedProfile.realize_real {h : ℕ} {G : UnitNormal h → ℝ → ℝ}
    (H : SupportedProfile (fun u b ↦ (G u b : ℂ))) :
    ∃ z : Space (h+1) → ℝ, Continuous z ∧ HasCompactSupport z ∧ (∀ x, 1 < ‖x‖ → z x = 0) ∧
      ∀ u b, radonProfile u (fun x ↦ (z x : ℂ)) b = (G u b : ℂ) := by
  obtain ⟨f, hf, hc, hzero, hG⟩ := H
  refine ⟨fun x ↦ (f x).re, Complex.continuous_re.comp hf, hc.comp_left (g := Complex.reCLM) rfl,
    fun x hx ↦ by change (f x).re = 0; rw [hzero x hx]; rfl, fun u b ↦ ?_⟩
  have hi := integrable_supported_slice hf hzero u b
  change (∫ y : Fin h → ℝ, ((f (sliceChart u (b,y))).re : ℂ)) = _
  rw [integral_complex_ofReal]
  apply congrArg Complex.ofReal
  rw [← RCLike.re_eq_complex_re, integral_re hi]
  simpa only [radonProfile, RCLike.re_eq_complex_re, Complex.ofReal_re] using
    congrArg Complex.re (hG u b)

theorem supported_real_extends {d : ℕ} {z : Space d → ℝ} (hz : Continuous z)
    (hc : HasCompactSupport z) (hzero : ∀ x, 1 < ‖x‖ → z x = 0) :
    let f (x : Space d) : ℂ := z x
    let Z := (memLp_ball hz 1).toLp z
    let F := ((Complex.continuous_ofReal.comp hz).memLp_of_hasCompactSupport (μ := volume) (p := 2)
      (hc.comp_left (g := Complex.ofRealCLM) rfl)).toLp f
    Extends F Z ∧ globalNorm 0 F = ENNReal.ofReal ‖Z‖ := by
  let f (x : Space d) : ℂ := z x
  have hfm : MemLp f 2 volume := (Complex.continuous_ofReal.comp hz).memLp_of_hasCompactSupport
    (hc.comp_left (g := Complex.ofRealCLM) rfl)
  let F := hfm.toLp f
  let Z := (memLp_ball hz 1).toLp z
  have he : F =ᵐ[volume] f := hfm.coeFn_toLp
  have hr : (Z : Space d → ℝ) =ᵐ[ballVolume d] z := MemLp.coeFn_toLp _
  change Extends F Z ∧ globalNorm 0 F = ENNReal.ofReal ‖Z‖
  refine ⟨⟨he.mono (fun x hx ↦ by simp [hx,f]), ?_⟩, ?_⟩
  · filter_upwards [hr, ae_restrict_of_ae (s := ball 0 1) he] with x hx hy using by rw [hy]; exact hx
  have hzext : (ball (0 : Space d) 1).indicator z =ᵐ[volume] z := by
    have hnull := Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space d)) 0 one_ne_zero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    by_cases hb : x ∈ ball (0 : Space d) 1
    · exact indicator_of_mem hb _
    · have hge : 1 ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hb)
      have hne : ‖x‖ ≠ 1 := by simpa only [mem_compl_iff, mem_sphere, dist_zero_right] using hx
      simp [hb, hzero x (lt_of_le_of_ne hge hne.symm)]
  calc
    globalNorm 0 F = eLpNorm (𝓕 F : Extension d) 2 volume := by simp [globalNorm]
    _ = eLpNorm F 2 volume := by simp only [← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq]
    _ = eLpNorm f 2 volume := eLpNorm_congr_ae he
    _ = eLpNorm z 2 volume := eLpNorm_congr_norm_ae hfm.aestronglyMeasurable hz.aestronglyMeasurable
      (.of_forall fun x ↦ Complex.norm_real (z x))
    _ = eLpNorm z 2 (ballVolume d) := by
      rw [ballVolume, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        eLpNorm_congr_ae hzext]
    _ = _ := by rw [← eLpNorm_congr_ae hr, ofReal_norm]; exact (Lp.enorm_def Z).symm

def lastAngularWindow {h : ℕ} (u : UnitNormal h) : ℝ := (u.val (Fin.last h))^2

private theorem continuous_lastAngularWindow (h : ℕ) : Continuous (lastAngularWindow (h := h)) :=
  (((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2)

def carrierMass (h p : ℕ) := (2*Real.pi)^(2*p) *
  ∫ u : UnitNormal h, (lastAngularWindow u)^2 ∂(volume : Measure (Space (h+1))).toSphere

theorem carrierMass_pos (h p : ℕ) : 0 < carrierMass h p := by
  apply mul_pos (by positivity)
  let v := EuclideanSpace.single (Fin.last h) (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single]
  let u : UnitNormal h := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  apply ((continuous_lastAngularWindow h).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := u) (HasCompactSupport.of_compactSpace _)
  · exact fun _ ↦ sq_nonneg _
  · simp [u,v,lastAngularWindow, EuclideanSpace.single]

theorem carrier_angleEnergy_le (q : ℕ) :
    angleEnergy (Polynomial.Chebyshev.T ℝ (q:ℤ)) ≤ Real.pi := by
  unfold angleEnergy
  simp only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  calc
    _ ≤ ∫ t in (0:ℝ)..Real.pi, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le
        (by apply Continuous.intervalIntegrable; fun_prop) (continuous_const.intervalIntegrable ..)
      intro t _
      nlinarith only [Real.sin_sq_add_cos_sq ((q:ℝ)*t), sq_nonneg (Real.sin ((q:ℝ)*t))]
    _ = _ := by simp

private theorem ray_weight {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (r : ℝ) :
    (1+r^2)^s * |r|^M ≤ (1+|r|)^(2*s+M) := by
  have h : 1+r^2 ≤ (1+|r|)^2 := by nlinarith [abs_nonneg r, sq_abs r]
  have hh : (1+|r|)^(2*s) = ((1+|r|)^2)^s := Real.rpow_natCast_mul (by positivity) 2 s
  rw [Real.rpow_add (by positivity), Real.rpow_natCast, hh]
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) h hs) (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)
    (by positivity) (by positivity)

private theorem carrier_line_upper {L M N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hL : N ≤ L)
    (hN : 2*s+M ≤ 2*N) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal ((1+r^2)^s * |r|^M *
        ‖𝓕 (fun b : ℝ ↦ (offsetCarrier L q b : ℂ)) r‖^2)) ≤
        ENNReal.ofReal (C * (q:ℝ)^(2*s+M)) := by
  let a := 2*s+M
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨B, hB, H⟩ := weightedOffset_fourier_band N
    (show (N:ℝ) < (L:ℝ)+1/2 by
      have hl : (N:ℝ) ≤ L := by exact_mod_cast hL
      linarith) ha hN
  refine ⟨B*2^a*Real.pi, by positivity, fun q hq ↦ ?_⟩
  let f (b : ℝ) : ℂ := offsetCarrier L q b
  obtain ⟨hi, he⟩ := H q (Polynomial.Chebyshev.T ℝ (q:ℤ)) (by simp [Polynomial.Chebyshev.natDegree_T])
  rw [← offsetCarrier_eq_weightedOffset] at hi he
  let W (r : ℝ) := (1+|r|)^a * ‖𝓕 f r‖^2
  have hW (r : ℝ) : 0 ≤ W r := by dsimp [W]; positivity
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (W r) := by
      apply lintegral_mono
      intro r
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (ray_weight hs M r) (sq_nonneg _)
    _ ≤ ∫⁻ r, ENNReal.ofReal (W r) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ r, W r) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall hW)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply he.trans
      have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
      calc
        _ ≤ B * (2*(q:ℝ))^a * Real.pi := by
          apply mul_le_mul _ (carrier_angleEnergy_le q) (by unfold angleEnergy; exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ ↦ sq_nonneg _)) (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ha) hB.le
        _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Nat.cast_nonneg q)]; ring

/-- For each allowed frequency, one real ball target simultaneously satisfies
the lower L² estimate, the upper whole-space Sobolev estimate, and the exact
response to each neuron. All comparison constants are uniform in q. -/
theorem singleFrequencyCarrier {h k L N : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (hwin : (h:ℝ)/2+(k+1:ℕ) < L+1/2) (hL : 2*(k+1)+h ≤ L) (hLN : N ≤ L)
    (hN : 2*s+(2*(k+1)+h : ℕ) ≤ 2*N) :
    let t := ((2*(k+1)+h : ℕ):ℝ)/2
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ q : ℕ, 2*L+4 ≤ q → (q+(k+1))%2 = 0 →
      ∃ Z : Target (h+1), ∃ F : Extension (h+1), Extends F Z ∧
        a * (q:ℝ)^t ≤ ‖Z‖ ∧ globalNorm s F ≤ ENNReal.ofReal (B * (q:ℝ)^(s+t)) ∧
        (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, Z⟫_ℝ = 0) ∧
        ∀ (u : UnitNormal h) (b : ℝ), ⟪ridgeProfile k u b, Z⟫_ℝ =
          lastAngularWindow u * ((-1:ℝ)^(k+1) * k.factorial * offsetCarrier L q b) := by
  let p := k+1
  let M := 2*p+h
  let t := (M:ℝ)/2
  have hM : 2 ≤ M := by dsimp [M,p]; omega
  obtain ⟨c, hc, hlow⟩ := carrier_ray_moment_lower L M hM hL
  obtain ⟨C, hC, hupper⟩ := carrier_line_upper (M := M) hs hLN hN
  let D := carrierMass h p
  have hD : 0 < D := carrierMass_pos h p
  refine ⟨Real.sqrt (D*c), Real.sqrt (D*C), by positivity, by positivity, fun q hq hpq ↦ ?_⟩
  let a : Fin h → ℕ := fun _ ↦ 0
  have he (u : UnitNormal h) : angularCarrier a u = lastAngularWindow u := by simp [angularCarrier,a,lastAngularWindow]
  have ha := angularSpace_supported (p := p) (m := q) hwin
    (by simpa [a] using (show 2+2*L+2 ≤ q by omega))
    (by simpa [a, p] using hpq.symm) (angularCarrier_mem a)
  let v := offsetCarrier L q
  have hdata : SupportedProfile (h := h) (fun u b ↦ ((lastAngularWindow u * ((deriv^[p]) v b) : ℝ):ℂ)) := by
    simpa only [he, v, Complex.ofReal_mul] using ha
  obtain ⟨z, hz, hzk, hzero, hprof⟩ := hdata.realize_real
  let f (x : Space (h+1)) : ℂ := z x
  have hfc : Continuous f := Complex.continuous_ofReal.comp hz
  have hfk : HasCompactSupport f := hzk.comp_left (g := Complex.ofRealCLM) rfl
  have hm : MemLp f 2 volume := hfc.memLp_of_hasCompactSupport hfk
  have hi : Integrable f := hfc.integrable_of_hasCompactSupport hfk
  let Z : Target (h+1) := (memLp_ball hz 1).toLp z
  let F := hm.toLp f
  have hext : Extends F Z ∧ globalNorm 0 F = ENNReal.ofReal ‖Z‖ := supported_real_extends hz hzk hzero
  have hpr (u : UnitNormal h) (b : ℝ) : radonProfile u f b = (lastAngularWindow u : ℂ) * ((((deriv^[p]) v b):ℝ):ℂ) := by
    simpa only [Complex.ofReal_mul] using hprof u b
  have hreg : ContDiff ℝ p v := by
    dsimp only [v]; rw [offsetCarrier_eq_weightedOffset]
    have hh : (p:ℝ) < (L:ℝ)+1/2 := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) h]
    exact ((contDiff_positivePower _ hh).comp (contDiff_const.sub (contDiff_id.pow 2))).mul
      (by exact_mod_cast (Polynomial.Chebyshev.T ℝ (q:ℤ)).contDiff_aeval p)
  have hvk : HasCompactSupport v := by
    dsimp only [v]; rw [offsetCarrier_eq_weightedOffset]; exact compact_weightedOffset (by positivity) _
  have hnorm := fun r ↦ globalNorm_sq_separated r (continuous_lastAngularWindow h) hreg hvk hi hm hpr
  let W (r : ℝ) := |r|^M * ‖𝓕 (fun b : ℝ ↦ (v b:ℂ)) r‖^2
  have hl : c * (q:ℝ)^M ≤ ∫ r in Ioi (0:ℝ), W r := hlow q (by omega)
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hWn (r : ℝ) : 0 ≤ W r := by dsimp [W]; positivity
  have hWi : IntegrableOn W (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at hl
    linarith only [hl, mul_pos hc (pow_pos hq₀ M)]
  have hlb : ENNReal.ofReal (D*c*(q:ℝ)^M) ≤ (globalNorm 0 F)^2 := by
    rw [hnorm 0]
    simp only [Real.rpow_zero, one_mul]
    rw [mul_assoc, ENNReal.ofReal_mul hD.le]
    apply mul_le_mul_right
    exact (ENNReal.ofReal_le_ofReal hl).trans_eq (ofReal_integral_eq_lintegral_ofReal hWi (.of_forall hWn))
  have hub : (globalNorm s F)^2 ≤ ENNReal.ofReal (D*C*(q:ℝ)^(2*s+M)) := by
    rw [hnorm s, mul_assoc, ENNReal.ofReal_mul hD.le]
    exact mul_le_mul_right (hupper q (by omega)) _
  have hsq₁ : (Real.sqrt (D*c) * (q:ℝ)^t)^2 = D*c*(q:ℝ)^M := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hq₀.le,
      show t*↑(2:ℕ) = (M:ℝ) by dsimp [t]; ring, Real.rpow_natCast]
  have hsq₂ : (Real.sqrt (D*C) * (q:ℝ)^(s+t))^2 = D*C*(q:ℝ)^(2*s+M) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hq₀.le]
    congr 2; dsimp [t]; ring
  rw [hext.2, ← ENNReal.ofReal_pow (norm_nonneg _), ← hsq₁] at hlb
  rw [← hsq₂, ENNReal.ofReal_pow (by positivity)] at hub
  have hsmall := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖Z‖)).mp hlb
  have hreal : realBallTest hfc = Z := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans ((MemLp.coeFn_toLp _).symm)
  have hn := realBallTest_of_chebyshev_data hk hwin hfc hfk (fun x hx ↦ by simp [f, hzero x hx]) hpr
  rw [hreal] at hn
  refine ⟨Z,F,hext.1, ?_, ?_, hn⟩
  · exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsmall
  · apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (2:ℕ))).mp
    simpa only [ENNReal.rpow_natCast] using hub

end ShallowSobolev
