module

public import ShallowSobolev.ModulatedModes

/-! # Norm and neuron values of the modulated spatial test -/

@[expose] public noncomputable section

open MeasureTheory Polynomial UnitAddTorus Finset
open scoped ENNReal Real InnerProductSpace

namespace ShallowSobolev

theorem nodeAngles_eq_chart {h : ℕ} (u : UnitNormal h) (b : ℝ) :
    nodeAngles u.val b = angleOffset (sphereAngles u) (unitAngle b) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [nodeAngles,angleOffset]
  · have hj : ¬(j.castSucc.val+1 = h+1) := by simp only [Fin.val_castSucc]; omega
    simp only [nodeAngles, ite_eq_right hj]
    simp only [angleOffset, ← Fin.succAbove_last_apply j,
      Fin.insertNth_apply_succAbove, sphereAngles]

/-- A real spatial test for a finite trigonometric polynomial in the carrier
box. The constant in its norm bound is independent of the carrier and polynomial. -/
theorem modulated_spatial_test (h k L N : ℕ) (hk : 1 ≤ k) (hw : (h:ℝ)/2+(k+1:ℕ) < L+1/2)
    (hpL : k+1 ≤ L) (hNL : N ≤ L) (hN : 2*(k+1)+h ≤ 2*N) :
    let t := ((2*(k+1)+h : ℕ):ℝ)/2
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → (q+(k+1))%2=0 →
      ∀ {ι : Type} [Fintype ι] (n : ι → Fin (h+1) → ℤ) (c : ι → ℂ)
        (V : C(UnitAddTorus (Fin (h+1)),ℝ)),
      (∀ x, (V x : ℂ) = ∑ j, c j * mFourier (n j) x) →
      (∀ j, 2 + (∑ i, (n j i).natAbs) + 2*L+2 ≤ q) →
      ∃ Z : Target (h+1),
        ‖Z‖ ≤ C * (q:ℝ)^t * Real.sqrt (∫ x, (V x)^2 ∂torusMeasure (h+1)) ∧
        (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, Z⟫_ℝ = 0) ∧
        ∀ (u : UnitNormal h) (b : ℝ), |b| ≤ 1 → ⟪ridgeProfile k u b, Z⟫_ℝ =
          lastAngularWindow u * ((-1:ℝ)^(k+1) * k.factorial * offsetCarrier L q b) *
          orbitAverage V (nodeAngles u.val b) := by
  let p := k+1
  let M := 2*p+h
  let t := (M:ℝ)/2
  obtain ⟨K,hK,H⟩ := cone_band_norm h p L N hpL hNL hN
  refine ⟨Real.sqrt (K*3^M), by positivity, fun q hq hpar ι _ n c V hV hcone ↦ ?_⟩
  obtain ⟨P, hP, he, hdata⟩ := modulated_polynomial n c V hV hw hcone hpar
  obtain ⟨z,hz,hzk,hzero,hpr⟩ := hdata.realize_real
  let f (x : Space (h+1)) : ℂ := z x
  have hfc : Continuous f := Complex.continuous_ofReal.comp hz
  have hfk : HasCompactSupport f := hzk.comp_left (g := Complex.ofRealCLM) rfl
  have hm : MemLp f 2 volume := hfc.memLp_of_hasCompactSupport hfk
  have hi : Integrable f := hfc.integrable_of_hasCompactSupport hfk
  let Z : Target (h+1) := (memLp_ball hz 1).toLp z
  have hz0 : globalNorm 0 (hm.toLp f) = ENNReal.ofReal ‖Z‖ := (supported_real_extends hz hzk hzero).2
  have hpr' (u : UnitNormal h) (b : ℝ) : radonProfile u f b = (lastAngularWindow u:ℂ) *
      (((deriv^[p]) (weightedOffset (L+1/2) (P u)) b:ℝ):ℂ) := by simpa only [Complex.ofReal_mul] using hpr u b
  have hσ : (p:ℝ) < L+1/2 := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hn := realBallTest_of_polynomial_data hk hσ hfc hfk (fun x hx ↦ by simp [f,hzero x hx]) hpr'
  have hreal : realBallTest hfc = Z := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans ((MemLp.coeFn_toLp _).symm)
  rw [hreal] at hn
  refine ⟨Z, ?_, hn.1, fun u b hb ↦ ?_⟩
  · let U := modulatedCarrier q V
    have hu := modulatedCarrier_continuous q V.continuous
    have hbnd := H (2*q) P U f hu hP he hpr' hi hm
    let E := ∫ x, (V x)^2 ∂torusMeasure (h+1)
    have hE : 0 ≤ E := integral_nonneg (fun _ ↦ sq_nonneg _)
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have hu2 : Continuous (fun x ↦ (U x)^2) := hu.pow 2
    let : IsProbabilityMeasure (torusMeasure (h+1)) := by unfold torusMeasure; infer_instance
    have hEn : ENNReal.ofReal (∫ x, (U x)^2 ∂torusMeasure (h+1)) =
        ∫⁻ x, ENNReal.ofReal ((U x)^2) ∂torusMeasure (h+1) := ofReal_integral_eq_lintegral_ofReal
      (hu2.integrable_of_hasCompactSupport (μ := torusMeasure (h+1)) (HasCompactSupport.of_compactSpace _)) (.of_forall fun x ↦ sq_nonneg (U x))
    rw [hz0, ← ENNReal.ofReal_pow (norm_nonneg _), ← hEn, ← ENNReal.ofReal_mul (by positivity)] at hbnd
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ sq_nonneg _)))).mp hbnd
    have hsq : ‖Z‖^2 ≤ K*(3*(q:ℝ))^M * E := by
      apply hr.trans
      apply mul_le_mul _ (modulatedCarrier_energy q V.continuous) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply pow_le_pow_left₀ (by positivity)
      push_cast; linarith
    apply (pow_le_pow_iff_left₀ (norm_nonneg Z) (by positivity) two_ne_zero).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg q), show t*↑(2:ℕ)=(M:ℝ) by dsimp [t]; ring, Real.rpow_natCast]
    simpa only [mul_pow,mul_assoc] using hsq
  · have ht := he u (Real.arccos b)
    rw [Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2] at ht
    change (P u).eval b = modulatedCarrier q V (angleOffset (sphereAngles u) (unitAngle b)) at ht
    rw [modulatedCarrier] at ht
    simp only [angleOffset, Fin.insertNth_apply_same] at ht
    rw [fourier_unitAngle_real _ _ hb] at ht
    rw [hn.2, offsetCarrier_eq_weightedOffset, weightedOffset, weightedOffset, ht, nodeAngles_eq_chart]
    simp only [Int.natAbs_natCast,angleOffset]
    ring

end ShallowSobolev
