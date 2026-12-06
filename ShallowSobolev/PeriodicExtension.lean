module

public import ShallowSobolev.WindowSamples
public import ShallowSobolev.BandNetwork
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Periodic Sobolev extension on the cube

The centered torus chart covers one half-open physical cube. Its Jacobian gives the
normalization of the Fourier coefficients. The spatial cutoff is one on the unit
ball and vanishes before reaching the faces of a cube with period at least four.
-/

@[expose] public noncomputable section

open MeasureTheory UnitAddTorus Finset Set FourierTransform
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

abbrev PeriodicL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

def physicalCube (d : ℕ) (T : ℝ) : Set (Space d) :=
  {x | ∀ i, x i ∈ Ioc (-(T / 2)) (T / 2)}

def fromTorus {d : ℕ} (T : ℝ) (z : UnitAddTorus (Fin d)) : Space d :=
  T • WithLp.toLp 2 (fun i ↦ centeredPosition (z i))

def toTorus {d : ℕ} (T : ℝ) (x : Space d) : UnitAddTorus (Fin d) :=
  fun i ↦ ((x i / T : ℝ) : UnitAddCircle)

private theorem measurable_physicalCube (d : ℕ) (T : ℝ) : MeasurableSet (physicalCube d T) := by
  apply MeasurableSet.iInter (f := fun i : Fin d ↦ {x : Space d | x i ∈ Ioc (-(T / 2)) (T / 2)})
    (fun i ↦ measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable) |>.congr
  ext x
  simp [physicalCube]

private theorem measurable_coords (d : ℕ) :
    Measurable (fun z : UnitAddTorus (Fin d) ↦ fun i ↦ centeredPosition (z i)) := by
  let e := measurableEquivPiIoc (fun _ : Fin d ↦ -(1 / 2 : ℝ))
  exact measurable_subtype_coe.comp e.measurable

theorem measurable_fromTorus (d : ℕ) (T : ℝ) : Measurable (fromTorus (d := d) T) :=
  ((measurable_const (a := T)).smul (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable).comp
    (measurable_coords d)

theorem fromTorus_toTorus {d : ℕ} {T : ℝ} (hT : 0 < T) {x : Space d}
    (hx : x ∈ physicalCube d T) : fromTorus T (toTorus T x) = x := by
  ext i
  have hi : x i / T ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    constructor
    · exact (lt_div_iff₀ hT).mpr (by linarith [(hx i).1])
    · exact (div_le_iff₀ hT).mpr (by linarith [(hx i).2])
  change T * ((AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) ((x i / T : ℝ) : UnitAddCircle)).1) = x i
  rw [AddCircle.equivIoc_coe_of_mem hi, mul_div_cancel₀ _ hT.ne']

theorem toTorus_fromTorus {d : ℕ} {T : ℝ} (hT : 0 < T) (z : UnitAddTorus (Fin d)) :
    toTorus T (fromTorus T z) = z := by
  ext i
  change (((T * centeredPosition (z i) / T : ℝ) : UnitAddCircle)) = z i
  rw [mul_div_cancel_left₀ _ hT.ne']
  exact AddCircle.coe_equivIoc

/-- The centered chart carries normalized torus volume to the uniform measure on the period cube. -/
theorem fromTorus_map {d : ℕ} {T : ℝ} (hT : 0 < T) :
    (volume : Measure (UnitAddTorus (Fin d))).map (fromTorus T) =
      ENNReal.ofReal (T ^ d)⁻¹ • volume.restrict (physicalCube d T) := by
  let f (x : Fin d → ℝ) := T • WithLp.toLp 2 x
  let z (t : UnitAddTorus (Fin d)) := fun i ↦ centeredPosition (t i)
  have hf : Measurable f :=
    (measurable_const (a := T)).smul (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hz : (volume : Measure (UnitAddTorus (Fin d))).map z = volume.restrict (transverseCube d) := by
    let e := measurableEquivPiIoc (fun _ : Fin d ↦ -(1 / 2 : ℝ))
    change Measure.map (Subtype.val ∘ e) volume = _
    rw [← Measure.map_map measurable_subtype_coe e.measurable, (measurePreserving_equivPiIoc _).map_eq]
    exact map_comap_subtype_coe (MeasurableSet.univ_pi' (fun _ : Fin d ↦ measurableSet_Ioc))
      (volume : Measure (Fin d → ℝ))
  have whole : Measure.map f volume = ENNReal.ofReal (T ^ d)⁻¹ • volume := by
    change Measure.map ((fun x : Space d ↦ T • x) ∘ WithLp.toLp 2) volume = _
    rw [← Measure.map_map (show Measurable (fun x : Space d ↦ T • x) by fun_prop)
      (show Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Space d) from
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable),
      (PiLp.volume_preserving_toLp (Fin d)).map_eq, Measure.map_addHaar_smul volume hT.ne']
    simp [abs_of_pos (inv_pos.mpr (pow_pos hT _))]
  have hc : f ⁻¹' physicalCube d T = transverseCube d := by
    ext x
    constructor <;> intro hh i
    · have hi := hh i
      change -(T / 2) < T * x i ∧ T * x i ≤ T / 2 at hi
      exact ⟨(lt_of_mul_lt_mul_left (a := T) (by linarith [hi.1]) hT.le),
        (le_of_mul_le_mul_left (a := T) (by linarith [hi.2]) hT)⟩
    · have hi := hh i
      change -(1 / 2 : ℝ) < x i ∧ x i ≤ -(1 / 2 : ℝ) + 1 at hi
      change -(T / 2) < T * x i ∧ T * x i ≤ T / 2
      constructor <;> linarith [mul_lt_mul_of_pos_left hi.1 hT,
        mul_le_mul_of_nonneg_left hi.2 hT.le]
  change Measure.map (f ∘ z) volume = _
  rw [← Measure.map_map hf (measurable_coords d), hz, ← hc,
    ← Measure.restrict_map hf (measurable_physicalCube _ _), whole, Measure.restrict_smul]

private theorem fromTorus_map_le {d : ℕ} {T : ℝ} (hT : 1 ≤ T) :
    (volume : Measure (UnitAddTorus (Fin d))).map (fromTorus T) ≤ volume := by
  have ht : 0 < T := by linarith
  rw [fromTorus_map ht]
  calc
    _ ≤ (1 : ℝ≥0∞) • volume.restrict (physicalCube d T) :=
      by
        intro s
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hT))
    _ ≤ _ := by simpa only [one_smul] using Measure.restrict_le_self (s := physicalCube d T)

/-- Unbundled representative of the periodic cutoff extension. -/
def periodicCutoff {d : ℕ} (T : ℝ) (F : Extension d) (z : UnitAddTorus (Fin d)) : ℂ :=
  (spatialBump d (fromTorus T z) : ℂ) * F (fromTorus T z)

theorem periodicCutoff_memLp {d : ℕ} {T : ℝ} (hT : 1 ≤ T) (F : Extension d) :
    MemLp (periodicCutoff T F) 2 volume := by
  have hm := measurable_fromTorus d T
  have hF : MemLp (fun z ↦ F (fromTorus T z)) 2 volume :=
    (memLp_map_measure_iff (Lp.stronglyMeasurable F).aestronglyMeasurable hm.aemeasurable).mp
      ((Lp.memLp F).mono_measure (fromTorus_map_le hT))
  apply hF.mono
  · apply AEStronglyMeasurable.mul _ hF.aestronglyMeasurable
    exact Measurable.aestronglyMeasurable
      ((Complex.continuous_ofReal.comp (spatialBump d).continuous).measurable.comp hm)
  · exact .of_forall fun z ↦ by
      change ‖(spatialBump d (fromTorus T z) : ℂ) * F (fromTorus T z)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spatialBump d).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (spatialBump d).le_one

def periodicExtension {d : ℕ} {T : ℝ} (hT : 1 ≤ T) (F : Extension d) : PeriodicL2 d :=
  (periodicCutoff_memLp hT F).toLp _


theorem mFourier_toTorus {d : ℕ} (T : ℝ) (l : Fin d → ℤ) (x : Space d) :
    mFourier l (toTorus T x) = spatialWave (latticePoint T l) x := by
  simp only [toTorus, mFourier, ContinuousMap.coe_mk, fourier_coe_apply, spatialWave,
    PiLp.inner_apply, Real.inner_apply, latticePoint, Complex.ofReal_one, div_one,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem small_ball_mem_cube {d : ℕ} {T : ℝ} (hT : 4 ≤ T) {x : Space d} (hx : ‖x‖ < 2) :
    x ∈ physicalCube d T := by
  intro i
  have hi := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs, abs_le] at hi
  constructor <;> linarith [hi.1, hi.2]

theorem windowSample_integral {d : ℕ} (F : Extension d) (v : Space d) :
    windowSample F v = ∫ x, conj (spatialWave v x) * (spatialBump d x : ℂ) * F x := by
  rw [windowSample, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(cutoffMode v).coeFn_toLp 2 volume] with x hx
  rw [hx, RCLike.inner_apply']
  change conj ((spatialBump d x : ℂ) * spatialWave v x) * F x = _
  rw [map_mul, Complex.conj_ofReal, mul_comm (spatialBump d x : ℂ)]

/-- Fourier coefficients of the periodic cutoff with respect to probability Haar measure. -/
theorem periodicExtension_coeff {d : ℕ} {T : ℝ} (hT : 4 ≤ T) (F : Extension d) (l : Fin d → ℤ) :
    mFourierCoeff (periodicExtension (by linarith : 1 ≤ T) F) l =
      ((T ^ d)⁻¹ : ℝ) • windowSample F (latticePoint T l) := by
  have ht : 0 < T := by linarith
  let v := latticePoint T l
  let g (x : Space d) := conj (spatialWave v x) * (spatialBump d x : ℂ) * F x
  have hg : StronglyMeasurable g := by
    apply StronglyMeasurable.mul _ (Lp.stronglyMeasurable F)
    apply Continuous.stronglyMeasurable
    apply Continuous.mul _ (Complex.continuous_ofReal.comp (spatialBump d).continuous)
    dsimp [spatialWave]
    fun_prop
  have hz : ∀ x, x ∉ physicalCube d T → g x = 0 := by
    intro x hx
    have hn : 2 ≤ ‖x‖ := le_of_not_gt (fun h ↦ hx (small_ball_mem_cube hT h))
    have hd : (spatialBump d).rOut ≤ dist x 0 := by simpa [spatialBump] using hn
    simp [g, (spatialBump d).zero_of_le_dist hd]
  calc
    _ = ∫ z : UnitAddTorus (Fin d), g (fromTorus T z) := by
      apply integral_congr_ae
      filter_upwards [(periodicCutoff_memLp (by linarith : 1 ≤ T) F).coeFn_toLp] with z hz'
      have he : (periodicExtension (by linarith : 1 ≤ T) F) z = periodicCutoff T F z := hz'
      have hm : mFourier l z = spatialWave v (fromTorus T z) := by
        simpa only [toTorus_fromTorus ht] using mFourier_toTorus T l (fromTorus T z)
      rw [he, mFourier_neg, hm]
      simp only [g, smul_eq_mul, periodicCutoff, mul_assoc]
    _ = ∫ x, g x ∂(volume.map (fromTorus T)) :=
      (integral_map (measurable_fromTorus d T).aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by
      rw [fromTorus_map ht, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        setIntegral_eq_integral_of_forall_compl_eq_zero hz, windowSample_integral]

theorem measurable_toTorus (d : ℕ) (T : ℝ) : Measurable (toTorus (d := d) T) := by
  apply Measurable.of_eval
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).div_const T).measurable)

/-- On the unit ball the periodic extension agrees almost everywhere with the original extension. -/
theorem periodicExtension_agrees {d : ℕ} {T : ℝ} (hT : 4 ≤ T) (F : Extension d) :
    (fun x ↦ periodicExtension (by linarith : 1 ≤ T) F (toTorus T x)) =ᵐ[ballVolume d] F := by
  have ht : 0 < T := by linarith
  let U := periodicExtension (by linarith : 1 ≤ T) F
  have hg : Measurable (fun x : Space d ↦ (spatialBump d x : ℂ) * F x) :=
    (Complex.continuous_ofReal.comp (spatialBump d).continuous).measurable.mul
      (Lp.stronglyMeasurable F).measurable
  have hm : ∀ᵐ x ∂(volume.map (fromTorus T)), U (toTorus T x) = (spatialBump d x : ℂ) * F x := by
    apply (ae_map_iff (measurable_fromTorus d T).aemeasurable
      (measurableSet_eq_fun ((Lp.stronglyMeasurable U).measurable.comp (measurable_toTorus d T)) hg)).mpr
    change ∀ᵐ z : UnitAddTorus (Fin d), U (toTorus T (fromTorus T z)) =
      (spatialBump d (fromTorus T z) : ℂ) * F (fromTorus T z)
    simp only [toTorus_fromTorus ht]
    exact (periodicCutoff_memLp (by linarith : 1 ≤ T) F).coeFn_toLp
  rw [fromTorus_map ht, Measure.ae_ennreal_smul_measure_eq (by positivity)] at hm
  have hb : Metric.ball (0 : Space d) 1 ⊆ physicalCube d T := by
    intro x hx
    apply small_ball_mem_cube hT
    rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  filter_upwards [hm.filter_mono (ae_mono (Measure.restrict_mono_set volume hb)),
    ae_restrict_mem (μ := volume) (Metric.isOpen_ball (x := (0 : Space d)) (ε := 1)).measurableSet]
    with x h₁ h₂
  simpa only [(spatialBump d).one_of_mem_closedBall (Metric.ball_subset_closedBall h₂),
    Complex.ofReal_one, one_mul] using h₁

theorem toTorus_ball_map_le {d : ℕ} {T : ℝ} (hT : 4 ≤ T) :
    (ballVolume d).map (toTorus T) ≤
      ENNReal.ofReal (T ^ d) • (volume : Measure (UnitAddTorus (Fin d))) := by
  have ht : 0 < T := by linarith
  have hm := measurable_toTorus d T
  have hc : (toTorus T) ∘ (fromTorus (d := d) T) = id := funext (toTorus_fromTorus ht)
  have he : ENNReal.ofReal (T ^ d)⁻¹ •
      ((volume.restrict (physicalCube d T)).map (toTorus T)) =
      (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [← Measure.map_smul _ hm.aemeasurable, ← fromTorus_map ht, Measure.map_map hm
      (measurable_fromTorus d T), hc, Measure.map_id]
  have hf : ∀ x ∈ Metric.ball (0 : Space d) 1, x ∈ physicalCube d T := by
    intro x hx
    apply small_ball_mem_cube hT
    rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  refine (Measure.map_mono (Measure.restrict_mono_set volume hf) hm).trans (le_of_eq ?_)
  rw [← he, smul_smul, ← ENNReal.ofReal_mul (pow_pos ht d).le, mul_inv_cancel₀
    (pow_pos ht d).ne', ENNReal.ofReal_one, one_smul]

/-- Pull a torus target back to the physical ball and take its real part. -/
def torusToBall (d : ℕ) {T : ℝ} (hT : 4 ≤ T) : PeriodicL2 d →L[ℝ] Target d :=
  let changeMeasure := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.ofReal_ne_top
    (toTorus_ball_map_le (d := d) hT)
  let chart := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℂ) (p := 2) (toTorus T)
    (show MeasurePreserving _ (ballVolume d) ((ballVolume d).map (toTorus T)) from
      ⟨measurable_toTorus d T, rfl⟩)).toContinuousLinearMap
  (Complex.reCLM.compLpL 2 (ballVolume d)).comp (chart.comp changeMeasure)

theorem torusToBall_ae {d : ℕ} {T : ℝ} (hT : 4 ≤ T) (U : PeriodicL2 d) :
    torusToBall d hT U =ᵐ[ballVolume d] fun x ↦ (U (toTorus T x)).re := by
  let h := toTorus_ball_map_le (d := d) hT
  let e := toTorus (d := d) T
  let mp : MeasurePreserving e (ballVolume d) ((ballVolume d).map e) := ⟨measurable_toTorus d T, rfl⟩
  let V := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h U
  let P := Lp.compMeasurePreserving e mp V
  have hV : V =ᵐ[(ballVolume d).map e] U := Lp.coeFn_LpToLpOfMeasureLeSMul _ h U
  have hP : P =ᵐ[ballVolume d] (V : _ → ℂ) ∘ e := Lp.coeFn_compMeasurePreserving V mp
  filter_upwards [Complex.reCLM.coeFn_compLp P, hP, ae_of_ae_map mp.measurable.aemeasurable hV]
    with x hx hy hz
  change (Complex.reCLM.compLp P) x = (U (e x)).re
  rw [hx, hy]
  exact congrArg Complex.re hz

set_option maxHeartbeats 800000 in
/-- Every target in the restriction unit ball has a periodic extension with a
uniformly bounded weighted Fourier energy. The constant is independent of the target. -/
theorem periodic_sobolev_extension (d : ℕ) {s T : ℝ} (hs : 0 ≤ s) (hT : 4 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Target d, restrictionNorm s f ≤ 1 → ∃ U : PeriodicL2 d,
      (f =ᵐ[ballVolume d] fun x ↦ (U (toTorus T x)).re) ∧
      (Summable fun l : Fin d → ℤ ↦
        (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2) ∧
      (∑' l : Fin d → ℤ,
        (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2) ≤ C := by
  have ht : 1 ≤ T := by linarith
  obtain ⟨C, hC, H⟩ := window_sample_energy d hs ht
  refine ⟨4 * C, by positivity, fun f hf ↦ ?_⟩
  have hi : restrictionNorm s f < 2 := lt_of_le_of_lt hf (by norm_num)
  obtain ⟨F, hF⟩ := iInf_lt_iff.mp hi
  obtain ⟨hExt, hg⟩ := iInf_lt_iff.mp hF
  have hfin : globalNorm s F ≠ ⊤ := ne_top_of_lt (hg.trans_le le_top)
  have hr : (globalNorm s F).toReal ≤ 2 := by
    exact_mod_cast (ENNReal.toReal_le_toReal hfin (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr hg.le
  obtain ⟨hS, hB⟩ := H F hfin
  let U := periodicExtension ht F
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hExt.2, periodicExtension_agrees hT F] with x hx hy
    rw [hx, hy]
  · have hk : |(T ^ d)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ (T ^ d)⁻¹)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ht)
    have hle (l : Fin d → ℤ) :
        (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2 ≤
        (sobolevWeight s (latticePoint T l) * ‖windowSample F (latticePoint T l)‖) ^ 2 := by
      rw [show mFourierCoeff U l = _ from periodicExtension_coeff hT F l, norm_smul, Real.norm_eq_abs]
      have hw : 0 ≤ sobolevWeight s (latticePoint T l) := Real.rpow_nonneg (by positivity) _
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hk) hw) 2
    have hU : Summable fun l : Fin d → ℤ ↦
        (sobolevWeight s (latticePoint T l) * ‖mFourierCoeff U l‖) ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hS
    refine ⟨hU, (hU.tsum_le_tsum hle hS).trans (hB.trans ?_)⟩
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2) hC.le]

end ShallowSobolev
