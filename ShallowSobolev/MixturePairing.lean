module

public import ShallowSobolev.CriticalTarget
public import ShallowSobolev.RadonPairing
import Mathlib.MeasureTheory.Integral.Prod

/-! # Testing the normalized critical target by its ridge responses

Fubini transfers the spatial inner product with any real ball test to the
hyperplane parameters. For the critical family the parameter density and its
normalization are the ones in the explicit synthesis formula.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped InnerProductSpace ENNReal

namespace ShallowSobolev

private theorem ridge_value_bound {d : ℕ} {x u : Space d} {b : ℝ} (hx : ‖x‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hb : |b| ≤ 1) (k : ℕ) : |max (⟪x,u⟫_ℝ-b) 0 ^ k| ≤ 2^k := by
  rw [abs_of_nonneg (pow_nonneg (le_max_right ..) _)]
  apply pow_le_pow_left₀ (le_max_right ..)
  apply max_le _ (by norm_num)
  have hi := (real_inner_le_norm x u).trans (mul_le_mul hx hu (norm_nonneg _) zero_le_one)
  linarith [(abs_le.mp hb).1]

/-- Exact duality for an integrable real mixture of ridges whose offsets and
inner weights are bounded by one. It holds for every test in `L²` of the ball. -/
theorem ridge_mixture_pairing {d k : ℕ} {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {u : P → Space d} {b a : P → ℝ} (hu : Measurable u) (hb : Measurable b) (ha : Integrable a μ)
    (hparam : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1 ∧ |b t| ≤ 1) {Z : Target d}
    (hZ : Z =ᵐ[ballVolume d] fun x ↦ ∫ t, a t*max (⟪x,u t⟫_ℝ-b t) 0^k ∂μ) (z : Target d) :
    ⟪Z,z⟫_ℝ = ∫ t, a t*⟪ridgeProfile k (u t) (b t),z⟫_ℝ ∂μ := by
  let ν := ballVolume d
  have : IsFiniteMeasure ν := ⟨by simpa [ν,ballVolume] using
    (measure_ball_lt_top (μ := volume) (x := (0:Space d)) (r := 1))⟩
  let A (x : Space d) (t : P) := a t*max (⟪x,u t⟫_ℝ-b t) 0^k*z x
  have hz : Integrable (fun x ↦ z x) ν := MemLp.integrable (by norm_num : (1:ℝ≥0∞)≤2) (Lp.memLp z)
  have hAm : AEStronglyMeasurable (Function.uncurry A) (ν.prod μ) := by
    have hR : Measurable (fun y : Space d × P ↦ max (⟪y.1,u y.2⟫_ℝ-b y.2) 0^k) := by fun_prop
    exact ((ha.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul hR.aestronglyMeasurable).mul
      ((Lp.stronglyMeasurable z).comp_measurable measurable_fst).aestronglyMeasurable
  have hA : Integrable (Function.uncurry A) (ν.prod μ) := by
    apply ((hz.norm.mul_prod ha.norm).const_mul ((2:ℝ)^k)).mono' hAm
    have hball : ∀ᵐ x ∂ν, ‖x‖ ≤ 1 := (ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0:Space d)) (ε := 1))).mono
      fun x hx ↦ (mem_ball_zero_iff.mp hx).le
    filter_upwards [quasiMeasurePreserving_fst.ae hball,quasiMeasurePreserving_snd.ae hparam] with y hx ht
    change |a y.2*max (⟪y.1,u y.2⟫_ℝ-b y.2) 0^k*z y.1| ≤ (2:ℝ)^k*(|z y.1| *|a y.2|)
    repeat rw [abs_mul]
    calc
      _ ≤ |a y.2| *2^k*|z y.1| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ridge_value_bound hx ht.1 ht.2 k) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  calc
    _ = ∫ x, (∫ t, A x t ∂μ) ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hZ] with x hx
      simp only [A,integral_mul_const,Real.inner_apply,hx]
    _ = ∫ t, (∫ x, A x t ∂ν) ∂μ := integral_integral_swap hA
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun t ↦ by
        simp only [A,mul_assoc,integral_const_mul,L2.inner_def]
        congr 1
        apply integral_congr_ae
        filter_upwards [ridgeProfile_ae k (u t) (b t)] with x hx
        simp [hx,real_inner_comm x (u t),mul_comm]

abbrev criticalParameters (h : ℕ) := UnitNormal h × ℝ

def criticalParameterMeasure (h : ℕ) : Measure (criticalParameters h) :=
  (volume : Measure (Space (h+1))).toSphere.prod (volume.restrict (Ioc (-1:ℝ) 1))

instance (h : ℕ) : IsFiniteMeasure (criticalParameterMeasure h) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (-1:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  unfold criticalParameterMeasure; infer_instance

private theorem interval_synthesis {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : |t| ≤ 1) (a : ℝ → ℝ) :
    (∫ b in (-1:ℝ)..t, (t-b)^k*a b) = ∫ b in Ioc (-1:ℝ) 1, a b*max (t-b) 0^k := by
  rw [intervalIntegral.integral_of_le (abs_le.mp ht).1,← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact .of_forall fun b ↦ by
    by_cases hb : b ∈ Ioc (-1:ℝ) t
    · have hb' : b ∈ Ioc (-1:ℝ) 1 := ⟨hb.1,hb.2.trans (abs_le.mp ht).2⟩
      simp [hb,hb',max_eq_left (sub_nonneg.mpr hb.2),mul_comm]
    · by_cases hb' : b ∈ Ioc (-1:ℝ) 1
      · have hlt : t < b := lt_of_not_ge fun h ↦ hb ⟨hb'.1,h⟩
        simp [hb,hb',max_eq_right (sub_nonpos.mpr hlt.le),zero_pow (by omega : k ≠ 0)]
      · simp [hb,hb']

def criticalResponse {h : ℕ} (k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ) (z : Target (h+1)) : ℝ :=
  ∫ t : criticalParameters h, (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2)*
    ⟪ridgeProfile k t.1.val t.2,z⟫_ℝ ∂criticalParameterMeasure h

/-- The pairing of the explicit radial synthesis with an arbitrary spatial
test, including every normalization factor from its definition. -/
theorem critical_response_eq {h k : ℕ} (hk : 1 ≤ k) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ) {Z : Target (h+1)}
    (hZ : Z =ᵐ[ballVolume (h+1)] fun x ↦ c*(k.factorial:ℝ)⁻¹ *
      ∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ,
        (⟪x,u.val⟫_ℝ-b)^k*criticalDensity h k I q b) ∂(volume : Measure (Space (h+1))).toSphere) (z : Target (h+1)) :
    ⟪Z,z⟫_ℝ = criticalResponse k I q c z := by
  let a := criticalDensity h k I q
  let ν := (volume : Measure ℝ).restrict (Ioc (-1:ℝ) 1)
  let σ := (volume : Measure (Space (h+1))).toSphere
  have : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  have hc : Continuous a := criticalDensity_continuous ..
  have hi : Integrable a ν := (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let c' := c*(k.factorial:ℝ)⁻¹
  apply ridge_mixture_pairing (u := fun t : criticalParameters h ↦ t.1.val) (b := Prod.snd)
    (a := fun t ↦ c'*a t.2) (measurable_subtype_coe.comp measurable_fst) measurable_snd
    ((hi.const_mul c').comp_snd (μ := σ)) _ _ z
  · filter_upwards [quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := -1) (b := 1)))] with t ht
    exact ⟨(mem_sphere_zero_iff_norm.mp t.1.property).le,abs_le.mpr ⟨ht.1.le,ht.2⟩⟩
  · filter_upwards [hZ,ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxb
    have hb (u : UnitNormal h) : |⟪x,u.val⟫_ℝ| ≤ 1 := by
      apply (abs_real_inner_le_norm ..).trans
      rw [mem_sphere_zero_iff_norm.mp u.property,mul_one]; exact (mem_ball_zero_iff.mp hxb).le
    let g (t : criticalParameters h) := (c'*a t.2)*max (⟪x,t.1.val⟫_ℝ-t.2) 0^k
    have hm : Continuous g := by dsimp [g]; fun_prop
    have hg : Integrable g (σ.prod ν) := by
      apply ((hi.norm.const_mul (|c'| *2^k)).comp_snd (μ := σ)).mono' hm.aestronglyMeasurable
      filter_upwards [quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (-1:ℝ)) (b := 1)))] with t ht
      change |c'*a t.2*max (⟪x,t.1.val⟫_ℝ-t.2) 0^k| ≤ _
      rw [abs_mul,abs_mul]
      calc
        _ ≤ |c'| *|a t.2| *2^k := mul_le_mul_of_nonneg_left (ridge_value_bound
          (mem_ball_zero_iff.mp hxb).le (mem_sphere_zero_iff_norm.mp t.1.property).le (abs_le.mpr ⟨ht.1.le,ht.2⟩) k) (by positivity)
        _ = _ := by change _ = |c'| *2^k*|a t.2|; ring
    change Z x = ∫ t, g t ∂σ.prod ν
    rw [integral_prod _ hg,hx]
    change c'*(∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ, (⟪x,u.val⟫_ℝ-b)^k*a b) ∂σ) =
      ∫ u : UnitNormal h, (∫ b, (c'*a b)*max (⟪x,u.val⟫_ℝ-b) 0^k ∂ν) ∂σ
    have he (u : UnitNormal h) := interval_synthesis hk (hb u) a
    simp only [he,mul_assoc,integral_const_mul,ν]

end ShallowSobolev
