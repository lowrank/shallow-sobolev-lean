module

public import ShallowSobolev.FourierSpline
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Synthesis on the grid of ridge directions

We use periods of length one. At a fixed longitudinal frequency the transverse
Fourier sum is evaluated on a cube dilated by a possibly nonintegral factor.
Enlarging that cube to an integer number of periods gives an estimate independent
of the frequency and of the number of directions.
-/

@[expose] public noncomputable section

open MeasureTheory UnitAddTorus Set Finset
open scoped Pointwise ComplexConjugate InnerProductSpace

namespace ShallowSobolev

local instance normalizedCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance normalizedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Squared integral of a finite sum of continuous orthonormal functions. -/
theorem integral_sq_fourier_sum {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (e : ι → C(X, ℂ)) (he : Orthonormal ℂ (fun i ↦ ContinuousMap.toLp 2 μ ℂ (e i)))
    (S : Finset ι) (c : ι → ℂ) :
    ∫ x, ‖∑ i ∈ S, c i * e i x‖ ^ 2 ∂μ = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  let f : C(X, ℂ) := ∑ i ∈ S, c i • e i
  have hf (x : X) : f x = ∑ i ∈ S, c i * e i x := by simp [f, ContinuousMap.sum_apply]
  apply Complex.ofReal_injective
  calc
    _ = ∫ x, f x * conj (f x) ∂μ := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [Complex.mul_conj, Complex.sq_norm, hf]
    _ = ⟪ContinuousMap.toLp 2 μ ℂ f, ContinuousMap.toLp 2 μ ℂ f⟫_ℂ :=
      (ContinuousMap.inner_toLp μ f f).symm
    _ = ∑ i ∈ S, conj (c i) * c i := by
      simpa [f] using he.inner_sum c c S
    _ = _ := by simp [mul_comm (conj _), Complex.mul_conj, Complex.sq_norm]

/-- Transverse coordinates of one normalized period cube, with endpoint convention
compatible with the Haar integral on the quotient torus. -/
def transverseCube (h : ℕ) : Set (Fin h → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}

theorem integrableOn_transverseCube {h : ℕ} {f : (Fin h → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (transverseCube h) := by
  let l : Fin h → ℝ := fun _ ↦ -(1 / 2)
  let u : Fin h → ℝ := fun _ ↦ -(1 / 2) + 1
  apply (hf.continuousOn.integrableOn_compact (K := Icc l u) isCompact_Icc).mono_set
  exact fun x hx ↦ ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩

private theorem smul_cube_subset {h : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t • transverseCube h ⊆ transverseCube h := by
  apply smul_set_subset_iff.mpr
  intro x hx i
  have h₁ := mul_lt_mul_of_pos_left (hx i).1 ht
  have h₂ := mul_le_mul_of_nonneg_left (hx i).2 ht.le
  change -(1 / 2 : ℝ) < t * x i ∧ t * x i ≤ -(1 / 2 : ℝ) + 1
  constructor <;> linarith

/-- The transverse Fourier polynomial at dilation `a`. -/
def transverseSum {h : ℕ} (S : Finset (Fin h → ℤ)) (c : (Fin h → ℤ) → ℂ)
    (a : ℝ) (x : Fin h → ℝ) : ℂ :=
  ∑ l ∈ S, c l * mFourier l (fun i ↦ ((a * x i : ℝ) : UnitAddCircle))

private theorem transverseSum_continuous {h : ℕ} (S : Finset (Fin h → ℤ))
    (c : (Fin h → ℤ) → ℂ) (a : ℝ) : Continuous (transverseSum S c a) := by
  unfold transverseSum
  fun_prop

theorem integral_transverse_integer {h : ℕ} (S : Finset (Fin h → ℤ))
    (c : (Fin h → ℤ) → ℂ) (m : ℤ) (hm : m ≠ 0) :
    ∫ x in transverseCube h, ‖transverseSum S c m x‖ ^ 2 = ∑ l ∈ S, ‖c l‖ ^ 2 := by
  let freq (l : Fin h → ℤ) (i : Fin h) := m * l i
  have hinj : Function.Injective freq := fun l k e ↦
    funext fun i ↦ mul_left_cancel₀ hm (congr_fun e i)
  have hchar (x : Fin h → ℝ) (l : Fin h → ℤ) :
      mFourier l (fun i ↦ (((m : ℝ) * x i : ℝ) : UnitAddCircle)) =
      mFourier (freq l) (fun i ↦ (x i : UnitAddCircle)) := by
    simp only [mFourier, ContinuousMap.coe_mk]
    apply prod_congr rfl
    intro i _
    simp only [freq, fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul]
    congr 1
    ring
  let e (l : Fin h → ℤ) := mFourier (freq l)
  have he := (orthonormal_mFourier (d := Fin h)).comp freq hinj
  have hP := integral_sq_fourier_sum e he S c
  rw [integral_preimage _ (fun _ ↦ -(1 / 2 : ℝ))] at hP
  simpa only [transverseSum, hchar, e, transverseCube] using hP

/-- Uniform bound for the transverse synthesis matrix, including negative dilations.
The constant comes from `⌈|a|⌉ / |a| ≤ 5`. -/
theorem transverse_bessel {h : ℕ} (S : Finset (Fin h → ℤ)) (c : (Fin h → ℤ) → ℂ)
    {a : ℝ} (ha : 1 / 4 ≤ |a|) :
    ∫ x in transverseCube h, ‖transverseSum S c a x‖ ^ 2 ≤ 5 ^ h * ∑ l ∈ S, ‖c l‖ ^ 2 := by
  let N := ⌈|a|⌉₊
  have hapos : 0 < |a| := by linarith
  have hN : 0 < N := Nat.ceil_pos.mpr hapos
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let t := |a| / N
  have ht : 0 < t := div_pos hapos hNr
  have ht₁ : t ≤ 1 := (div_le_one hNr).mpr (Nat.le_ceil _)
  have ht₅ : t⁻¹ ≤ 5 := by
    rw [show t⁻¹ = (N : ℝ) / |a| by simp [t], div_le_iff₀ hapos]
    have := Nat.ceil_lt_add_one (abs_nonneg a)
    dsimp [N]
    linarith
  let m : ℤ := if 0 ≤ a then N else -(N : ℤ)
  have hm : m ≠ 0 := by dsimp [m]; split <;> omega
  have hmt : (m : ℝ) * t = a := by
    dsimp [m, t]
    split
    · rename_i h
      simp [abs_of_nonneg h]
      field_simp
    · rename_i h
      simp [abs_of_neg (lt_of_not_ge h)]
      field_simp
  let F (x : Fin h → ℝ) := ‖transverseSum S c m x‖ ^ 2
  have hF : Continuous F := (transverseSum_continuous S c m).norm.pow 2
  have hsub := setIntegral_mono_set (integrableOn_transverseCube hF)
    (.of_forall (fun x ↦ sq_nonneg ‖transverseSum S c m x‖))
    (smul_cube_subset ht ht₁).eventuallyLE
  calc
    _ = ∫ x in transverseCube h, F (t • x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)
      intro x _
      simp only [F, transverseSum, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hmt]
    _ = (t⁻¹) ^ h * ∫ x in t • transverseCube h, F x := by
      rw [Measure.setIntegral_comp_smul_of_pos volume F _ ht, Module.finrank_pi,
        Fintype.card_fin, inv_pow, smul_eq_mul]
    _ ≤ 5 ^ h * ∫ x in transverseCube h, F x :=
      mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ht.le) ht₅ _) hsub
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by rw [show (∫ x in transverseCube h, F x) = _ from
      integral_transverse_integer S c m hm]


private theorem continuous_parseval (g : C(UnitAddCircle, ℂ)) :
    HasSum (fun b : ℤ ↦ ‖fourierCoeff g b‖ ^ 2)
      (∫ t, ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have H := hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g)
  simp_rw [fourierCoeff_toLp] at H
  convert H using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g]
    with t ht
  exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht.symm

/-- Offset of the ridge with transverse grid index `l` in unit-period coordinates. -/
def gridOffset {h : ℕ} (R : ℝ) (l : Fin h → ℤ) (x : Fin h → ℝ) : UnitAddCircle :=
  (((∑ i, (l i : ℝ) * x i) / (4 * R) : ℝ) : UnitAddCircle)

theorem fourier_gridOffset {h : ℕ} (R : ℝ) (b : ℤ) (l : Fin h → ℤ)
    (x : Fin h → ℝ) : fourier b (gridOffset R l x) =
      mFourier l (fun i ↦ (((b : ℝ) / (4 * R) * x i : ℝ) : UnitAddCircle)) := by
  simp only [gridOffset, mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    ← Complex.exp_sum]
  congr 1
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ring

private theorem coeff_ridge_sum {h : ℕ} (R : ℝ) (S : Finset (Fin h → ℤ))
    (g : (Fin h → ℤ) → C(UnitAddCircle, ℂ)) (x : Fin h → ℝ) (b : ℤ) :
    fourierCoeff (fun t ↦ ∑ l ∈ S, g l (t + gridOffset R l x)) b =
      transverseSum S (fun l ↦ fourierCoeff (g l) b) (b / (4 * R)) x := by
  let v (l : Fin h → ℤ) (t : UnitAddCircle) := g l (t + gridOffset R l x)
  have hv (l : Fin h → ℤ) : Continuous (v l) := by dsimp [v]; fun_prop
  have hg := congr_fun (fourierCoeff.sum S v (fun l _ ↦
    (hv l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) b
  have eqsum : (fun t ↦ ∑ l ∈ S, g l (t + gridOffset R l x)) = ∑ l ∈ S, v l := by
    ext t
    simp [v, Finset.sum_apply]
  rw [eqsum, hg, Finset.sum_apply, transverseSum]
  apply sum_congr rfl
  intro l _
  have ht := fourier_translate (g l) (-(gridOffset R l x)) b
  simp only [sub_neg_eq_add, fourier_apply, neg_smul_neg] at ht
  dsimp only [v]
  rw [ht, ← fourier_apply, fourier_gridOffset, mul_comm]

/-- The ridge synthesis inequality on the normalized cube. The functions may have
infinitely many longitudinal frequencies, as happens for the spline residuals. -/
theorem ridge_synthesis {h : ℕ} {R : ℝ} (hR : 0 < R) (S : Finset (Fin h → ℤ))
    (g : (Fin h → ℤ) → C(UnitAddCircle, ℂ))
    (hgap : ∀ l ∈ S, ∀ b : ℤ, |(b : ℝ)| < R → fourierCoeff (g l) b = 0) :
    (∫ x in transverseCube h, ∫ t, ‖∑ l ∈ S, g l (t + gridOffset R l x)‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤
        5 ^ h * ∑ l ∈ S, ∫ t, ‖g l t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let u (b : ℤ) (x : Fin h → ℝ) :=
    ‖transverseSum S (fun l ↦ fourierCoeff (g l) b) (b / (4 * R)) x‖ ^ 2
  let E (b : ℤ) := 5 ^ h * ∑ l ∈ S, ‖fourierCoeff (g l) b‖ ^ 2
  have hu (b : ℤ) (x : Fin h → ℝ) : 0 ≤ u b x := sq_nonneg _
  have hi (b : ℤ) : IntegrableOn (u b) (transverseCube h) :=
    integrableOn_transverseCube ((transverseSum_continuous _ _ _).norm.pow 2)
  have hb (b : ℤ) : (∫ x in transverseCube h, u b x) ≤ E b := by
    by_cases hb : |(b : ℝ)| < R
    · have hz (x : Fin h → ℝ) : u b x = 0 := by
        dsimp only [u, transverseSum]
        rw [sum_eq_zero (fun l hl ↦ by rw [hgap l hl b hb, zero_mul]), norm_zero,
          zero_pow (by decide : 2 ≠ 0)]
      simp only [hz, integral_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    · apply transverse_bessel
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * R), le_div_iff₀ (by positivity)]
      linarith
  have hE : HasSum E (5 ^ h * ∑ l ∈ S, ∫ t, ‖g l t‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    (hasSum_sum (fun l (_ : l ∈ S) ↦ continuous_parseval (g l))).mul_left _
  have hs := hE.summable.of_nonneg_of_le (fun b ↦ integral_nonneg (hu b)) hb
  have hswap := integral_tsum_of_summable_integral_norm hi (by
    simpa only [Real.norm_of_nonneg (hu _ _)] using hs)
  have hpoint (x : Fin h → ℝ) : ∫ t, ‖∑ l ∈ S, g l (t + gridOffset R l x)‖ ^ 2
      ∂AddCircle.haarAddCircle = ∑' b, u b x := by
    let f : C(UnitAddCircle, ℂ) := ⟨fun t ↦ ∑ l ∈ S, g l (t + gridOffset R l x), by fun_prop⟩
    simpa only [f, ContinuousMap.coe_mk, coeff_ridge_sum, u] using
      (continuous_parseval f).tsum_eq.symm
  calc
    _ = ∑' b, ∫ x in transverseCube h, u b x := by simp_rw [hpoint]; exact hswap.symm
    _ ≤ ∑' b, E b := Summable.tsum_le_tsum hb hs hE.summable
    _ = _ := hE.tsum_eq


/-- Synthesis for the countable grid. Absolute convergence of the profile norms
provides a common dominator on the cube. The bound uses their squared energies. -/
theorem ridge_synthesis_limit {h : ℕ} {R : ℝ} (hR : 0 < R)
    (g : (Fin h → ℤ) → C(UnitAddCircle, ℂ)) (hg : Summable fun l ↦ ‖g l‖)
    (hgap : ∀ l, ∀ b : ℤ, |(b : ℝ)| < R → fourierCoeff (g l) b = 0)
    (F : (Fin h → ℝ) → UnitAddCircle → ℂ)
    (hF : ∀ x ∈ transverseCube h, ∀ t, HasSum (fun l ↦ g l (t + gridOffset R l x)) (F x t))
    {B : ℝ} (hB : ∀ L : Finset (Fin h → ℤ),
      ∑ l ∈ L, ∫ t, ‖g l t‖ ^ 2 ∂AddCircle.haarAddCircle ≤ B) :
    (∫ x in transverseCube h, ∫ t, ‖F x t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ 5 ^ h * B := by
  let f (L : Finset (Fin h → ℤ)) (x : Fin h → ℝ) (t : UnitAddCircle) :=
    ‖∑ l ∈ L, g l (t + gridOffset R l x)‖ ^ 2
  let A := (∑' l, ‖g l‖) ^ 2
  have hc (L : Finset (Fin h → ℤ)) : Continuous (Function.uncurry (f L)) := by
    dsimp [f, gridOffset, Function.uncurry]
    fun_prop
  have hb (L : Finset (Fin h → ℤ)) (x : Fin h → ℝ) (t : UnitAddCircle) : f L x t ≤ A := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      _ ≤ ∑ l ∈ L, ‖g l (t + gridOffset R l x)‖ := norm_sum_le ..
      _ ≤ ∑ l ∈ L, ‖g l‖ := sum_le_sum fun l _ ↦ (g l).norm_coe_le_norm _
      _ ≤ _ := hg.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  have hct (L : Finset (Fin h → ℤ)) (x : Fin h → ℝ) : Continuous (f L x) := by
    dsimp [f]
    fun_prop
  have ht (x : Fin h → ℝ) (hx : x ∈ transverseCube h) :
      Filter.Tendsto (fun L ↦ ∫ t, f L x t ∂AddCircle.haarAddCircle) Filter.atTop
        (nhds (∫ t, ‖F x t‖ ^ 2 ∂AddCircle.haarAddCircle)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ A)
    · exact .of_forall fun L ↦ (hct L x).aestronglyMeasurable
    · exact .of_forall fun L ↦ .of_forall fun t ↦ by
        simpa only [Real.norm_of_nonneg (show 0 ≤ f L x t from sq_nonneg _)] using hb L x t
    · exact integrable_const _
    · exact .of_forall fun t ↦ (hF x hx t).norm.pow 2
  have hc' (L : Finset (Fin h → ℤ)) := (hc L).stronglyMeasurable.integral_prod_right
    (ν := AddCircle.haarAddCircle)
  have hout : Filter.Tendsto
      (fun L ↦ ∫ x in transverseCube h, ∫ t, f L x t ∂AddCircle.haarAddCircle) Filter.atTop
      (nhds (∫ x in transverseCube h, ∫ t, ‖F x t‖ ^ 2 ∂AddCircle.haarAddCircle)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ A)
    · exact .of_forall fun L ↦ (hc' L).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro L
      apply Filter.Eventually.of_forall
      intro x
      have hi := (hct L x).integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle)
        (.of_compactSpace _)
      rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ sq_nonneg _)]
      simpa [Measure.real, f] using
        integral_mono hi (integrable_const A) (hb L x)
    · exact integrableOn_transverseCube continuous_const
    · have hm : MeasurableSet (transverseCube h) := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
      filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
      exact ht x hx
  apply le_of_tendsto hout
  exact .of_forall fun L ↦ (ridge_synthesis hR L g (fun l _ ↦ hgap l)).trans
    (mul_le_mul_of_nonneg_left (hB L) (by positivity))

end ShallowSobolev
