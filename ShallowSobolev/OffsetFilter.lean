module

public import ShallowSobolev.ConePairing
public import ShallowSobolev.OffsetFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # A compact offset primitive for spherical synthesis

Integrating over a translated interval of length three agrees with a primitive
inside the unit interval. Additional differences of translates give as many
zeros at Fourier frequency zero as the polar Jacobian requires.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform Metric
open scoped Real

namespace ShallowSobolev

def offsetDifference (f : ℝ → ℝ) (x : ℝ) := f x - f (x-3)
def offsetBox (f : ℝ → ℝ) (x : ℝ) := ∫ t in (x-3)..x, f t

private theorem box_derivative {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (offsetBox f) (offsetDifference f x) x := by
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  have hd (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable ..) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : offsetBox f = (fun t ↦ F t - F (t-3)) := by
    funext t
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm
  rw [he]
  simpa only [offsetDifference, mul_one, Pi.sub_def,Function.comp_def,id_eq] using! (hd x).sub ((hd (x-3)).comp x ((hasDerivAt_id x).sub_const 3))

private theorem diff_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (offsetDifference f) :=
  hf.sub (hf.comp (continuous_id.sub continuous_const))

private theorem box_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (offsetBox f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (box_derivative hf x).continuousAt

private def offsetSupport (b : ℝ) (f : ℝ → ℝ) : Prop := ∀ x, x < -1 ∨ b < x → f x = 0

private theorem offsetSupport.compact {f : ℝ → ℝ} {b : ℝ} (hf : offsetSupport b f) : HasCompactSupport f := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := (-1:ℝ)) (b := b)) isClosed_Icc
  intro x hx
  apply hf x
  change ¬(-1 ≤ x ∧ x ≤ b) at hx
  grind

private theorem offsetSupport.diff {f : ℝ → ℝ} {b : ℝ} (hf : offsetSupport b f) : offsetSupport (b+3) (offsetDifference f) := by
  intro x hx
  simp only [offsetDifference]
  rw [hf x (by rcases hx with hh|hh; exact Or.inl hh; exact Or.inr (by linarith)),
    hf (x-3) (by rcases hx with hh|hh; exact Or.inl (by linarith); exact Or.inr (by linarith)),sub_zero]

private theorem offsetSupport.box {f : ℝ → ℝ} {b : ℝ} (hf : offsetSupport b f) : offsetSupport (b+3) (offsetBox f) := by
  intro x hx
  change (∫ t in (x-3)..x, f t) = 0
  rw [← intervalIntegral.integral_zero (μ := volume) (a := x-3) (b := x)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  exact hf t (by rcases hx with hh|hh; exact Or.inl (ht.2.trans_lt hh); exact Or.inr (by linarith [ht.1]))

def phaseDifference (r : ℝ) : ℂ := 1-(Real.fourierChar (-3*r):ℂ)

theorem phaseDifference_le (r : ℝ) : ‖phaseDifference r‖ ≤ 2 ∧ ‖phaseDifference r‖ ≤ 6*π*|r| := by
  constructor
  · simpa [phaseDifference, show (1:ℝ)+1=2 by norm_num] using norm_sub_le (1:ℂ) (Real.fourierChar (-3*r):ℂ)
  · unfold phaseDifference
    rw [norm_sub_rev,Real.fourierChar_apply,mul_comm _ Complex.I]
    apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*π*(-3*r))).trans_eq
    simp [abs_of_nonneg Real.pi_nonneg]; ring

private theorem offsetDifference_fourier {f : ℝ → ℝ} (hf : Integrable (fun b ↦ (f b:ℂ))) (r : ℝ) :
    𝓕 (fun b ↦ (offsetDifference f b:ℂ)) r = phaseDifference r * 𝓕 (fun b ↦ (f b:ℂ)) r := by
  let F (b : ℝ) : ℂ := f b
  let G (b : ℝ) : ℂ := F (b + -3)
  have hG : Integrable G := hf.comp_add_right (-3:ℝ)
  have he : (fun b ↦ (offsetDifference f b:ℂ)) = (fun b ↦ F b-G b) := by
    funext b; change ((f b - f (b-3) : ℝ):ℂ) = (f b : ℂ) - (f (b-3) : ℂ); exact Complex.ofReal_sub ..
  have hsub : 𝓕 (fun b ↦ F b-G b) r = 𝓕 F r - 𝓕 G r := by
    simp only [Real.fourier_eq,smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff r).mpr hf) ((Real.fourierIntegral_convergent_iff r).mpr hG)
  have htr : 𝓕 G r = (Real.fourierChar (-3*r):ℂ)*𝓕 F r := by
    have H := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) F (-3)) r
    change 𝓕 G r = (Real.fourierChar ((innerₗ ℝ) (-3) r)) • 𝓕 F r at H
    simpa only [innerₗ_apply_apply,Real.inner_apply,Circle.smul_def,smul_eq_mul,mul_comm r] using H
  rw [he,hsub,htr]
  dsimp [phaseDifference,F]; ring

private theorem offsetBox_fourier {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hs : offsetSupport b f)
    (r : ℝ) (hr : r ≠ 0) :
    ‖𝓕 (fun x ↦ (offsetBox f x:ℂ)) r‖ =
      (‖phaseDifference r‖/(2*π*|r|)) * ‖𝓕 (fun x ↦ (f x:ℂ)) r‖ := by
  have hm : ContDiff ℝ 1 (offsetBox f) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (box_derivative hf x).differentiableAt, by
      rw [show deriv (offsetBox f) = offsetDifference f from funext fun x ↦ (box_derivative hf x).deriv]
      exact diff_continuous hf⟩
  have H := offset_derivative_fourier_norm 1 hm hs.box.compact r
  have hi : Integrable (fun x ↦ (f x:ℂ)) := (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport
    (hs.compact.comp_left (g := Complex.ofRealCLM) rfl)
  simp only [Function.iterate_one,show deriv (offsetBox f) = offsetDifference f from funext fun x ↦ (box_derivative hf x).deriv,
    offsetDifference_fourier hi,norm_mul,pow_one] at H
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity : 2*π*|r| ≠ 0),mul_comm]
  exact H.symm

/-- The offset function used before taking the spherical average. -/
def filteredOffset (p h : ℕ) (f : ℝ → ℝ) := offsetDifference^[h] (offsetBox^[p] f)

/-- The multiplier of the compact extension. The extra differences control
small frequencies, while the p box integrals give p powers of decay. -/
theorem filteredOffset_fourier (p h : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ x, |x| > 1 → f x = 0) :
    Continuous (filteredOffset p h f) ∧ HasCompactSupport (filteredOffset p h f) ∧
    ∀ r : ℝ, r ≠ 0 → ‖𝓕 (fun b ↦ (filteredOffset p h f b:ℂ)) r‖ =
      ‖phaseDifference r‖^h * (‖phaseDifference r‖/(2*π*|r|))^p * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖ := by
  have hs₀ : offsetSupport 1 f := fun x hx ↦ hs x (lt_abs.mpr (by rcases hx with H|H; exact Or.inr (by linarith); exact Or.inl H))
  have H (p : ℕ) : Continuous (offsetBox^[p] f) ∧ offsetSupport (1+3*(p:ℝ)) (offsetBox^[p] f) ∧
      ∀ r : ℝ, r ≠ 0 → ‖𝓕 (fun b ↦ (offsetBox^[p] f b:ℂ)) r‖ =
      (‖phaseDifference r‖/(2*π*|r|))^p * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖ := by
    induction p with
    | zero => simpa using And.intro hf hs₀
    | succ p ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨box_continuous ih.1, ?_, fun r hr ↦ ?_⟩
      · convert ih.2.1.box using 1; push_cast; ring
      · rw [offsetBox_fourier ih.1 ih.2.1 r hr,ih.2.2 r hr,pow_succ]; ring
  have T (h : ℕ) : Continuous (filteredOffset p h f) ∧ offsetSupport (1+3*(p:ℝ)+3*(h:ℝ)) (filteredOffset p h f) ∧
      ∀ r : ℝ, r ≠ 0 → ‖𝓕 (fun b ↦ (filteredOffset p h f b:ℂ)) r‖ =
      ‖phaseDifference r‖^h * (‖phaseDifference r‖/(2*π*|r|))^p * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖ := by
    induction h with
    | zero => simpa [filteredOffset] using H p
    | succ h ih =>
      have he : filteredOffset p (h+1) f = offsetDifference (filteredOffset p h f) := Function.iterate_succ_apply' ..
      rw [he]
      refine ⟨diff_continuous ih.1,?_,fun r hr ↦ ?_⟩
      · convert ih.2.1.diff using 1; push_cast; ring
      · have hi := (Complex.continuous_ofReal.comp ih.1).integrable_of_hasCompactSupport
          (μ := volume) (ih.2.1.compact.comp_left (g := Complex.ofRealCLM) rfl)
        rw [offsetDifference_fourier hi,norm_mul,ih.2.2 r hr,pow_succ]; ring
  exact ⟨(T h).1,(T h).2.1.compact,(T h).2.2⟩

private theorem diff_regular {g : ℝ → ℝ} {p : ℕ} (hg : ContDiff ℝ p g) : ContDiff ℝ p (offsetDifference g) :=
  hg.sub (hg.comp (contDiff_id.sub contDiff_const))

private theorem diff_iteratedDeriv {g : ℝ → ℝ} {p : ℕ} (hg : ContDiff ℝ p g) :
    iteratedDeriv p (offsetDifference g) = offsetDifference (iteratedDeriv p g) := by
  funext x
  unfold offsetDifference
  have ht : ContDiff ℝ p (fun x : ℝ ↦ g (x-3)) := hg.comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_fun_sub hg.contDiffAt ht.contDiffAt,
    iteratedDeriv_comp_sub_const]

private theorem box_iteratedDeriv {f : ℝ → ℝ} (hf : Continuous f) (p : ℕ) :
    ContDiff ℝ p (offsetBox^[p] f) ∧ iteratedDeriv p (offsetBox^[p] f) = offsetDifference^[p] f := by
  induction p with
  | zero => simpa using hf
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    have hd := box_derivative ih.1.continuous
    have he : deriv (offsetBox (offsetBox^[p] f)) = offsetDifference (offsetBox^[p] f) := funext fun x ↦ (hd x).deriv
    constructor
    · rw [Nat.cast_succ]
      apply contDiff_succ_iff_deriv.mpr
      exact ⟨fun x ↦ (hd x).differentiableAt,by simp,he.symm ▸ diff_regular ih.1⟩
    · rw [iteratedDeriv_succ',he,diff_iteratedDeriv ih.1,ih.2,Function.iterate_succ_apply']

private theorem filter_derivative {f : ℝ → ℝ} (hf : Continuous f) (p h : ℕ) :
    ContDiff ℝ p (filteredOffset p h f) ∧ iteratedDeriv p (filteredOffset p h f) = offsetDifference^[h+p] f := by
  induction h with
  | zero => simpa [filteredOffset] using box_iteratedDeriv hf p
  | succ h ih =>
    rw [show filteredOffset p (h+1) f = offsetDifference (filteredOffset p h f) from Function.iterate_succ_apply' ..]
    exact ⟨diff_regular ih.1, by rw [diff_iteratedDeriv ih.1,ih.2,Nat.succ_add,Function.iterate_succ_apply']⟩

private theorem diff_agrees_left {f : ℝ → ℝ} (hf : ∀ x, |x| > 1 → f x = 0) (m : ℕ) :
    ∀ t : ℝ, t ≤ 1 → offsetDifference^[m] f t = f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply',offsetDifference,ih x hx,ih _ (by linarith),hf (x-3) (lt_abs.mpr (Or.inr (by linarith))),sub_zero]

/-- On the unit interval the compactly filtered primitive equals the
truncated-power synthesis with its factorial normalization. -/
theorem filteredOffset_on_interval {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ x, |x| > 1 → f x = 0)
    (k h : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    (k.factorial:ℝ) * filteredOffset (k+1) h f t = ∫ b in (-1:ℝ)..t, (t-b)^k * f b := by
  let g := filteredOffset (k+1) h f
  have ⟨hg,hd⟩ := filter_derivative hf (k+1) h
  have hc : HasCompactSupport g := (filteredOffset_fourier (k+1) h hf hs).2.1
  let G (b : ℝ) := g (-b)
  have hr := truncatedPower_recovery k
    (show ContDiff ℝ (k+1:ℕ) G from hg.comp contDiff_neg)
    (show HasCompactSupport G from hc.comp_homeomorph (Homeomorph.neg ℝ)) (-t)
  let ε := (-1:ℝ)^(k+1)
  let V (b : ℝ) := (t-b)^k * iteratedDeriv (k+1) g b
  have he (b : ℝ) : (b- -t)^k * iteratedDeriv (k+1) G b = ε * V (-b) := by
    dsimp only [G,V,ε]; rw [iteratedDeriv_comp_neg,smul_eq_mul]; ring
  simp only [he,integral_const_mul,integral_comp_neg_Ioi,neg_neg,G] at hr
  have hi : (∫ b in Iic t, V b) = (k.factorial:ℝ)* g t := by
    apply mul_left_cancel₀ (show ε ≠ 0 by dsimp [ε]; positivity)
    simpa only [ε,mul_assoc] using hr
  rw [← hi,intervalIntegral.integral_of_le (abs_le.mp ht).1,← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) (-1:ℝ))] with b hb
  have hbne : b ≠ -1 := hb
  by_cases hbt : b ≤ t
  · rw [indicator_of_mem (show b ∈ Iic t from hbt)]
    change (t-b)^k * iteratedDeriv (k+1) (filteredOffset (k+1) h f) b = _
    rw [hd,diff_agrees_left hs _ b (hbt.trans (abs_le.mp ht).2)]
    by_cases hbl : -1 < b
    · rw [indicator_of_mem (show b ∈ Ioc (-1) t from ⟨hbl,hbt⟩)]
    · rw [indicator_of_notMem (show b ∉ Ioc (-1) t from fun h ↦ hbl h.1),hs b (lt_abs.mpr (Or.inr (by grind))),mul_zero]
  · simp only [indicator_of_notMem (show b ∉ Iic t from hbt),indicator_of_notMem (show b ∉ Ioc (-1) t from fun h ↦ hbt h.2)]

theorem filteredOffset_fourier_integrable {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ x, |x| > 1 → f x = 0)
    {p : ℕ} (hp : 2 ≤ p) (h : ℕ) : Integrable (𝓕 (fun x ↦ (filteredOffset p h f x:ℂ))) := by
  let g (x : ℝ) : ℂ := filteredOffset p h f x
  have hd : ContDiff ℝ 2 g := Complex.ofRealCLM.contDiff.comp
    ((filter_derivative hf p h).1.of_le (by exact_mod_cast hp))
  have hc : HasCompactSupport g := (filteredOffset_fourier p h hf hs).2.1.comp_left (g := Complex.ofRealCLM) rfl
  have hi n (hn : n ≤ 2) : Integrable (iteratedDeriv n g) :=
    (hd.continuous_iteratedDeriv _ (by exact_mod_cast hn)).integrable_of_hasCompactSupport (compact_iterated_deriv hc n)
  have hF : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (hd.continuous.integrable_of_hasCompactSupport hc)
  let K := (∫ v, ‖g v‖)+(4*π^2)⁻¹ * ∫ v, ‖iteratedDeriv 2 g v‖
  apply (integrable_inv_one_add_sq.const_mul K).mono' hF.aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  change ‖𝓕 g x‖ ≤ K * (1+x^2)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le hd hi x

/-- The offset multiplier pays for the singular radial density at zero and
for p powers of frequency at infinity. -/
theorem filteredOffset_weight (p h : ℕ) {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β)
    (he : 2*s = 2*β + 2*p+h) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℝ), Continuous f → (∀ x, |x| > 1 → f x = 0) →
      ∀ r : ℝ, r ≠ 0 →
        (1+r^2)^s / |r|^h * ‖𝓕 (fun b ↦ (filteredOffset p h f b:ℂ)) r‖^2 ≤
          K*((1+|r|)^(2*β) * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2) := by
  let K₁ := (2:ℝ)^s * ((6*π)^h * 3^p)^2
  let K₂ := (2:ℝ)^s * ((2:ℝ)^h * (1/π)^p)^2
  refine ⟨max K₁ K₂, lt_of_lt_of_le (by dsimp [K₁]; positivity) (le_max_left ..), fun f hf hf0 r hr ↦ ?_⟩
  let x := |r|
  have hx : 0 < x := abs_pos.mpr hr
  have hx2 : r^2 = x^2 := (sq_abs _).symm
  let m := ‖phaseDifference r‖
  have h₁ : m ≤ 2 := (phaseDifference_le r).1
  have h₂ : m ≤ 6*π*x := (phaseDifference_le r).2
  have hm : 0 ≤ m := norm_nonneg _
  let v := m/(2*π*x)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hden : 0 < 2*π*x := by positivity
  rw [(filteredOffset_fourier p h hf hf0).2.2 r hr,mul_pow, ← mul_assoc,max_mul_of_nonneg _ _ (by positivity)]
  change (1+r^2)^s / x^h * (m^h*v^p)^2 * _ ≤ _
  by_cases hsmall : x ≤ 1
  · apply le_max_of_le_left
    have hW : (1+r^2)^s ≤ 2^s :=
      Real.rpow_le_rpow (by positivity) (by rw [hx2]; nlinarith [pow_le_one₀ hx.le hsmall (n := 2)]) hs
    have hvl : v ≤ 3 := (div_le_iff₀ hden).mpr (by linarith)
    have hM : m^h*v^p ≤ (6*π)^h*3^p*x^h := by
      calc
        _ ≤ (6*π*x)^h*3^p := mul_le_mul (pow_le_pow_left₀ hm h₂ _) (pow_le_pow_left₀ hv hvl _) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    have hsq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hm _) (pow_nonneg hv _)) hM 2
    have hX : x^h ≤ 1 := pow_le_one₀ hx.le hsmall
    have hw' : 1 ≤ (1+x)^(2*β) := Real.one_le_rpow (by linarith) (by positivity)
    calc
      _ ≤ (2^s/x^h * (((6*π)^h*3^p)*x^h)^2) * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2 := by gcongr
      _ = K₁*x^h * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2 := by dsimp [K₁]; field_simp
      _ ≤ K₁*(1+x)^(2*β) * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2 := by gcongr; exact hX.trans hw'
      _ = _ := by ring
  · have hx1 : 1 ≤ x := le_of_not_ge hsmall
    apply le_max_of_le_right
    have hW : (1+r^2)^s ≤ 2^s * x^(2*s) := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1+r^2) (show 1+r^2 ≤ 2*x^2 by rw [hx2]; nlinarith [one_le_pow₀ hx1 (n := 2)]) hs
      rwa [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul hx.le 2 s] at h
    have hvl : v ≤ (1/π)/x := by dsimp [v]; rw [div_le_div_iff₀ hden hx]; nlinarith [mul_le_mul_of_nonneg_right h₁ hx.le,Real.pi_pos,div_mul_cancel₀ (1:ℝ) Real.pi_ne_zero]
    have hM : m^h*v^p ≤ (2:ℝ)^h*(1/π)^p / x^p := by
      calc
        _ ≤ (2:ℝ)^h*((1/π)/x)^p := by gcongr
        _ = _ := by rw [div_pow]; ring
    have hcancel : x^(2*s) = x^(2*β) * x^(2*p) * x^h := by
      rw [he,Real.rpow_add hx,Real.rpow_add hx]
      norm_cast
    calc
      _ ≤ (2^s*x^(2*s)/x^h * ((2:ℝ)^h*(1/π)^p/x^p)^2) * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2 := by gcongr
      _ = K₂*x^(2*β) * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2 := by rw [hcancel,Nat.mul_comm 2 p,pow_mul]; dsimp [K₂]; field_simp
      _ ≤ K₂*(1+x)^(2*β) * ‖𝓕 (fun b ↦ (f b:ℂ)) r‖^2 := by gcongr; linarith
      _ = _ := by ring

end ShallowSobolev
