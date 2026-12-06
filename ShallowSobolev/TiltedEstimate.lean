module

public import ShallowSobolev.Problem
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Averaging the angular slope

At offset frequency `m`, the angular Fourier variable becomes `a-mζ`.
Integrating an inverse polynomial weight in `ζ` gains a factor
`(K/(1+|m|))^h`. Weighted Cauchy--Schwarz converts this gain into the
`h/2` offset derivatives needed for the common test.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace ShallowSobolev

def tiltWeight {h : ℕ} (l : ℕ) (K : ℝ) (a : Space h) (m : ℤ) (ζ : Space h) : ℝ :=
  (1+(‖a-(m:ℝ) • ζ‖/K)^2)^l

theorem tiltWeight_one_le {h : ℕ} (l : ℕ) (K : ℝ) (a : Space h) (m : ℤ) (ζ : Space h) :
    1 ≤ tiltWeight l K a m ζ := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

private theorem slope_kernel_integrable {h l : ℕ} (hl : h < 2*l) :
    Integrable (fun x : Space h ↦ ((1+‖x‖^2)^l)⁻¹) := by
  have hlt : (Module.finrank ℝ (Space h):ℝ) < 2*(l:ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hl
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Space h))) hlt
  apply hi.congr
  exact .of_forall fun x ↦ by
    dsimp only; rw [show -(2*(l:ℝ))/2=-(l:ℝ) by ring,Real.rpow_neg (by positivity),Real.rpow_natCast]

/-- A uniform estimate over any finite-volume set of slopes. Constants can
depend on its volume. Restricting to a cube gives the slope distribution used
in the note after division by that cube's volume. -/
theorem slope_weight_decay {h l : ℕ} (hl : h < 2*l) {D : Set (Space h)} (hD : volume D < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 1 ≤ K → ∀ (a : Space h) (m : ℤ),
      (∫ ζ in D, (tiltWeight l K a m ζ)⁻¹) ≤ C*min 1 ((K/(1+|(m:ℝ)|))^h) := by
  let f (x : Space h) := ((1+‖x‖^2)^l)⁻¹
  let J := ∫ x, f x
  have hf : Integrable f := slope_kernel_integrable hl
  have hJ : 0 ≤ J := integral_nonneg (fun x ↦ by dsimp [f]; positivity)
  let C := 1+volume.real D+(2:ℝ)^h*J
  have hvol : 0 ≤ volume.real D := ENNReal.toReal_nonneg
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hc,fun K hK a m ↦ ?_⟩
  have hk : 0 < K := zero_lt_one.trans_le hK
  let w := tiltWeight l K a m
  have hW (x : Space h) : 1 ≤ w x := tiltWeight_one_le ..
  have hwpos (x : Space h) : 0 < w x := zero_lt_one.trans_le (hW x)
  have hmeas : Continuous (fun x ↦ (w x)⁻¹) := by
    apply Continuous.inv₀ _ (fun x ↦ (hwpos x).ne')
    change Continuous (fun x ↦ (1+(‖a-(m:ℝ) • x‖/K)^2)^l); fun_prop
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD⟩
  have hi : IntegrableOn (fun x ↦ (w x)⁻¹) D :=
    (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (inv_nonneg.mpr (hwpos x).le)]; exact inv_le_one_of_one_le₀ (hW x))
  have h₁ : (∫ ζ in D, (w ζ)⁻¹) ≤ volume.real D := by
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun x ↦ inv_le_one_of_one_le₀ (hW x))
  rw [mul_min_of_nonneg _ _ hc.le,mul_one]
  have hvC : volume.real D ≤ C := by dsimp [C]; linarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^h) hJ]
  apply le_min (h₁.trans hvC)
  by_cases hm : m=0
  · subst m
    simpa only [Int.cast_zero,abs_zero,add_zero,div_one] using
      h₁.trans (hvC.trans
        (le_mul_of_one_le_right hc.le (one_le_pow₀ hK)))
  · have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    have hma : 1 ≤ |(m:ℝ)| := by exact_mod_cast (Int.one_le_abs hm)
    have hz := abs_pos.mpr hm'
    let b := -(m:ℝ)/K
    have hb : b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hm') hk.ne'
    have hform (ζ : Space h) : (w ζ)⁻¹=f (K⁻¹ • a + b • ζ) := by
      have heq : K⁻¹ • a + b • ζ=K⁻¹ • (a-(m:ℝ) • ζ) := by
        rw [smul_sub,smul_smul,sub_eq_add_neg]; dsimp [b]; rw [neg_div,div_eq_inv_mul,neg_smul]
      simp only [heq,f,w,tiltWeight,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),div_eq_inv_mul]
    have hi' : Integrable (fun ζ : Space h ↦ f (K⁻¹ • a+b • ζ)) := (hf.comp_add_left _).comp_smul hb
    have hall : (∫ ζ, f (K⁻¹ • a+b • ζ)) = (K/|(m:ℝ)|)^h*J := by
      rw [Measure.integral_comp_smul (volume : Measure (Space h)) (fun t ↦ f (K⁻¹ • a+t)) b,finrank_euclideanSpace_fin,
        integral_add_left_eq_self,smul_eq_mul,abs_inv,abs_pow]
      congr 1
      simp [b,abs_div,abs_of_pos hk,div_pow]
    have hz' : (K/|(m:ℝ)|)^h ≤ (2:ℝ)^h*(K/(1+|(m:ℝ)|))^h := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (div_nonneg hk.le hz.le)
      rw [← mul_div_assoc,div_le_div_iff₀ hz (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hma hk.le]
    change (∫ ζ in D, (w ζ)⁻¹) ≤ _
    simp_rw [hform]
    calc
      _ ≤ ∫ ζ, f (K⁻¹ • a+b • ζ) := setIntegral_le_integral hi' (.of_forall fun x ↦ by dsimp [f]; positivity)
      _ = _ := hall
      _ ≤ _ := (mul_le_mul_of_nonneg_right hz' hJ).trans (by
        rw [mul_right_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]; linarith)

/-- Weighted Cauchy--Schwarz for a single Fourier coefficient. -/
private theorem weighted_coefficient {X : Type*} [MeasurableSpace X] {μ : Measure X} {z : X → ℂ}
    {w : X → ℝ} (hw : ∀ x, 0 < w x) {I : ℝ} (hI : 0 < I)
    (hi : Integrable (fun x ↦ (w x)⁻¹) μ) (hbound : (∫ x, (w x)⁻¹ ∂μ) ≤ I)
    (hz : Integrable z μ) (hE : Integrable (fun x ↦ w x*‖z x‖^2) μ) :
    ‖∫ x, z x ∂μ‖^2 ≤ I * ∫ x, w x*‖z x‖^2 ∂μ := by
  let L := ∫ x, ‖z x‖ ∂μ
  have hL : 0 ≤ L := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hyoung (t : ℝ) (x : X) : (2*t)*‖z x‖ ≤ w x*‖z x‖^2+t^2*(w x)⁻¹ := by
    apply (mul_le_mul_iff_left₀ (hw x)).mp
    rw [add_mul,mul_assoc (t^2),inv_mul_cancel₀ (hw x).ne',mul_one]
    nlinarith [sq_nonneg (w x*‖z x‖-t)]
  have line (t : ℝ) : 2*t*L ≤ (∫ x, w x*‖z x‖^2 ∂μ)+t^2*I := by
    have hi' := integral_mono (hz.norm.const_mul (2*t)) (hE.add (hi.const_mul (t^2))) (hyoung t)
    simp only [Pi.add_apply] at hi'
    rw [integral_const_mul,integral_add hE (hi.const_mul _),integral_const_mul] at hi'
    exact hi'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)) _)
  have h := line (L/I)
  field_simp at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans (by
    change L^2 ≤ _; nlinarith)

/-- Averaging gains exactly `h` powers in the squared offset frequency. The
function `z` at a fixed frequency may depend on the slope. -/
theorem tilted_coefficient_estimate {h l : ℕ} (hl : h < 2*l) {D : Set (Space h)} (hD : volume D < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 1 ≤ K → ∀ (a : Space h) (m : ℤ) (z : Space h → ℂ),
      IntegrableOn z D → IntegrableOn (fun ζ ↦ tiltWeight l K a m ζ*‖z ζ‖^2) D →
      (1+|(m:ℝ)|)^h*‖∫ ζ in D, z ζ‖^2 ≤
        C*K^h*(∫ ζ in D, tiltWeight l K a m ζ*‖z ζ‖^2) := by
  obtain ⟨C,hC,H⟩ := slope_weight_decay hl hD
  refine ⟨C,hC,fun K hK a m z hz hE ↦ ?_⟩
  let w := tiltWeight l K a m
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hw (x : Space h) : 0 < w x := zero_lt_one.trans_le (tiltWeight_one_le ..)
  have hW : Continuous (fun x ↦ (w x)⁻¹) := by
    apply Continuous.inv₀ _ (fun x ↦ (hw x).ne')
    change Continuous (fun x ↦ (1+(‖a-(m:ℝ) • x‖/K)^2)^l); fun_prop
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD⟩
  have hi : IntegrableOn (fun x ↦ (w x)⁻¹) D :=
    (integrable_const (1:ℝ)).mono' hW.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hw x).le)]; exact inv_le_one_of_one_le₀ (tiltWeight_one_le ..))
  have hb := (H K hK a m).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hC.le)
  have he := weighted_coefficient hw (by positivity : 0 < C*(K/(1+|(m:ℝ)|))^h) hi hb hz hE
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1+|(m:ℝ)|)^h)).trans_eq ?_
  dsimp only [w]; rw [div_pow]; field_simp

end ShallowSobolev
