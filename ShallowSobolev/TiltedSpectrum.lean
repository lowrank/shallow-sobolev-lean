module

public import ShallowSobolev.TiltedAverage

/-! # Slope averaging under a uniform bound for the full spectrum

The weights of the frozen grids can depend on the slope. Only the
Fourier coefficients of their finite combination need to be measurable.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter FourierTransform
open scoped ENNReal SchwartzMap

namespace ShallowSobolev

theorem tilted_spectrum_average {h l : ℕ} (hl : h<2*l) {D : Set (Space h)} (hmD : MeasurableSet D) (hD : volume D<∞) :
    ∃ C : ℝ, 0<C ∧ ∀ (p : ℕ) (K : ℝ), 1≤K →
      ∀ (M : Finset ℤ) (S : Finset (Fin h → ℤ)) (z : ℤ → (Fin h → ℤ) → Space h → ℂ) (E : ℝ),
      (∀ m∈M, ∀ a∈S, AEStronglyMeasurable (z m a) (volume.restrict D)) →
      (∀ ζ∈D, (∑ m∈M, (1+|(m:ℝ)|)^(2*p)*∑ a∈S,
        tiltWeight l K (latticePoint 1 a) m ζ*‖z m a ζ‖^2)≤E) →
      (∑ m∈M, (1+|(m:ℝ)|)^(2*p+h)*∑ a∈S, ‖∫ ζ in D, z m a ζ‖^2)≤C*K^h*(volume.real D*E) := by
  obtain ⟨C,hC,H⟩ := tilted_coefficient_estimate hl hD
  refine ⟨C,hC,?_⟩
  intro p K hK M S z E hz hE
  let ν (m : ℤ) := 1+|(m:ℝ)|
  let w (m : ℤ) := (ν m)^(2*p)
  let e (m : ℤ) (a : Fin h → ℤ) (ζ : Space h) := tiltWeight l K (latticePoint 1 a) m ζ*‖z m a ζ‖^2
  have hw (m : ℤ) : 1≤w m := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have he₀ (m a ζ) : 0≤e m a ζ := mul_nonneg (zero_le_one.trans (tiltWeight_one_le ..)) (sq_nonneg _)
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hD⟩
  have hζ : ∀ᵐ ζ ∂μ, ζ∈D := ae_restrict_mem hmD
  have hi (m) (hm : m∈M) (a) (ha : a∈S) : Integrable (e m a) μ := by
    have hW : Continuous (tiltWeight l K (latticePoint 1 a) m) := by unfold tiltWeight; fun_prop
    apply (integrable_const E).mono' (hW.aestronglyMeasurable.mul ((hz m hm a ha).norm.pow 2))
    filter_upwards [hζ] with ζ hζ
    change ‖e m a ζ‖≤E
    rw [Real.norm_of_nonneg (he₀ ..)]
    exact (single_le_sum (fun i _ ↦ he₀ m i ζ) ha).trans ((le_mul_of_one_le_left (sum_nonneg (fun i _ ↦ he₀ m i ζ)) (hw m)).trans
      ((single_le_sum (fun i _ ↦ mul_nonneg (zero_le_one.trans (hw i)) (sum_nonneg (fun j _ ↦ he₀ i j ζ))) hm).trans (hE ζ hζ)))
  have hzi (m) (hm : m∈M) (a) (ha : a∈S) : Integrable (z m a) μ := by
    apply ((integrable_const (1:ℝ)).add (hi m hm a ha)).mono' (hz m hm a ha)
    refine .of_forall (fun ζ ↦ ?_)
    change ‖z m a ζ‖≤1+tiltWeight l K (latticePoint 1 a) m ζ*‖z m a ζ‖^2
    nlinarith [sq_nonneg (‖z m a ζ‖-1/2),mul_le_mul_of_nonneg_right (tiltWeight_one_le l K (latticePoint 1 a) m ζ) (sq_nonneg ‖z m a ζ‖)]
  have hem (m) (hm : m∈M) : Integrable (fun ζ ↦ w m*∑ a∈S, e m a ζ) μ :=
    (integrable_finsetSum _ (hi m hm)).const_mul _
  have HK : 0≤C*K^h := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hK) _)
  calc
    _ ≤ C*K^h*∑ m∈M, ∫ ζ, w m*∑ a∈S, e m a ζ ∂μ := by
      rw [Finset.mul_sum]; apply sum_le_sum; intro m hm
      rw [pow_add,mul_assoc,Finset.mul_sum,Finset.mul_sum,integral_const_mul,integral_finsetSum _ (hi m hm),Finset.mul_sum,Finset.mul_sum]
      apply sum_le_sum; intro a ha
      have H₁ := H K hK (latticePoint 1 a) m (z m a) (hzi m hm a ha) (hi m hm a ha)
      exact (mul_le_mul_of_nonneg_left H₁ (zero_le_one.trans (hw m))).trans_eq (by dsimp [w,ν,e,μ]; ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ HK
      rw [← integral_finsetSum _ hem]
      exact (integral_mono_ae (integrable_finsetSum _ hem) (integrable_const E) (hζ.mono (fun ζ hζ ↦ hE ζ hζ))).trans_eq (by
        simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,μ])

end ShallowSobolev
