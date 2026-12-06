module

public import ShallowSobolev.TiltedParseval

/-! # The slope average in the critical norm

Each angular profile is the chart representative of one offset Fourier mode.
Summing the shifted Bessel inequality after slope integration gives a bound
uniform in every finite angular and offset frequency truncation.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Finset Set Filter
open scoped SchwartzMap ENNReal

namespace ShallowSobolev

/-- The Fourier form of slope averaging. The critical squared offset weight
is `2*p+h`. The right-hand side uses `2*p` offset powers and finitely
many ordinary angular derivative energies. Profiles may vary with the slope. -/
theorem tilted_average {h l : ℕ} (hl : h < 2*l) {D : Set (Space h)} (hD : volume D < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) (K : ℝ), 1 ≤ K →
      ∀ (M : Finset ℤ) (S : Finset (Fin h → ℤ)) (f : ℤ → Space h → 𝓢(Space h,ℂ)),
        (∀ m ∈ M, ∀ ζ, tsupport (f m ζ) ⊆ physicalCube h 1) →
        (∀ m ∈ M, IntegrableOn (fun ζ ↦ angularDerivativeEnergy K l (f m ζ)) D) →
        (∀ m ∈ M, ∀ a ∈ S, AEStronglyMeasurable
          (fun ζ ↦ 𝓕 (f m ζ) (latticePoint 1 a-(m:ℝ) • ζ)) (volume.restrict D)) →
        (∑ m ∈ M, (1+|(m:ℝ)|)^(2*p+h)*
          ∑ a ∈ S, ‖∫ ζ in D, 𝓕 (f m ζ) (latticePoint 1 a-(m:ℝ) • ζ)‖^2) ≤
        C*K^h*∑ m ∈ M, (1+|(m:ℝ)|)^(2*p)*(∫ ζ in D, angularDerivativeEnergy K l (f m ζ)) := by
  obtain ⟨C,hC,H⟩ := tilted_coefficient_estimate hl hD
  refine ⟨C,hC,fun p K hK M S f hs hE hmeas ↦ ?_⟩
  have hk := zero_lt_one.trans_le hK
  have hck : 0 ≤ C*K^h := mul_nonneg hC.le (pow_nonneg hk.le _)
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  let ν := (1+|(m:ℝ)|)
  let z (a : Fin h → ℤ) (ζ : Space h) := 𝓕 (f m ζ) (latticePoint 1 a-(m:ℝ) • ζ)
  let W (a : Fin h → ℤ) (ζ : Space h) := tiltWeight l K (latticePoint 1 a) m ζ
  let e (a : Fin h → ℤ) (ζ : Space h) := W a ζ*‖z a ζ‖^2
  have hw (a : Fin h → ℤ) (ζ : Space h) : 1 ≤ W a ζ := tiltWeight_one_le ..
  have hen (a : Fin h → ℤ) (ζ : Space h) : 0 ≤ e a ζ := mul_nonneg ((zero_le_one.trans (hw a ζ))) (sq_nonneg _)
  have he (a : Fin h → ℤ) (ζ : Space h) : e a ζ ≤ angularDerivativeEnergy K l (f m ζ) := by
    simpa [e,z,W,tiltWeight] using shifted_chart_weighted hk l (f m ζ) (hs m hm ζ) ((m:ℝ) • ζ) {a}
  have hi (a : Fin h → ℤ) (ha : a ∈ S) : IntegrableOn (e a) D := by
    have hwc : Continuous (W a) := by unfold W tiltWeight; fun_prop
    apply (hE m hm).mono' (hwc.aestronglyMeasurable.mul ((hmeas m hm a ha).norm.pow 2))
    exact .of_forall fun ζ ↦ by change ‖e a ζ‖ ≤ _; rw [Real.norm_of_nonneg (hen a ζ)]; exact he a ζ
  have hz (a : Fin h → ℤ) (ha : a ∈ S) : IntegrableOn (z a) D := by
    apply ((integrable_const (1:ℝ)).add (hi a ha)).mono' (hmeas m hm a ha)
    refine .of_forall fun ζ ↦ ?_
    change ‖z a ζ‖ ≤ 1+W a ζ*‖z a ζ‖^2
    nlinarith [sq_nonneg (‖z a ζ‖-1/2),mul_le_mul_of_nonneg_right (hw a ζ) (sq_nonneg ‖z a ζ‖)]
  have hline := calc
    ν^h*(∑ a ∈ S, ‖∫ ζ in D, z a ζ‖^2)
        ≤ ∑ a ∈ S, C*K^h*∫ ζ in D, e a ζ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun a ha ↦ H K hK _ m _ (hz a ha) (hi a ha)
    _ = C*K^h*∫ ζ in D, ∑ a ∈ S, e a ζ := by rw [integral_finsetSum _ hi,Finset.mul_sum]
    _ ≤ C*K^h*∫ ζ in D, angularDerivativeEnergy K l (f m ζ) := by
      apply mul_le_mul_of_nonneg_left _ hck
      exact integral_mono (integrable_finsetSum _ hi) (hE m hm) (fun ζ ↦
        shifted_chart_weighted hk l (f m ζ) (hs m hm ζ) ((m:ℝ) • ζ) S)
  calc
    _ = ν^(2*p)*(ν^h*(∑ a ∈ S, ‖∫ ζ in D, z a ζ‖^2)) := by rw [pow_add,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hline (by dsimp [ν]; positivity)).trans_eq (by ring)

end ShallowSobolev
