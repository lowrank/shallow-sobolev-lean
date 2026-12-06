module

public import ShallowSobolev.FrozenFamily
public import ShallowSobolev.TiltedSpectrum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # Fourier estimates for one averaged torus test

The frozen profiles are averaged in the Banach space of continuous functions.
Thus every Fourier coefficient and every bounded real response uses exactly
the same test. Convexity preserves the full sum of squared coefficients.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set UnitAddTorus
open scoped Real InnerProductSpace ENNReal

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

def coefficientMap {d : ℕ} (v : Fin d → ℤ) : C(UnitAddTorus (Fin d),ℂ) →L[ℝ] ℂ :=
  let f : C(UnitAddTorus (Fin d),ℂ) →ₗ[ℝ] ℂ := {
    toFun := fun U ↦ mFourierCoeff U v
    map_add' := by
      intro U W
      simp only [mFourierCoeff,ContinuousMap.add_apply,smul_add]
      exact integral_add (((mFourier (-v)).continuous.smul U.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((mFourier (-v)).continuous.smul W.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := by
      intro c U
      simp only [mFourierCoeff,ContinuousMap.smul_apply,RingHom.id_apply,smul_comm _ c,integral_smul] }
  f.mkContinuous 1 (by
    intro U
    change ‖∫ x, mFourier (-v) x • U x‖≤1*‖U‖
    simpa only [probReal_univ,mul_one,one_mul] using
      norm_integral_le_of_norm_le_const (μ := volume) (f := fun x ↦ mFourier (-v) x • U x)
        (.of_forall fun x ↦ by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((mFourier (-v)).norm_coe_le_norm x |>.trans_eq mFourier_norm)).trans (U.norm_coe_le_norm x)))

theorem maskedPacket_slope_continuous {h : ℕ} (A : C(UnitAddTorus (Fin h),ℂ)) (B : C(UnitAddCircle,ℂ))
    (P : C(UnitAddTorus (Fin (h+1)),ℂ)) (q : ℤ) : Continuous (maskedPacket A B P q) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := Space h × UnitAddTorus (Fin (h+1))
  have hθ : Continuous (fun z : X ↦ angularPart z.2) := continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd
  have ht : Continuous (fun z : X ↦ z.2 (Fin.last h)) := (continuous_apply _).comp continuous_snd
  have hσ : Continuous (fun z : X ↦ chartShear z.1 z.2) :=
    (continuous_angleOffset h).comp (hθ.prodMk (ht.add (continuous_quotient_mk'.comp (continuous_fst.inner ((foldedLift_continuous h).comp hθ)))))
  exact (((A.continuous.comp hθ).mul ((fourier q).continuous.comp ht)).mul (P.continuous.comp hσ)).mul (B.continuous.comp ((continuous_apply _).comp hσ))

theorem frozenFamily_continuous {h K V : ℕ} [NeZero K] (I : Finset ℕ) (q : ℕ → ℕ) (G : ∀ j, OffsetGrouping V (q j))
    (F : ℕ → Finset (GridCell h K V)) (R : ℕ) (c : ℕ → ℝ) (B : GridCell h K V → C(UnitAddCircle,ℂ)) :
    Continuous (frozenFamily I q G F R c B) := by
  apply continuous_finsetSum; intro j _
  have h₁ : Continuous ((G j).main (F j) R) := continuous_finsetSum _ (fun _ _ ↦ maskedPacket_slope_continuous ..)
  have h₂ : Continuous ((G j).correction (F j) R B) := continuous_finsetSum _ (fun _ _ ↦ maskedPacket_slope_continuous ..)
  exact (h₁.sub h₂).const_smul (c j)

def slopeBlend {h d : ℕ} {ι : Type*} (S : Finset ι) (w : ι → Space h → ℝ)
    (U : ι → Space h → C(UnitAddTorus (Fin d),ℂ)) (ζ : Space h) := ∑ i∈S, w i ζ • U i ζ

theorem slopeBlend_continuousOn {h d : ℕ} {ι : Type*} {D : Set (Space h)} (S : Finset ι) (w : ι → Space h → ℝ)
    (U : ι → Space h → C(UnitAddTorus (Fin d),ℂ)) (hw : ∀ i∈S, ContinuousOn (w i) D) (hU : ∀ i∈S, Continuous (U i)) :
    ContinuousOn (slopeBlend S w U) D := continuousOn_finsetSum _ fun i hi ↦ (hw i hi).smul (hU i hi).continuousOn

private theorem norm_sq_convex_sum {ι : Type*} (S : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i∈S, 0≤w i) (hs : ∑ i∈S, w i=1) :
    ‖∑ i∈S, w i • z i‖^2≤∑ i∈S, w i*‖z i‖^2 := by
  have H : ‖∑ i∈S, w i • z i‖≤∑ i∈S, w i*‖z i‖ := by
    apply (norm_sum_le ..).trans_eq
    apply sum_congr rfl; intro i hi; rw [norm_smul,Real.norm_of_nonneg (hw i hi)]
  exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans ((convexOn_pow (𝕜 := ℝ) 2).map_sum_le hw hs (fun i _ ↦ norm_nonneg (z i)))

theorem sampledSpectrum_blend {h : ℕ} {ι : Type*} (S : Finset ι) (w : ι → Space h → ℝ)
    (U : ι → Space h → C(UnitAddTorus (Fin (h+1)),ℂ)) (ζ : Space h) (hw : ∀ i∈S, 0≤w i ζ)
    (hs : ∑ i∈S, w i ζ=1) (p l : ℕ) (K : ℝ) (M : Finset ℤ) (T : Finset (Fin h → ℤ)) :
    sampledSpectrum p l K ζ M T (slopeBlend S w U ζ) ≤ ∑ i∈S, w i ζ*sampledSpectrum p l K ζ M T (U i ζ) := by
  let v (a : Fin h → ℤ) (m : ℤ) := Fin.snoc (α := fun _ ↦ ℤ) a m
  have H (m a) : ‖coefficientMap (v a m) (slopeBlend S w U ζ)‖^2≤∑ i∈S, w i ζ*‖coefficientMap (v a m) (U i ζ)‖^2 := by
    simp only [slopeBlend,map_sum,map_smul]
    exact norm_sq_convex_sum S _ _ hw hs
  calc
    _ ≤ ∑ m∈M, (1+|(m:ℝ)|)^(2*p)*∑ a∈T, tiltWeight l K (latticePoint 1 a) m ζ*
          ∑ i∈S, w i ζ*‖coefficientMap (v a m) (U i ζ)‖^2 := by
      apply sum_le_sum; intro m _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_left (H m a) (zero_le_one.trans (tiltWeight_one_le ..))
    _ = _ := by
      simp only [sampledSpectrum,mul_sum]
      rw [sum_comm (s := S)]
      apply sum_congr rfl; intro m _
      rw [sum_comm (s := S)]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro i _
      change _=w i ζ*(_*(_*‖coefficientMap (v a m) (U i ζ)‖^2))
      ring

/-- The squared Fourier mass at offset order 2p+h for the integrated test.
The factor K^h has already been included on the frozen side. -/
theorem blend_average_energy {h l : ℕ} (hl : h<2*l) {D : Set (Space h)} (hD : IsCompact D) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type} (S : Finset ι) (w : ι → Space h → ℝ) (U : ι → Space h → C(UnitAddTorus (Fin (h+1)),ℂ)),
    (∀ i∈S, ContinuousOn (w i) D ∧ Continuous (U i)) → (∀ ζ∈D, (∀ i∈S, 0≤w i ζ) ∧ ∑ i∈S, w i ζ=1) →
    ∀ (p : ℕ) (K E : ℝ), 1≤K → (∀ i∈S, ∀ ζ∈D, ∀ M T, K^h*sampledSpectrum p l K ζ M T (U i ζ)≤E) →
    ∀ (M : Finset ℤ) (T : Finset (Fin h → ℤ)), (∑ m∈M, (1+|(m:ℝ)|)^(2*p+h)*∑ a∈T,
      ‖coefficientMap (Fin.snoc (α := fun _ ↦ ℤ) a m) (∫ ζ in D, slopeBlend S w U ζ)‖^2)≤C*(volume.real D*E) := by
  obtain ⟨C,hC,H⟩ := tilted_spectrum_average hl hD.measurableSet hD.measure_lt_top
  refine ⟨C,hC,?_⟩
  intro ι S w U hw hs p K E hK hE M T
  let B := slopeBlend S w U
  have hB := slopeBlend_continuousOn S w U (fun i hi ↦ (hw i hi).1) (fun i hi ↦ (hw i hi).2)
  have hi : IntegrableOn B D := hB.integrableOn_compact hD
  let c (m : ℤ) (a : Fin h → ℤ) := coefficientMap (Fin.snoc (α := fun _ ↦ ℤ) a m)
  have hK' : 0<K^h := pow_pos (lt_of_lt_of_le zero_lt_one hK) _
  have HH := H p K hK M T (fun m a ζ ↦ c m a (B ζ)) (E/K^h)
    (fun m _ a _ ↦ ((c m a).integrable_comp hi).aestronglyMeasurable) (fun ζ hζ ↦ by
      change sampledSpectrum p l K ζ M T (B ζ)≤E/K^h
      apply (sampledSpectrum_blend S w U ζ (hs ζ hζ).1 (hs ζ hζ).2 p l K M T).trans
      calc
        _ ≤ ∑ i∈S, w i ζ*(E/K^h) := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          ((le_div_iff₀' hK').mpr (hE i hi ζ hζ M T)) ((hs ζ hζ).1 i hi)
        _ = _ := by rw [← sum_mul,(hs ζ hζ).2,one_mul])
  simp_rw [(c _ _).integral_comp_comm hi] at HH
  exact HH.trans_eq (by field_simp)

end ShallowSobolev
