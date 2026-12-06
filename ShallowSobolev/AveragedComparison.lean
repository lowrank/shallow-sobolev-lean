module

public import ShallowSobolev.TorusAverage
public import ShallowSobolev.CarrierSpectrum

/-! # The same averaged test in the energy and the response estimates -/

@[expose] public noncomputable section

open Finset MeasureTheory Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

def networkMap {h n : ℕ} (k L : ℕ) (G : Network (h+1) n) :
    C(UnitAddTorus (Fin (h+1)),ℝ) →L[ℝ] ℝ :=
  let f : C(UnitAddTorus (Fin (h+1)),ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun U ↦ networkTorusResponse k L G U
    map_add' := by
      intro U V
      unfold networkTorusResponse Network.ridgeFunctional
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _; split_ifs
      · simp only [signedOrbitAverage,ContinuousMap.add_apply,smul_add,sum_add_distrib,mul_add]
      · simp
    map_smul' := by
      intro c U
      simp only [networkTorusResponse,Network.ridgeFunctional,signedOrbitAverage,ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl; intro i _
      split_ifs
      · simp only [mul_sum]; apply sum_congr rfl; intro g _; ring
      · rw [mul_zero] }
  ⟨f,network_response_continuous_parameter G _ (fun x ↦ continuous_eval_const x)⟩

def radialMap {h : ℕ} (k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ) :
    C(UnitAddTorus (Fin (h+1)),ℝ) →L[ℝ] ℝ :=
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  (c*(Real.sqrt I.card)⁻¹) • ∑ i∈I, ((q i:ℝ)^β)⁻¹ • carrierMap h k L (q i)

theorem radialMap_apply {h : ℕ} (k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (U : C(UnitAddTorus (Fin (h+1)),ℝ)) :
    radialMap k I q c U=targetTorusResponse k (criticalWindow (h+1) k) I q c U := by
  rw [target_carrier_sum]; simp only [radialMap,_root_.smul_apply,_root_.sum_apply,smul_eq_mul]; rfl

private theorem offset_mass_le_rectangle {h M : ℕ} (T : Finset (Fin (h+1) → ℤ))
    (z : (Fin (h+1) → ℤ) → ℂ) {E : ℝ}
    (H : ∀ (A : Finset ℤ) (B : Finset (Fin h → ℤ)), (∑ m∈A, (1+|(m:ℝ)|)^M*∑ a∈B,
      ‖z (Fin.snoc (α := fun _ ↦ ℤ) a m)‖^2)≤E) :
    (∑ v∈T, (1+|(v (Fin.last h):ℝ)|)^M*‖z v‖^2)≤E := by
  classical
  let e := Fin.snocEquiv (n := h) (fun _ ↦ ℤ)
  let S := T.map e.symm.toEmbedding
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  let f (x : ℤ × (Fin h → ℤ)) := (1+|(x.1:ℝ)|)^M*‖z (e x)‖^2
  have hs : S ⊆ A ×ˢ B := fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  calc
    _ = ∑ x∈S, f x := by simp only [S,sum_map,Function.Embedding.coeFn_mk,f,Equiv.apply_symm_apply]; rfl
    _ ≤ ∑ x∈A ×ˢ B, f x := sum_le_sum_of_subset_of_nonneg hs (fun x _ _ ↦ by dsimp [f]; positivity)
    _ ≤ _ := by simpa only [sum_product,f,e,Fin.snocEquiv,mul_sum,Equiv.coe_fn_mk] using H A B

theorem leakage_of_average {h d : ℕ} {D : Set (Space h)} (hD : IsCompact D) {ι : Type}
    (S : Finset ι) (w : ι → Space h → ℝ) (U : ι → Space h → C(UnitAddTorus (Fin d),ℂ))
    (hw : ∀ i∈S, ContinuousOn (w i) D ∧ Continuous (U i)) (hs : ∀ ζ∈D, (∀ i∈S, 0≤w i ζ) ∧ ∑ i∈S, w i ζ=1)
    (T : Finset (Fin d → ℤ)) (t : ℕ) {E : ℝ} (hE : ∀ i∈S, ∀ ζ∈D, weightedSpectrum T t (U i ζ)≤E) :
    weightedSpectrum T t (∫ ζ in D, slopeBlend S w U ζ)≤volume.real D*E := by
  let B := slopeBlend S w U
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hD.measure_lt_top⟩
  have hd : ∀ᵐ ζ ∂μ, ζ∈D := ae_restrict_mem hD.measurableSet
  have hi : Integrable B μ := (slopeBlend_continuousOn S w U (fun i hi ↦ (hw i hi).1) (fun i hi ↦ (hw i hi).2)).integrableOn_compact hD
  let a (v : Fin d → ℤ) := (1+modeMass v)^t
  have ha (v) : 0≤a v := pow_nonneg (by linarith [modeMass_nonneg v]) _
  have hI (v) : Integrable (fun ζ ↦ a v*‖coefficientMap v (B ζ)‖) μ := ((coefficientMap v).integrable_comp hi).norm.const_mul _
  calc
    _ ≤ ∑ v∈T, ∫ ζ, a v*‖coefficientMap v (B ζ)‖ ∂μ := by
      apply sum_le_sum; intro v _
      change a v*‖coefficientMap v (∫ ζ, B ζ ∂μ)‖≤_
      rw [← (coefficientMap v).integral_comp_comm hi,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (ha v)
    _ ≤ ∫ _, E ∂μ := by
      rw [← integral_finsetSum _ (fun v _ ↦ hI v)]
      apply integral_mono_ae (integrable_finsetSum _ (fun v _ ↦ hI v)) (integrable_const E)
      filter_upwards [hd] with ζ hζ
      calc
        _ ≤ ∑ v∈T, a v*∑ i∈S, w i ζ*‖coefficientMap v (U i ζ)‖ := by
          apply sum_le_sum; intro v _
          apply mul_le_mul_of_nonneg_left _ (ha v)
          simp only [B,slopeBlend,map_sum,map_smul]
          apply (norm_sum_le ..).trans_eq
          apply sum_congr rfl; intro i hi; rw [norm_smul,Real.norm_of_nonneg ((hs ζ hζ).1 i hi)]
        _ = ∑ i∈S, w i ζ*weightedSpectrum T t (U i ζ) := by
          simp only [weightedSpectrum,mul_sum]; rw [sum_comm]
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro v _
          change a v*(w i ζ*‖coefficientMap v (U i ζ)‖)=w i ζ*(a v*‖coefficientMap v (U i ζ)‖); ring
        _ ≤ ∑ i∈S, w i ζ*E := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hE i hi ζ hζ) ((hs ζ hζ).1 i hi)
        _ = _ := by rw [← sum_mul,(hs ζ hζ).2,one_mul]
    _ = _ := by simp only [integral_const,μ,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]

/-- For each possible reference slope the network vanishes there. Compactness
produces one continuous test with all four simultaneous estimates. -/
theorem averaged_test {h l : ℕ} (hl : h<2*l) {D : Set (Space h)} (hD : IsCompact D) :
    ∃ C : ℝ, 0<C ∧ ∀ (U : D → Space h → C(UnitAddTorus (Fin (h+1)),ℂ)) (_hU : ∀ i, Continuous (U i))
      (ν μ : C(UnitAddTorus (Fin (h+1)),ℂ) →L[ℝ] ℝ), (∀ i : D, μ (U i i.val)=0) →
      ∀ (p t L : ℕ) (K E Y A τ : ℝ), 1≤K → 0<τ →
      (∀ i ζ, ζ∈D → ∀ M T, K^h*sampledSpectrum p l K ζ M T (U i ζ)≤E) →
      (∀ i ζ, ζ∈D → ∀ T, (∀ v∈T, ¬inTestCone L v) → weightedSpectrum T t (U i ζ)≤Y) →
      (∀ i ζ, ζ∈D → A≤ν (U i ζ)) →
      ∃ X : C(UnitAddTorus (Fin (h+1)),ℂ), volume.real D*A≤ν X ∧ |μ X|≤volume.real D*τ ∧
        (∀ T, (∑ v∈T, (1+|(v (Fin.last h):ℝ)|)^(2*p+h)*‖mFourierCoeff X v‖^2)≤C*(volume.real D*E)) ∧
        ∀ T, (∀ v∈T, ¬inTestCone L v) → weightedSpectrum T t X≤volume.real D*Y := by
  obtain ⟨C,hC,HC⟩ := blend_average_energy hl hD
  refine ⟨C,hC,?_⟩
  intro U hU ν μ hz p t L K E Y A τ hK hτ he hy ha
  obtain ⟨S,w,hw,hs,_,hn⟩ := finite_slope_weights hD (fun i ζ ↦ μ (U i ζ)) (fun i ↦ μ.continuous.comp (hU i)) hz hτ
  let B := slopeBlend S w U
  have hc (i) (_ : i∈S) := And.intro (hw i).2.1 (hU i)
  have hws (ζ) (hζ : ζ∈D) : (∀ i∈S, 0≤w i ζ) ∧ ∑ i∈S, w i ζ=1 := ⟨fun i _ ↦ (hw i).2.2 ζ,hs ζ hζ⟩
  have hi : IntegrableOn B D := (slopeBlend_continuousOn S w U (fun i _ ↦ (hw i).2.1) (fun i _ ↦ hU i)).integrableOn_compact hD
  let σ := volume.restrict D
  let : IsFiniteMeasure σ := ⟨by simpa [σ] using hD.measure_lt_top⟩
  have hd : ∀ᵐ ζ ∂σ, ζ∈D := ae_restrict_mem hD.measurableSet
  refine ⟨∫ ζ in D, B ζ,?_,?_,fun T ↦ offset_mass_le_rectangle T _ (HC S w U hc hws p K E hK (fun i _ ↦ he i)),fun T hT ↦
    leakage_of_average hD S w U hc hws T t (fun i _ ζ hζ ↦ hy i ζ hζ T hT)⟩
  · rw [← ν.integral_comp_comm hi]
    have H := integral_mono_ae (μ := σ) (integrable_const A) (ν.integrable_comp hi) (hd.mono (fun ζ hζ ↦ by
      change A≤ν (B ζ)
      simp only [B,slopeBlend,map_sum,map_smul,smul_eq_mul]
      calc
        A = ∑ i∈S, w i ζ*A := by rw [← sum_mul,hs ζ hζ,one_mul]
        _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha i ζ hζ) ((hw i).2.2 ζ)))
    simpa only [integral_const,σ,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] using H
  · rw [← μ.integral_comp_comm hi]
    have H := norm_integral_le_of_norm_le_const (μ := σ) (f := fun ζ ↦ μ (B ζ)) (C := τ) (hd.mono (fun ζ hζ ↦ by
      simpa only [B,slopeBlend,map_smul,map_sum,smul_eq_mul,Real.norm_eq_abs] using hn ζ hζ))
    simpa only [σ,Real.norm_eq_abs,measureReal_def,Measure.restrict_apply_univ,mul_comm τ] using H

end ShallowSobolev
