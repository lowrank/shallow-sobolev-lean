module

public import ShallowSobolev.ConeError
public import ShallowSobolev.SlopeWeights

/-! # Passing the cone comparison to a full Fourier series

The target is continuous in the uniform norm. The network response is a
finite linear combination of evaluations, even for arbitrarily large
neuron coefficients. Thus a bound uniform in the Fourier truncation
passes to every absolutely convergent test.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus Filter
open scoped Topology InnerProductSpace Classical NNReal

namespace ShallowSobolev

private theorem critical_integrand_continuous {h k L : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (v : C(UnitAddTorus (Fin (h+1)),ℝ)) :
    Continuous (fun t : criticalParameters h ↦ (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2)*
      (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2))) := by
  let W (t : criticalParameters h) := c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2
  have hW : Continuous W := continuous_const.mul ((criticalDensity_continuous ..).comp continuous_snd)
  have hA : Continuous (fun t : criticalParameters h ↦ coneRidgeWindow k L t.1 t.2) := by
    unfold coneRidgeWindow lastAngularWindow
    have hl : Continuous (fun t : criticalParameters h ↦ (t.1.val (Fin.last h))^2) :=
      (((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).comp continuous_fst).pow 2
    exact hl.mul (continuous_const.mul ((continuous_positivePower (show 0≤(L:ℝ)+1/2 by positivity)).comp (continuous_const.sub (continuous_snd.pow 2))))
  exact hW.mul (hA.mul ((signedOrbitAverage_continuous v.continuous).comp (continuous_parameter_angles h)))

theorem target_response_sub {h k L : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (u v : C(UnitAddTorus (Fin (h+1)),ℝ)) :
    targetTorusResponse k L I q c ⇑(u-v)=targetTorusResponse k L I q c u-targetTorusResponse k L I q c v := by
  unfold targetTorusResponse
  rw [← integral_sub (parameter_integrable (critical_integrand_continuous I q c u))
    (parameter_integrable (critical_integrand_continuous I q c v))]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
  simp only [signedOrbitAverage,ContinuousMap.sub_apply,smul_sub,sum_sub_distrib,mul_sub]

theorem continuous_target_response {h k : ℕ} (hh : 1≤h) (hk : 1≤k) (I : Finset ℕ) (q : ℕ → ℕ)
    (hI : I.Nonempty) (hq : ∀ i ∈ I, 1≤q i) (hsep : ∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i≤q j) (c : ℝ) :
    Continuous (fun v : C(UnitAddTorus (Fin (h+1)),ℝ) ↦ targetTorusResponse k (criticalWindow (h+1) k) I q c v) := by
  let B : ℝ≥0 := ⟨2 * |c| * (criticalParameterMeasure h).real univ,by positivity⟩
  apply LipschitzWith.continuous (K := B)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,dist_eq_norm,← target_response_sub]
  apply (bounded_target_response hh hk I q hI hq hsep c (u-v) (fun x ↦ (u-v).norm_coe_le_norm x)).trans_eq
  change 2 * |c| * ‖u-v‖ * (criticalParameterMeasure h).real univ = (2 * |c| * (criticalParameterMeasure h).real univ)*‖u-v‖
  ring

theorem real_fourier_convergence {d : ℕ} (U : C(UnitAddTorus (Fin d),ℂ))
    (hU : Summable (mFourierCoeff U)) :
    let A := ContinuousLinearMap.compLeftContinuous ℝ (UnitAddTorus (Fin d)) Complex.reCLM
    Tendsto (fun S ↦ realPolynomial S (mFourierCoeff U)) atTop (𝓝 (A U)) := by
  let A := ContinuousLinearMap.compLeftContinuous ℝ (UnitAddTorus (Fin d)) Complex.reCLM
  have H := A.hasSum (hasSum_mFourier_series_of_summable hU)
  exact H

/-- For any test with an absolutely converging Fourier series, uniform
bounds on the conic weighted energy and the complementary weighted sum
give the spatial comparison for the full test. -/
theorem full_cone_error_split (h k : ℕ) (hh : 1≤h) (hk : 1≤k) :
    let L := criticalWindow (h+1) k
    let M := 2*(k+1)+h
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ),
      I.Nonempty → (∀ i ∈ I, 1≤q i) → (∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i≤q j) →
      ∀ (F : Target (h+1)), (∀ z, ⟪F,z⟫_ℝ=criticalResponse k I q c z) →
      ∀ {n : ℕ} (G : Network (h+1) n) (U : C(UnitAddTorus (Fin (h+1)),ℂ)), Summable (mFourierCoeff U) →
      ∀ A B : ℝ, (∀ S : Finset (Fin (h+1) → ℤ),
        let good := S.filter (inTestCone L)
        let bad := S \ good
        (∑ v ∈ good, (1+((v (Fin.last h)).natAbs:ℝ))^M*‖mFourierCoeff U v‖^2) ≤ A ∧
        (∑ v ∈ bad, (2 * |c| * (criticalParameterMeasure h).real univ+
          Real.sqrt (D*‖G.toLp k‖^2*((((2*(2^(h+2)*n)+3)*coneStride L v:ℕ):ℝ)^M)))*‖mFourierCoeff U v‖) ≤ B) →
      |targetTorusResponse k L I q c (fun x ↦ (U x).re)-networkTorusResponse k L G (fun x ↦ (U x).re)| ≤
        ‖F-G.toLp k‖*Real.sqrt (C*A)+B := by
  let L := criticalWindow (h+1) k
  let N := 2*(k+1)+h+1
  have hL : (h:ℝ)/2+(k+1:ℕ)<(L:ℝ)+1/2 := by dsimp [L,criticalWindow]; push_cast; nlinarith
  have hnL : N≤L := by dsimp [N,L,criticalWindow]; nlinarith
  obtain ⟨C,D,hC,hD,H⟩ := finite_cone_error_split h k N hh hk hL (by dsimp [L,criticalWindow]; nlinarith) hnL (by dsimp [N]; omega)
  refine ⟨C,D,hC,hD,?_⟩
  intro I q c hI hq hsep F hF n G U hU A B hbound
  let ν (v : C(UnitAddTorus (Fin (h+1)),ℝ)) := targetTorusResponse k L I q c v
  let μ (v : C(UnitAddTorus (Fin (h+1)),ℝ)) := networkTorusResponse k L G v
  have hν : Continuous ν := continuous_target_response hh hk I q hI hq hsep c
  have hμ : Continuous μ := network_response_continuous_parameter G _ (fun x ↦ continuous_eval_const x)
  have hc := (hν.sub hμ).abs.continuousAt.tendsto.comp (real_fourier_convergence U hU)
  apply le_of_tendsto hc
  apply Filter.Eventually.of_forall; intro S
  exact (H I q c hI hq hsep F hF G S (mFourierCoeff U)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hbound S).1 hC.le)) (norm_nonneg _)) (hbound S).2)

end ShallowSobolev
