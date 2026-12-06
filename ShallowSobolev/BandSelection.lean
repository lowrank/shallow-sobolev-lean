module

public import ShallowSobolev.BandCoordinates
public import ShallowSobolev.ShiftSelection

/-! # Orthogonal means of shifted spline errors

All levels with the same longitudinal coordinate are compared on the same
probability torus. Their conditional means are finite sums of characters in
that coordinate even though each individual spline can have infinitely many modes.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

def HasLongitudinalModes {h : ℕ} (M : Finset ℤ) (f : C(ProfileDomain h, ℂ)) : Prop :=
  ∀ x : TransverseBox h, ∃ a : ℤ → ℂ, ∀ t : UnitAddCircle, f (x, t) = ∑ m ∈ M, a m * fourier m t

private theorem circle_pairing_zero (M N : Finset ℤ) (hd : Disjoint M N) (a b : ℤ → ℂ) :
    ∫ t : UnitAddCircle, conj (∑ m ∈ M, a m * fourier m t) *
      (∑ m ∈ N, b m * fourier m t) ∂AddCircle.haarAddCircle = 0 := by
  let A : C(UnitAddCircle, ℂ) := ∑ m ∈ M, a m • fourier m
  let B : C(UnitAddCircle, ℂ) := ∑ m ∈ N, b m • fourier m
  have he : ⟪ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ A,
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ B⟫_ℂ = 0 := by
    simp only [A, B, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    apply sum_eq_zero
    intro j hj
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i hi
    have hne : i ≠ j := by rintro rfl; exact disjoint_left.mp hd hi hj
    apply mul_eq_zero_of_right
    change ⟪fourierLp (T := (1 : ℝ)) 2 i, fourierLp 2 j⟫_ℂ = 0
    rw [orthonormal_iff_ite.mp orthonormal_fourier, ite_eq_right hne]
  rw [ContinuousMap.inner_toLp] at he
  simpa only [A, B, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    mul_comm _ (conj _)] using he

theorem profileLp_orthogonal {h : ℕ} (i : Fin (h + 1)) {M N : Finset ℤ} (hMN : Disjoint M N)
    {f g : C(ProfileDomain h, ℂ)} (hf : HasLongitudinalModes M f) (hg : HasLongitudinalModes N g) :
    ⟪profileLp i f, profileLp i g⟫_ℝ = 0 := by
  let B (z : UnitAddTorus (Fin h) × UnitAddCircle) :=
    conj (f (boundedPosition z.1, z.2)) * g (boundedPosition z.1, z.2)
  have hm : Measurable (fun z : UnitAddTorus (Fin h) × UnitAddCircle ↦
      (boundedPosition z.1, z.2)) :=
    ((measurable_boundedPosition h).comp measurable_fst).prodMk measurable_snd
  have hB : Integrable B (volume.prod volume) := by
    apply (integrable_const (‖f‖ * ‖g‖)).mono'
    · exact (((Complex.continuous_conj.comp f.continuous).measurable.comp hm).mul
        (g.continuous.measurable.comp hm)).aestronglyMeasurable
    · refine .of_forall fun z ↦ ?_
      dsimp only [B]
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  suffices hc : ⟪profileLp i f, profileLp i g⟫_ℂ = 0 by
    let u := profileLp i f
    let v := profileLp i g
    calc
      _ = ∫ z, (⟪u z, v z⟫_ℂ).re := by
        rw [MeasureTheory.L2.inner_def]
        rfl
      _ = (⟪u, v⟫_ℂ).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u v)
      _ = 0 := congrArg Complex.re hc
  calc
    _ = ∫ z, B (splitTorus i z) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [profileLp_ae i f, profileLp_ae i g] with z ha hb
      rw [ha, hb, RCLike.inner_apply']
      rfl
    _ = ∫ z, B z := (splitTorus_preserves i).integral_comp' B
    _ = ∫ _ : UnitAddTorus (Fin h), (0 : ℂ) := by
      rw [show (volume : Measure (UnitAddTorus (Fin h) × UnitAddCircle)) = volume.prod volume from rfl,
        integral_prod _ hB]
      apply integral_congr_ae
      refine .of_forall fun y ↦ ?_
      obtain ⟨a, ha⟩ := hf (boundedPosition y)
      obtain ⟨b, hb⟩ := hg (boundedPosition y)
      simp only [B, ha, hb]
      exact circle_pairing_zero M N hMN a b
    _ = 0 := by simp

def polynomialOnBox {h : ℕ} (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) : C(ProfileDomain h, ℂ) :=
  ⟨fun y ↦ bandPolynomial M N c y.1.1 y.2, by
    unfold bandPolynomial
    apply continuous_finsetSum _ (fun m _ ↦ continuous_finsetSum _ (fun ν _ ↦ ?_))
    apply Continuous.mul _ ((mFourier ν).continuous.comp _)
    · exact continuous_const.mul ((fourier m).continuous.comp continuous_snd)
    · apply continuous_pi
      intro a
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst))⟩

theorem retained_joint {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ) (M : Finset ℤ)
    (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ) (l : Fin h → ℤ) :
    Continuous (fun z : UnitAddCircle × UnitAddCircle ↦ retainedProfile hk R v M N c z.1 l z.2) := by
  unfold retainedProfile
  split
  · split
    · have hc := periodizedBernoulli.continuous (show k + 1 ≠ 1 by omega)
      simp only [splineProfile, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, splineMode, gridKnot]
      fun_prop
    · exact continuous_const
  · exact continuous_const

private theorem grid_chart_continuous {h : ℕ} (R : ℝ) (l : Fin h → ℤ) :
    Continuous (fun z : UnitAddCircle × ProfileDomain h ↦
      (z.1, z.2.2 + gridOffset R l z.2.1.1)) := by
  let X := UnitAddCircle × ProfileDomain h
  have coord (a : Fin h) : Continuous (fun z : X ↦ z.2.1.1 a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hr : Continuous (fun z : X ↦ ∑ a : Fin h, (l a : ℝ) * z.2.1.1 a) :=
    continuous_finsetSum _ fun a _ ↦ (continuous_const (y := (l a : ℝ))).mul (coord a)
  have ho : Continuous (fun z : X ↦ gridOffset R l z.2.1.1) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (hr.div_const (4 * R))
  exact continuous_fst.prodMk ((continuous_snd.comp continuous_snd).add ho)

theorem bandSpline_joint {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ) (M : Finset ℤ)
    (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ) :
    Continuous (fun z : UnitAddCircle × ProfileDomain h ↦ bandSpline hk R v M N c z.1 z.2.1.1 z.2.2) := by
  let f (l : Fin h → ℤ) (z : UnitAddCircle × ProfileDomain h) :=
    retainedProfile hk R v M N c z.1 l (z.2.2 + gridOffset R l z.2.1.1)
  have hc (l : Fin h → ℤ) : Continuous (f l) := by
    have H := (retained_joint hk R v M N c l).comp (grid_chart_continuous R l)
    simpa only [Function.comp_def, f] using H
  exact continuous_finsetSum (activeSlopes h R v) (fun l _ ↦ hc l)

def splinesOnBox {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ) (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) : C(UnitAddCircle, C(ProfileDomain h, ℂ)) :=
  (⟨_, bandSpline_joint hk R v M N c⟩ : C(UnitAddCircle × ProfileDomain h, ℂ)).curry

def residualOnBox {h k : ℕ} (hk : 1 ≤ k) (R v : ℝ) (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) : C(UnitAddCircle, C(ProfileDomain h, ℂ)) :=
  ContinuousMap.const _ (polynomialOnBox M N c) - splinesOnBox hk R v M N c

theorem residual_mean_modes {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ) (hm : ∀ m ∈ M, m ≠ 0) :
    HasLongitudinalModes M (∫ θ, residualOnBox hk R v M N c θ ∂AddCircle.haarAddCircle) := by
  let r := residualOnBox hk R v M N c
  have hr : Integrable r AddCircle.haarAddCircle :=
    r.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  intro x
  obtain ⟨a, ha⟩ := bandSpline_mean_support hk hR hv M N c hm x.1
  exact ⟨a, fun t ↦ (ContinuousMap.integral_apply hr (x,t)).trans (ha t)⟩

/-- One component of a dyadic shell, for an arbitrary choice of its distinguished
coordinate. The same residual gives both the squared error and the physical network. -/
theorem coordinate_approximation (h k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin (h + 1)) (R v T : ℝ)
      (_hR : 1 ≤ R) (_hv : 1 ≤ v) (hT : 4 ≤ T) (S : Finset (Fin (h + 1) → ℤ))
      (U : PeriodicL2 (h + 1)),
      (∀ l ∈ S, R ≤ |(l i : ℝ)| ∧ |(l i : ℝ)| < 2 * R) →
      (∀ l ∈ S, ∀ a, |(l a : ℝ)| ≤ 2 * R) →
      ∃ (n : ℕ) (G : UnitAddCircle → Network (h + 1) n)
        (r : C(UnitAddCircle, C(ProfileDomain h, ℂ))),
        (n : ℝ) ≤ (2 * ((h : ℝ) + 2) + (k + 1 : ℕ)) * 4 ^ h * R ^ (h + 1) * v ∧
        (∀ θ, (G θ).toLp k = torusToBall (h + 1) hT (fourierProjection S U - profileLp i (r θ))) ∧
        (∀ θ, ‖profileLp i (r θ)‖ ^ 2 ≤ C * (1 / v) ^ (2 * (k + 1)) *
          ∑ l ∈ S, ‖mFourierCoeff U l‖ ^ 2) ∧
        HasLongitudinalModes (S.image (fun l ↦ l i)) (∫ θ, r θ ∂AddCircle.haarAddCircle) := by
  classical
  obtain ⟨C, hC, H⟩ := one_band_spline_error h k hk
  refine ⟨C, hC, fun i R v T hR hv hT S U hm hν ↦ ?_⟩
  let M := S.image (fun l ↦ l i)
  let N := S.image i.removeNth
  let c := sliceCoefficient i S (mFourierCoeff U)
  let P := polynomialOnBox M N c
  let V := splinesOnBox hk R v M N c
  let r := residualOnBox hk R v M N c
  have hM : ∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * R := by
    intro m h
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h
    exact hm l hl
  have hN : ∀ ν ∈ N, ∀ a, |(ν a : ℝ)| ≤ 2 * R := by
    intro ν Hν
    obtain ⟨l, hl, rfl⟩ := mem_image.mp Hν
    exact fun a ↦ hν l hl (i.succAbove a)
  obtain ⟨n, hn, HG⟩ := bandSpline_network hk hR hv M N c hM
  choose G hG using HG
  have hP : profileLp i P = fourierProjection S U := by
    apply Lp.ext
    filter_upwards [profileLp_ae i P, projection_ae S U] with z h₁ h₂
    rw [h₁, h₂]
    exact split_polynomial i S _ z
  refine ⟨n, fun θ ↦ (G θ).fromSplit i T, r, hn, fun θ ↦ ?_, fun θ ↦ ?_, ?_⟩
  · have hs := split_network_toBall i hT (V θ) (G θ)
      (fun t ht x hx ↦ hG θ t ht x.1 hx)
    rw [← hs, ← hP, ← map_sub]
    congr 2
    change V θ = P - (P - V θ)
    abel
  · let e (x : Fin h → ℝ) (t : UnitAddCircle) := bandPolynomial M N c x t - bandSpline hk R v M N c θ x t
    have hc : Continuous (Function.uncurry e) := by
      dsimp [e, Function.uncurry, bandPolynomial, bandSpline, gridOffset]
      fun_prop
    rw [profileLp_norm_sq i (r θ) e hc (fun _ _ ↦ rfl)]
    exact (H R v hR hv M N c hM hN θ).trans_eq (by rw [split_coefficient_energy])
  · apply residual_mean_modes hk hR hv M N c
    intro m hm'
    rintro rfl
    have ht := (hM 0 hm').1
    simp at ht
    linarith

end ShallowSobolev
