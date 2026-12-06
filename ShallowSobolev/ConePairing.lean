module

public import ShallowSobolev.WeightedCarrier
public import ShallowSobolev.RadonPairing

/-! # Testing a neuron by one angular Fourier-cone mode

Integration by parts recovers the undifferentiated window at each offset.
Taking the real part and restricting to the ball gives a test in the actual
Hilbert space in which network approximation is measured.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace ShallowSobolev

private theorem compact_iteratedDeriv {g : ℝ → ℝ} (hc : HasCompactSupport g) (N : ℕ) :
    HasCompactSupport (iteratedDeriv N g) :=
  (hc.iteratedFDeriv (𝕜 := ℝ) N).comp_left
    (g := ContinuousMultilinearMap.apply ℝ (fun _ : Fin N ↦ ℝ) ℝ (fun _ ↦ 1)) rfl

/-- The k-th truncated power integrates a compact (k+1)-st derivative exactly. -/
theorem truncatedPower_recovery (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (k+1 : ℕ) g)
    (hc : HasCompactSupport g) (b : ℝ) :
    ∫ t in Ioi b, (t-b)^k * iteratedDeriv (k+1) g t =
      (-1 : ℝ) ^ (k+1) * (k.factorial : ℝ) * g b := by
  induction k with
  | zero =>
    simpa only [Nat.zero_add, pow_zero, one_mul, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, neg_one_mul,
      iteratedDeriv_one] using! hc.integral_Ioi_deriv_eq (by simpa using hg) b
  | succ k ih =>
    obtain ⟨hg₁, hD⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg
    let D := iteratedDeriv (k+1) g
    let P (x : ℝ) := (x-b)^(k+1)
    have hP : ContDiff ℝ 1 P := (contDiff_id.sub contDiff_const).pow _
    have hd : ContDiff ℝ 1 D := hD
    have hk := compact_iteratedDeriv hc (k+1)
    have hW : HasCompactSupport (P * D) := hk.mul_left
    have h := hW.integral_Ioi_deriv_eq (hP.mul hd) b
    have h₁ (x : ℝ) : HasDerivAt P (((k+1 : ℕ) : ℝ) * (x-b)^k) x := by
      simpa [P] using! ((hasDerivAt_id x).sub_const b).pow (k+1)
    have h₂ (x : ℝ) : HasDerivAt D (iteratedDeriv ((k+1)+1) g x) x := by
      rw [iteratedDeriv_succ]
      exact (hd.differentiable one_ne_zero x).hasDerivAt
    have he (x : ℝ) : deriv (P * D) x =
        ((k+1 : ℕ) : ℝ) * ((x-b)^k * D x) + P x * iteratedDeriv ((k+1)+1) g x := by
      simpa only [mul_assoc] using! ((h₁ x).mul (h₂ x)).deriv
    have hc₁ : Continuous (fun x : ℝ ↦ (x-b)^k) := (continuous_id.sub continuous_const).pow _
    have hi₁ : Integrable (fun x : ℝ ↦ (x-b)^k * D x) :=
      (hc₁.mul hd.continuous).integrable_of_hasCompactSupport hk.mul_left
    have hi₂ : Integrable (fun x : ℝ ↦ P x * iteratedDeriv ((k+1)+1) g x) :=
      (hP.continuous.mul (hg.continuous_iteratedDeriv _ le_rfl)).integrable_of_hasCompactSupport
        (compact_iteratedDeriv hc _).mul_left
    change (∫ x in Ioi b, deriv (P * D) x) = -((P * D) b) at h
    simp_rw [he] at h
    rw [integral_add (hi₁.const_mul _).integrableOn hi₂.integrableOn, integral_const_mul] at h
    have hprev := ih hg₁
    change (∫ t in Ioi b, (t-b)^k * D t) = _ at hprev
    rw [hprev] at h
    have hb : (P * D) b = 0 := by simp [P]
    rw [hb, neg_zero] at h
    change (∫ t in Ioi b, P t * iteratedDeriv ((k+1)+1) g t) = _
    rw [pow_succ (-1 : ℝ) (k+1), Nat.factorial_succ, Nat.cast_mul]
    linarith

/-- For positive activation powers the pointwise maximum gives the same
integral on the line as restricting the power to the positive half-line. -/
theorem relu_integral_recovery (k : ℕ) (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (k+1 : ℕ) g) (hc : HasCompactSupport g) (b : ℝ) :
    (∫ t : ℝ, max (t-b) 0 ^ k * iteratedDeriv (k+1) g t) =
      (-1 : ℝ) ^ (k+1) * (k.factorial : ℝ) * g b := by
  rw [← truncatedPower_recovery k hg hc b, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  by_cases ht : b < t
  · simp only [indicator_of_mem (a := t) (show t ∈ Ioi b from ht), max_eq_left (sub_nonneg.mpr ht.le)]
  · simp only [indicator_of_notMem (show t ∉ Ioi b from ht), max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)),
      zero_pow (by omega : k ≠ 0), zero_mul]

def realBallTest {d : ℕ} {z : Space d → ℂ} (hz : Continuous z) : Target d :=
  (memLp_ball (Complex.continuous_re.comp hz) 1).toLp _

/-- Pairing a continuous profile on the ball with the real part of a supported
complex density agrees with the real part of the line integral of its Radon data. -/
theorem realBallTest_pairing {h : ℕ} {z : Space (h+1) → ℂ} (hz : Continuous z)
    (hc : HasCompactSupport z) (hzero : ∀ x, 1 < ‖x‖ → z x = 0)
    (u : UnitNormal h) {K : ℝ → ℝ} (hK : Continuous K) {f : Target (h+1)}
    (hf : f =ᵐ[ballVolume (h+1)] fun x ↦ K ⟪x, (u : Space (h+1))⟫_ℝ) :
    ⟪f, realBallTest hz⟫_ℝ = (∫ b : ℝ, (K b : ℂ) * radonProfile u z b).re := by
  let F (x : Space (h+1)) := (K ⟪x, (u : Space (h+1))⟫_ℝ : ℂ) * z x
  have hfz : Integrable F :=
    ((Complex.continuous_ofReal.comp (hK.comp (continuous_id.inner continuous_const))).mul hz
      ).integrable_of_hasCompactSupport hc.mul_left
  rw [radonProfile_pairing u _ _ hfz, MeasureTheory.L2.inner_def]
  change _ = (∫ x, F x).re
  rw [← RCLike.re_eq_complex_re, ← integral_re hfz]
  have hset : (∫ x in ball (0 : Space (h+1)) 1, (F x).re) = ∫ x, (F x).re := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    have hnull := Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space (h+1))) 0 one_ne_zero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    intro hb
    have hge : 1 ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hb)
    have hne : ‖x‖ ≠ 1 := by simpa only [mem_compl_iff, mem_sphere, dist_zero_right] using hx
    simp [F, hzero x (lt_of_le_of_ne hge hne.symm)]
  change _ = ∫ x, (F x).re
  rw [← hset]
  apply integral_congr_ae
  have ha := (memLp_ball (Complex.continuous_re.comp hz) 1).coeFn_toLp
  filter_upwards [hf, ha] with x hfx hx
  change (realBallTest hz) x = (z x).re at hx
  rw [Real.inner_apply, hfx, hx]
  simp [F, Complex.mul_re, mul_comm]

private theorem weightedOffset_affine_moment {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) (k : ℕ)
    (hm : ∀ j ≤ k, ∫ b : ℝ, b ^ j * weightedOffset s P b = 0) (a b : ℝ) :
    ∫ t : ℝ, (a*t+b)^k * weightedOffset s P t = 0 := by
  let c (j : ℕ) := a ^ j * b ^ (k-j) * k.choose j
  have he (t : ℝ) : (a*t+b)^k * weightedOffset s P t =
      ∑ j ∈ Finset.range (k+1), c j * (t ^ j * weightedOffset s P t) := by
    rw [add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c, mul_pow]
    ring
  simp only [he]
  rw [integral_finsetSum _ (fun j _ ↦ (weightedOffset_moment_integrable hs P j).const_mul (c j))]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul, hm j (Finset.mem_range_succ_iff.mp hj), mul_zero]

private theorem exists_normal_decomposition {h : ℕ} (w : Space (h+1)) :
    ∃ u : UnitNormal h, w = ‖w‖ • (u : Space (h+1)) := by
  by_cases hw : w = 0
  · exact ⟨⟨referenceNormal h, mem_sphere_zero_iff_norm.mpr (referenceNormal_norm h)⟩, by simp [hw]⟩
  · have hpos := norm_pos_iff.mpr hw
    refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · simp [norm_smul, hpos.ne']
    · simp [smul_smul, hpos.ne']

/-- A compact offset profile and the first p vanishing moments determine all
polynomial and ridge evaluations of a supported inverse. -/
theorem realBallTest_of_offset_data {h k : ℕ} (hk : 1 ≤ k) {A : UnitNormal h → ℝ}
    {V : UnitNormal h → ℝ → ℝ} {z : Space (h+1) → ℂ} (hz : Continuous z)
    (hc : HasCompactSupport z) (hzero : ∀ x, 1 < ‖x‖ → z x = 0)
    (hreg : ∀ u, ContDiff ℝ (k+1 : ℕ) (V u)) (hck : ∀ u, HasCompactSupport (V u))
    (hmom : ∀ u a b, ∫ t : ℝ, (a*t+b)^k * (deriv^[k+1]) (V u) t = 0)
    (hdata : ∀ u b, radonProfile u z b = (A u : ℂ) * (((deriv^[k+1]) (V u) b : ℝ) : ℂ)) :
    (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, realBallTest hz⟫_ℝ = 0) ∧
    ∀ (u : UnitNormal h) (b : ℝ), ⟪ridgeProfile k u b, realBallTest hz⟫_ℝ =
      A u * ((-1:ℝ)^(k+1) * k.factorial * V u b) := by
  refine ⟨?_, fun u b ↦ ?_⟩
  · intro w b
    obtain ⟨u, hu⟩ := exists_normal_decomposition w
    rw [realBallTest_pairing hz hc hzero u (K := fun t ↦ (‖w‖ * t + b)^k) (by fun_prop) (by
      filter_upwards [powerProfile_ae k w b] with x hx
      rw [hx]
      congr 2
      calc
        ⟪w, x⟫_ℝ = ⟪‖w‖ • (u : Space (h+1)), x⟫_ℝ := congrArg (fun v ↦ ⟪v,x⟫_ℝ) hu
        _ = _ := by rw [real_inner_smul_left, real_inner_comm])]
    let a := A u
    have he (t : ℝ) : (((‖w‖ * t + b)^k : ℝ) : ℂ) * radonProfile u z t =
        ((a * ((‖w‖ * t + b)^k * (deriv^[k+1]) (V u) t) : ℝ) : ℂ) := by
      rw [hdata]
      dsimp only [a]
      push_cast
      ring
    simp_rw [he]
    rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul,
      hmom u, mul_zero]

  rw [realBallTest_pairing hz hc hzero u (K := fun t ↦ max (t-b) 0 ^ k) (by fun_prop) (by
    filter_upwards [ridgeProfile_ae k (u : Space (h+1)) b] with x hx
    simpa only [real_inner_comm x (u : Space (h+1))] using hx)]
  let a := A u
  have he (t : ℝ) : ((max (t-b) 0 ^ k : ℝ) : ℂ) * radonProfile u z t =
      (((a * (max (t-b) 0 ^ k * iteratedDeriv (k+1) (V u) t)) : ℝ) : ℂ) := by
    rw [hdata, iteratedDeriv_eq_iterate]
    dsimp only [a]
    push_cast
    ring
  simp_rw [he]
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul, relu_integral_recovery k hk (hreg u) (hck u)]

/-- The same exact evaluations hold for every weighted offset polynomial
depending on the normal, under the single window regularity bound. -/
theorem realBallTest_of_polynomial_data {h k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : ((k+1:ℕ):ℝ) < σ)
    {A : UnitNormal h → ℝ} {P : UnitNormal h → Polynomial ℝ} {z : Space (h+1) → ℂ} (hz : Continuous z)
    (hc : HasCompactSupport z) (hzero : ∀ x, 1 < ‖x‖ → z x = 0)
    (hdata : ∀ u b, radonProfile u z b =
      (A u:ℂ) * (((deriv^[k+1]) (weightedOffset σ (P u)) b : ℝ):ℂ)) :
    (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, realBallTest hz⟫_ℝ = 0) ∧
    ∀ (u : UnitNormal h) (b : ℝ), ⟪ridgeProfile k u b, realBallTest hz⟫_ℝ =
      A u * ((-1:ℝ)^(k+1) * k.factorial * weightedOffset σ (P u) b) := by
  have hs := sub_pos.mpr hσ
  apply realBallTest_of_offset_data hk hz hc hzero (fun u ↦
    ((contDiff_positivePower _ hσ).comp (contDiff_const.sub (contDiff_id.pow 2))).mul
      (by exact_mod_cast (P u).contDiff_aeval (k+1:ℕ))) (fun u ↦
    compact_weightedOffset (lt_of_le_of_lt (Nat.cast_nonneg _) hσ) _) _ hdata
  intro u a b
  obtain ⟨Q, hd, hm⟩ := weightedOffset_derivative_moments hs (P u) (k+1)
  rw [sub_add_cancel] at hd
  change ∫ t : ℝ, (a*t+b)^k * (deriv^[k+1]) (weightedOffset σ (P u)) t = 0
  rw [hd]
  exact weightedOffset_affine_moment hs Q k (fun j hj ↦ hm j (by omega)) a b

/-- The real restriction of any supported inverse of differentiated carrier data
has the polynomial cancellation and exact neuron pairings at every offset. -/
theorem realBallTest_of_chebyshev_data {h L k m : ℕ} (hk : 1 ≤ k)
    (hw : (h : ℝ) / 2 + (k+1 : ℕ) < L + 1 / 2)
    {A : UnitNormal h → ℝ} {z : Space (h+1) → ℂ} (hz : Continuous z)
    (hc : HasCompactSupport z) (hzero : ∀ x, 1 < ‖x‖ → z x = 0)
    (hdata : ∀ (u : UnitNormal h) (b : ℝ), radonProfile u z b =
      (A u : ℂ) * (((deriv^[k+1]) (offsetCarrier L m) b : ℝ) : ℂ)) :
    (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, realBallTest hz⟫_ℝ = 0) ∧
    ∀ (u : UnitNormal h) (b : ℝ), ⟪ridgeProfile k u b, realBallTest hz⟫_ℝ =
      A u * ((-1 : ℝ) ^ (k+1) * k.factorial * offsetCarrier L m b) := by
  have hwin : ((k+1:ℕ):ℝ) < (L:ℝ)+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  simp only [offsetCarrier_eq_weightedOffset] at hdata ⊢
  exact realBallTest_of_polynomial_data hk hwin hz hc hzero hdata

/-- Each cone mode is realized by a real test in the network's L² space.
It annihilates all polynomial units and evaluates every normalized neuron at its offset. -/
theorem supported_chebyshev_neuron_test (h L k m N : ℕ) (hk : 1 ≤ k)
    (hw : (h : ℝ) / 2 + (k+1 : ℕ) < L + 1 / 2)
    (hcone : N + 2 * L + 2 ≤ m) (hpar : N % 2 = (m+(k+1)) % 2)
    (v : Fin N → Space (h+1)) :
    ∃ Z : Target (h+1), (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, Z⟫_ℝ = 0) ∧
      ∀ (u : UnitNormal h) (b : ℝ),
      ⟪ridgeProfile k u b, Z⟫_ℝ = (∏ i, ⟪(u : Space (h+1)), v i⟫_ℝ) *
        ((-1 : ℝ) ^ (k+1) * k.factorial * offsetCarrier L m b) := by
  obtain ⟨z, hz, hc, _, hzero, hdata⟩ := supported_chebyshev_cone_mode h L (k+1) m N hw hcone hpar v
  exact ⟨realBallTest hz, realBallTest_of_chebyshev_data hk hw hz hc hzero hdata⟩

end ShallowSobolev
