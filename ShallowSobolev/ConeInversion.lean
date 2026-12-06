module

public import ShallowSobolev.RadialPower
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! # Supported inversion for polynomial angular data

A monomial of degree N in the normal is obtained by taking N spatial directional
derivatives. The offset moments provide a compact even primitive before applying
the radial inverse. The Fourier slice formula identifies its derivatives in
every direction, including at individual hyperplane offsets.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set FourierTransform
open scoped InnerProductSpace Real

namespace ShallowSobolev

theorem continuous_sliceChart {h : ℕ} (u : UnitNormal h) : Continuous (sliceChart u) := by
  change Continuous (fun z : ℝ × (Fin h → ℝ) ↦
    normalFrame u (WithLp.toLp 2 ((0 : Fin (h+1)).insertNth z.1 z.2)))
  apply (normalFrame u).continuous.comp
  apply (PiLp.continuous_toLp ..).comp
  apply continuous_pi
  intro j
  refine (0 : Fin (h+1)).succAboveCases ?_ (fun i ↦ ?_) j
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_fst : Continuous (Prod.fst : ℝ × (Fin h → ℝ) → ℝ))
  · simpa only [Fin.insertNth_apply_succAbove, Function.comp_def] using!
      ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : ℝ × (Fin h → ℝ) → _)))

theorem continuous_radonProfile_of_ball_support {h : ℕ} (u : UnitNormal h)
    {f : Space (h+1) → ℂ} (hf : Continuous f) (hz : ∀ x, 1 < ‖x‖ → f x = 0) :
    Continuous (radonProfile u f) := by
  let K := WithLp.ofLp '' closedBall (0 : Space h) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).image (PiLp.continuous_ofLp ..)
  have he (b : ℝ) : radonProfile u f b = ∫ y in K, f (sliceChart u (b,y)) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 1 < ‖WithLp.toLp 2 y‖ :=
      lt_of_not_ge fun h ↦ hy ⟨WithLp.toLp 2 y, mem_closedBall_zero_iff.mpr h, rfl⟩
    apply hz
    nlinarith [sq_nonneg b, sliceChart_norm_sq u b y, norm_nonneg (sliceChart u (b,y))]
  simp_rw [funext he]
  exact continuous_parametric_integral_of_continuous
    (f := fun b y ↦ f (sliceChart u (b,y))) (μ := volume) (hf.comp (continuous_sliceChart u)) hc

private theorem continuous_eq_of_fourier_eq {f g : ℝ → ℂ}
    (hc : Continuous f) (hd : Continuous g) (hf : Integrable f) (hg : Integrable g)
    (he : ∀ t : ℝ, 𝓕 f t = 𝓕 g t) : f = g := by
  have hz : 𝓕 (f - g) = (0 : ℝ → ℂ) := by
    funext t
    have h := he t
    simp only [Real.fourier_eq] at h ⊢
    simp only [Pi.sub_apply, smul_sub, Pi.zero_apply]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff t).mpr hf)
      ((Real.fourierIntegral_convergent_iff t).mpr hg), h, sub_self]
  have hi := (hc.sub hd).fourierInv_fourier_eq (hf.sub hg) (hz ▸ integrable_zero _ _ _)
  rw [hz] at hi
  have h0 : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by funext x; simp [Real.fourierInv_eq]
  exact sub_eq_zero.mp (h0 ▸ hi.symm)

private theorem integrable_spatial_deriv {h N : ℕ} {f : Space (h+1) → ℂ}
    (hf : ContDiff ℝ N f) (hc : HasCompactSupport f) (j : ℕ) (hj : j ≤ N) :
    Integrable (iteratedFDeriv ℝ j f) :=
  (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).integrable_of_hasCompactSupport
    (hc.iteratedFDeriv j)

private theorem offset_deriv_integrable {N : ℕ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ N g) (hc : HasCompactSupport g) (j : ℕ) (hj : j ≤ N) :
    Integrable (iteratedDeriv j g) :=
  (hg.continuous_iteratedDeriv j (by exact_mod_cast hj)).integrable_of_hasCompactSupport
    (by
      rw [show iteratedDeriv j g = (fun x ↦ iteratedFDeriv ℝ j g x (fun _ ↦ 1)) from
        funext fun x ↦ iteratedDeriv_eq_iteratedFDeriv ..]
      exact (hc.iteratedFDeriv (𝕜 := ℝ) j).comp_left
        (g := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ) ℂ (fun _ ↦ 1)) rfl)

/-- Spatial differentiation introduces the corresponding homogeneous polynomial
in the normal into the Fourier transform of the hyperplane profiles. -/
theorem directional_radon_fourier {h N : ℕ} {f : Space (h+1) → ℂ} {g : ℝ → ℂ}
    (hf : ContDiff ℝ N f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ N g) (hk : HasCompactSupport g)
    (v : Fin N → Space (h+1)) (u : UnitNormal h)
    (hu : radonProfile u f = g) (t : ℝ) :
    𝓕 (fun x ↦ iteratedFDeriv ℝ N f x v) (t • (u : Space (h+1))) =
      ((∏ i, ⟪(u : Space (h+1)), v i⟫_ℝ : ℝ) : ℂ) * 𝓕 (iteratedDeriv N g) t := by
  have hf' : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hs := radon_fourier_slice u hf' t
  rw [hu] at hs
  rw [← Real.fourier_continuousMultilinearMap_apply (integrable_spatial_deriv hf hc N le_rfl),
    Real.fourier_iteratedFDeriv (N := (N : ℕ∞)) hf (fun j hj ↦
      integrable_spatial_deriv hf hc j (by exact_mod_cast hj)) (by rfl),
    Real.fourier_iteratedDeriv (N := (N : ℕ∞)) hg (fun j hj ↦
      offset_deriv_integrable hg hk j (by exact_mod_cast hj)) (by rfl)]
  simp only [VectorFourier.fourierPowSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
    real_inner_smul_left, ← hs, Complex.real_smul, smul_eq_mul]
  simp only [← neg_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]
  ring_nf
  rw [mul_assoc _ ((-2 : ℂ) ^ N), ← mul_pow (-2 : ℂ) (-1) N, show (-2 : ℂ) * (-1) = 2 by norm_num]

private theorem spatial_deriv_zero_outside {h N : ℕ} {f : Space (h+1) → ℂ}
    (hz : ∀ x, 1 ≤ ‖x‖ → f x = 0) {x : Space (h+1)} (hx : 1 < ‖x‖) :
    iteratedFDeriv ℝ N f x = 0 := by
  have ht : tsupport f ⊆ closedBall 0 1 := closure_minimal (fun y hy ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hy' ↦ hy (hz y hy'.le)) isClosed_closedBall
  contrapose! hx
  simpa only [mem_closedBall, dist_zero_right] using
    ht (support_iteratedFDeriv_subset (𝕜 := ℝ) N hx)

/-- Every homogeneous angular monomial times a weighted offset polynomial of the
same parity and with its first N moments zero admits a ball-supported L² inverse. -/
theorem supported_angular_monomial_inverse (h N : ℕ) {s : ℝ} (hs : (h : ℝ) / 2 < s)
    (P : Polynomial ℝ) (v : Fin N → Space (h+1))
    (hm : ∀ j < N, ∫ b : ℝ, b ^ j * weightedOffset s P b = 0)
    (hp : ∀ b, weightedOffset s P (-b) = (-1 : ℝ) ^ N * weightedOffset s P b) :
    ∃ z : Space (h+1) → ℂ, Continuous z ∧ HasCompactSupport z ∧ MemLp z 2 volume ∧
      (∀ x, 1 < ‖x‖ → z x = 0) ∧ ∀ (u : UnitNormal h) (b : ℝ), radonProfile u z b =
        ((∏ i, ⟪(u : Space (h+1)), v i⟫_ℝ : ℝ) : ℂ) * (weightedOffset s P b : ℂ) := by
  have hs₀ := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ h / 2) hs
  obtain ⟨Q, hQ, hder⟩ := weightedOffset_even_primitive hs₀ P N hm hp
  obtain ⟨f, hf, hfc, _, hfz, hfu⟩ := supported_even_weightedOffset_inverse h N
    (show (h : ℝ) / 2 + N < s + N by linarith) Q hQ
  let z (x : Space (h+1)) := iteratedFDeriv ℝ N f x v
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin N ↦ Space (h+1)) ℂ v
  have hzc : Continuous z := ev.continuous.comp hf.continuous_iteratedFDeriv'
  have hzk : HasCompactSupport z :=
    (hfc.iteratedFDeriv (𝕜 := ℝ) N).comp_left (g := ev) (map_zero ev)
  have hzz (x : Space (h+1)) (hx : 1 < ‖x‖) : z x = 0 := by
    simp [z, spatial_deriv_zero_outside hfz hx]
  let H := weightedOffset (s + N) Q
  have hH : ContDiff ℝ N H :=
    ((contDiff_positivePower N (by linarith : (N : ℝ) < s + N)).comp
      (contDiff_const.sub (contDiff_id.pow 2))).mul (by
        exact_mod_cast Q.contDiff_aeval N)
  let g := Complex.ofRealCLM ∘ H
  have hg : ContDiff ℝ N g := Complex.ofRealCLM.contDiff.comp hH
  have hgk : HasCompactSupport g := (compact_weightedOffset (by positivity : 0 < s + N) Q).comp_left rfl
  have heq (b : ℝ) : iteratedDeriv N g b = (weightedOffset s P b : ℂ) := by
    have h := congrFun hder b
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv] at h
    rw [iteratedDeriv_eq_iteratedFDeriv, show g = Complex.ofRealCLM ∘ H from rfl,
      Complex.ofRealCLM.iteratedFDeriv_comp_left hH.contDiffAt (by rfl)]
    exact congrArg Complex.ofReal h
  refine ⟨z, hzc, hzk, hzc.memLp_of_hasCompactSupport hzk, hzz, fun u ↦ ?_⟩
  let a : ℂ := ((∏ i, ⟪(u : Space (h+1)), v i⟫_ℝ : ℝ) : ℂ)
  suffices he : radonProfile u z = fun b ↦ a * (weightedOffset s P b : ℂ) from congrFun he
  apply continuous_eq_of_fourier_eq (continuous_radonProfile_of_ball_support u hzc hzz)
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_weightedOffset hs₀.le P)))
    (radonProfile_integrable u (hzc.integrable_of_hasCompactSupport hzk))
    ((integrable_weightedOffset hs₀ P).ofReal.const_mul a)
  intro t
  rw [radon_fourier_slice u (hzc.integrable_of_hasCompactSupport hzk)]
  change 𝓕 (fun x ↦ iteratedFDeriv ℝ N f x v) _ = _
  rw [directional_radon_fourier hf hfc hg hgk v u (funext (hfu u)) t, funext heq]
  change a * 𝓕 (fun b ↦ (weightedOffset s P b : ℂ)) t = _
  change _ = 𝓕 (fun b ↦ a * (weightedOffset s P b : ℂ)) t
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul,
    mul_left_comm _ a, integral_const_mul]

end ShallowSobolev
