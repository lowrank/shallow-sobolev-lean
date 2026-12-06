module

public import ShallowSobolev.Slices
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The saturation lower bound on the unit ball

We average the finite-difference estimate over the ball of radius one half.
Each sample is a translate of the base point by a vector of length at most one half.
-/

@[expose] public noncomputable section

open MeasureTheory Finset FourierTransform
open scoped InnerProductSpace ENNReal SchwartzMap ContDiff

namespace ShallowSobolev

private abbrev halfVolume (d : ℕ) : Measure (Space d) := volume.restrict (Metric.ball 0 (1 / 2))

private theorem translated_norm_le {d : ℕ} {f : Space d → ℝ} (hf : Continuous f)
    {u : Space d} (hu : ‖u‖ ≤ 1 / 2) :
    lpNorm (fun x ↦ f (x + u)) 2 (halfVolume d) ≤ lpNorm f 2 (ballVolume d) := by
  have hsub : Metric.ball (0 : Space d) (1 / 2) ⊆ (· + u) ⁻¹' Metric.ball 0 1 := by
    intro x hx
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx ⊢
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hm : Measurable (fun x : Space d ↦ x + u) := (continuous_id.add continuous_const).measurable
  have hmap : (halfVolume d).map (· + u) ≤ ballVolume d := by
    calc
      _ ≤ (volume.restrict ((· + u) ⁻¹' Metric.ball 0 1)).map (· + u) :=
        Measure.map_mono (Measure.restrict_mono_set volume hsub) hm
      _ = _ := by rw [← Measure.restrict_map hm measurableSet_ball, map_add_right_eq_self]; rfl
  have hf' := memLp_ball (hf.comp (continuous_id.add (continuous_const (y := u)))) (1 / 2)
  apply (ENNReal.toReal_le_toReal hf'.ne (memLp_ball hf 1).ne).mpr
  calc
    eLpNorm (fun x ↦ f (x + u)) 2 (halfVolume d) = eLpNorm f 2 ((halfVolume d).map (· + u)) :=
      (eLpNorm_map_measure hf.aestronglyMeasurable hm.aemeasurable).symm
    _ ≤ _ := eLpNorm_mono_measure _ hmap

private def halfMass (d : ℕ) : ℝ := (halfVolume d).real Set.univ ^ (2 : ℝ)⁻¹

private theorem halfMass_pos (d : ℕ) : 0 < halfMass d := by
  apply Real.rpow_pos_of_pos
  simp only [Measure.real, halfVolume, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
    measure_ball_lt_top.ne

/-- On the unit ball the *same* monomial has error at least `c n^(-(k+1))` against every
width-`n` network. The constant is independent of the direction of the unit vector. -/
theorem monomial_lower {d : ℕ} (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Space d), ‖v‖ = 1 → ∀ (n : ℕ), 1 ≤ n →
      ∀ N : Network d n, c / (n : ℝ) ^ (k + 1) ≤
        lpNorm (fun x ↦ ⟪v, x⟫_ℝ ^ (k + 1) - N.eval k x) 2 (ballVolume d) := by
  let p := k + 1
  let M := stencilMass p
  have hM : 0 < M := stencilMass_pos _
  have hp : 0 < (p : ℝ) := by dsimp [p]; positivity
  have hmass := halfMass_pos d
  refine ⟨(p.factorial : ℝ) * halfMass d / (2 * M * (4 * (p : ℝ)) ^ p), by positivity, ?_⟩
  intro v hv n hn N
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let h : ℝ := 1 / (4 * p * n)
  have hh : 0 < h := by dsimp [h]; positivity
  let R (x : Space d) := ⟪v, x⟫_ℝ ^ p - N.eval k x
  have hR : Continuous R :=
    ((continuous_const.inner continuous_id).pow _).sub (N.continuous_eval k)
  let u (j l : ℕ) := (h * ((j : ℝ) * p + l)) • v
  have hu {j l : ℕ} (hj : j ∈ range (2 * n)) (hl : l ∈ range (p + 1)) : ‖u j l‖ ≤ 1 / 2 := by
    have hj' : (j : ℝ) + 1 ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    have hl' : (l : ℝ) ≤ p := by exact_mod_cast mem_range_succ_iff.mp hl
    have hbound : (j : ℝ) * p + l ≤ 2 * n * p := by nlinarith [mul_le_mul_of_nonneg_right hj' hp.le]
    have hpos : 0 ≤ h * ((j : ℝ) * p + l) := by positivity
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hv, mul_one]
    dsimp [h]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let W (j l : ℕ) (x : Space d) := |stencilCoeff p l| * |R (x + u j l)|
  have hW (j l : ℕ) : Continuous (W j l) := continuous_const.mul
    (hR.comp (continuous_id.add continuous_const)).abs
  let C := (n : ℝ) * (h ^ p * (p.factorial : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlower : C * halfMass d ≤
      lpNorm (∑ j ∈ range (2 * n), ∑ l ∈ range (p + 1), W j l) 2 (halfVolume d) := by
    have hc : Continuous (∑ j ∈ range (2 * n), ∑ l ∈ range (p + 1), W j l) := by
      change Continuous (fun x ↦ (∑ j ∈ range (2 * n), ∑ l ∈ range (p + 1), W j l) x)
      simp only [Finset.sum_apply]
      exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦ hW j l
    have he := lpNorm_mono_real (memLp_ball hc (1 / 2)) (f := fun _ ↦ C) (fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hC, Finset.sum_apply] using
        slice_stencil_bound N k x v hv hh)
    simpa only [lpNorm_const' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤),
      Real.norm_eq_abs, abs_of_nonneg hC, ENNReal.toReal_ofNat, halfMass] using he
  have singleTerm {j l : ℕ} (hj : j ∈ range (2 * n)) (hl : l ∈ range (p + 1)) :
      lpNorm (W j l) 2 (halfVolume d) ≤ |stencilCoeff p l| * lpNorm R 2 (ballVolume d) := by
    have he : W j l = |stencilCoeff p l| • (fun x ↦ |R (x + u j l)|) := rfl
    rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_abs,
      lpNorm_fun_abs (f := fun x ↦ R (x + u j l))
        (hR.comp (continuous_id.add continuous_const)).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (translated_norm_le hR (hu hj hl)) (abs_nonneg _)
  have hup : C * halfMass d ≤ (2 * n : ℝ) * (M * lpNorm R 2 (ballVolume d)) := by
    apply hlower.trans
    calc
      _ ≤ ∑ j ∈ range (2 * n), lpNorm (∑ l ∈ range (p + 1), W j l) 2 (halfVolume d) :=
        lpNorm_sum_le (fun j _ ↦ by
          change MemLp (fun x ↦ (∑ l ∈ range (p + 1), W j l) x) _ _
          simp only [Finset.sum_apply]
          exact memLp_finsetSum _ fun l _ ↦ memLp_ball (hW j l) _) (by norm_num)
      _ ≤ ∑ j ∈ range (2 * n), ∑ l ∈ range (p + 1),
            |stencilCoeff p l| * lpNorm R 2 (ballVolume d) :=
        sum_le_sum fun _ hj ↦ (lpNorm_sum_le (fun l _ ↦ memLp_ball (hW _ l) _) (by norm_num)).trans
          (sum_le_sum fun _ hl ↦ singleTerm hj hl)
      _ = _ := by simp [← sum_mul, M, stencilMass]
  dsimp [C, h] at hup
  change _ ≤ lpNorm R 2 (ballVolume d)
  rw [one_div, inv_pow, mul_pow (4 * (p : ℝ))] at hup
  field_simp at hup ⊢
  nlinarith [mul_pos hn' hM]

private theorem schwartz_globalNorm_lt_top {d : ℕ} (s : ℝ) (φ : 𝓢(Space d, ℂ)) :
    globalNorm s (φ.toLp 2) < ⊤ := by
  let w (x : Space d) : ℝ := (1 + ‖x‖ ^ 2) ^ (s / 2)
  have hw : w.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _
  let ψ : 𝓢(Space d, ℂ) := SchwartzMap.smulLeftCLM ℂ w (𝓕 φ)
  apply (le_of_eq ?_).trans_lt (ψ.memLp 2 volume)
  unfold globalNorm
  rw [SchwartzMap.toLp_fourier_eq]
  apply eLpNorm_congr_ae
  filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with x hx
  simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply hw, hx, w]

private def monomialCutoff {d : ℕ} (v : Space d) (p : ℕ) : 𝓢(Space d, ℂ) :=
  let χ : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩
  let g (x : Space d) := χ x * ⟪v, x⟫_ℝ ^ p
  have hc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hs : ContDiff ℝ ∞ g := χ.contDiff.mul ((contDiff_const.inner ℝ contDiff_id).pow p)
  (hc.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)

private theorem monomialCutoff_eq {d : ℕ} (v : Space d) (p : ℕ)
    {x : Space d} (hx : x ∈ Metric.ball 0 1) : monomialCutoff v p x = (⟪v, x⟫_ℝ ^ p : ℝ) := by
  let χ : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩
  change ((χ x * ⟪v, x⟫_ℝ ^ p : ℝ) : ℂ) = _
  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]

/-- A fixed scalar multiple of the coordinate polynomial is in the restriction unit ball
and gives the saturation lower bound simultaneously at every positive width. -/
theorem saturation_witness {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (s : ℝ) :
    ∃ (f : Target d) (r c : ℝ), 0 < r ∧ 0 < c ∧
      (f =ᵐ[ballVolume d] fun x ↦ r * x ⟨0, hd⟩ ^ (k + 1)) ∧
      restrictionNorm s f ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (c / (n : ℝ) ^ (k + 1)) ≤ bestError k n f := by
  let i : Fin d := ⟨0, hd⟩
  let v : Space d := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvx (x : Space d) : ⟪v, x⟫_ℝ = x i := by simp [v, EuclideanSpace.inner_single_left]
  let p := k + 1
  let φ := monomialCutoff v p
  let B := globalNorm s (φ.toLp 2)
  have hB : B ≠ ⊤ := (schwartz_globalNorm_lt_top s φ).ne
  let r : ℝ := (B.toReal + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let g (x : Space d) := r * ⟪v, x⟫_ℝ ^ p
  have hg : Continuous g := continuous_const.mul ((continuous_const.inner continuous_id).pow p)
  let f : Target d := (memLp_ball hg 1).toLp g
  have hf : f =ᵐ[ballVolume d] g := (memLp_ball hg 1).coeFn_toLp
  have hF : ((r : ℂ) • φ.toLp 2 : Extension d) =ᵐ[volume] fun x ↦ (r : ℂ) * φ x := by
    filter_upwards [Lp.coeFn_smul (r : ℂ) (φ.toLp 2), φ.coeFn_toLp 2 volume] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  have hext : Extends ((r : ℂ) • φ.toLp 2) f := by
    constructor
    · filter_upwards [hF] with x hx
      rw [hx]
      change ((r : ℂ) * ((_: ℝ) : ℂ)).im = 0
      rw [← Complex.ofReal_mul]
      rfl
    · filter_upwards [hf, (ae_restrict_of_ae hF : _ =ᵐ[ballVolume d] _),
        ae_restrict_mem (μ := (volume : Measure (Space d))) measurableSet_ball] with x hx hFx hxB
      rw [hx, hFx, show φ x = _ from monomialCutoff_eq v p hxB]
      rw [← Complex.ofReal_mul]
      rfl
  obtain ⟨c, hc, hl⟩ := monomial_lower (d := d) k
  refine ⟨f, r, r * c, hr, mul_pos hr hc, hf.trans (.of_forall fun x ↦ by simp [g, hvx, i, p]),
    (iInf₂_le (f := fun F (_ : Extends F f) ↦ globalNorm s F) _ hext).trans ?_, ?_⟩
  · rw [globalNorm_smul, abs_of_pos hr]
    change ENNReal.ofReal r * B ≤ 1
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    dsimp [r]
    rw [inv_mul_eq_div, div_le_one (by positivity)]
    linarith
  · intro n hn
    refine le_iInf fun N ↦ ?_
    let N' : Network d n := fun j ↦ { N j with coeff := r⁻¹ * (N j).coeff }
    have heval (x : Space d) : N'.eval k x = r⁻¹ * N.eval k x := by
      simp [N', Network.eval, Neuron.eval, Finset.mul_sum, mul_assoc]
    let R (x : Space d) := ⟪v, x⟫_ℝ ^ p - N'.eval k x
    have herr (x : Space d) : g x - N.eval k x = r • R x := by
      simp [R, g, heval, smul_eq_mul, mul_sub, hr.ne']
    have hbound := mul_le_mul_of_nonneg_left (hl v hv n hn N') hr.le
    have hnorm : r * c / (n : ℝ) ^ p ≤ lpNorm (r • R) 2 (ballVolume d) := by
      simpa [lpNorm_const_smul, Real.norm_eq_abs, abs_of_pos hr, R, mul_div_assoc] using hbound
    have ha : (fun x ↦ f x - N.eval k x) =ᵐ[ballVolume d] r • R :=
      hf.mono fun x hx ↦ (congrArg (· - N.eval k x) hx).trans (herr x)
    rw [eLpNorm_congr_ae ha, ← ofReal_lpNorm]
    · exact ENNReal.ofReal_le_ofReal hnorm
    · apply memLp_ball
      exact continuous_const.smul (((continuous_const.inner continuous_id).pow p).sub
        (N'.continuous_eval k))

/-- The saturation lower bound for the actual worst-case error in Theorem 1.
It holds at every positive smoothness, including the two regimes below saturation. -/
theorem saturation_lower {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c / (n : ℝ) ^ (k + 1)) ≤ worstError d k s n := by
  obtain ⟨f, _, c, _, hc, _, hf, h⟩ := saturation_witness hd k s
  exact ⟨c, hc, fun n hn ↦ (h n hn).trans (le_iSup₂ (f := fun f _ ↦ bestError k n f) f hf)⟩

end ShallowSobolev
