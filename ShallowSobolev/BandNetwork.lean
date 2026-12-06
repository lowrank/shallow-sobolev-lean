module

public import ShallowSobolev.OneBand

/-! # Network realization of a multivariate Fourier band

On a centered cube the argument of a grid ridge traverses a bounded number of
periods. An integer shift puts this interval in the range of the Bernoulli spline
realization. The same network then works over the entire cube.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set
open scoped InnerProductSpace

namespace ShallowSobolev

private theorem network_sum_pointwise {ι : Type*} {d : ℕ} (S : Finset ι)
    (w : ι → ℕ) (G : ∀ i, Network d (w i)) (k : ℕ) :
    ∃ N : Network d (∑ i ∈ S, w i), ∀ x, N.eval k x = ∑ i ∈ S, (G i).eval k x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨Fin.elim0, fun x ↦ by simp [Network.eval]⟩
  | insert i S hi ih =>
    obtain ⟨N, hN⟩ := ih
    rw [sum_insert hi]
    refine ⟨Fin.addCases (G i) N, fun x ↦ ?_⟩
    rw [sum_insert hi, ← hN]
    simp [Network.eval, Fin.sum_univ_add]

def bandInput {h : ℕ} (t : ℝ) (x : Fin h → ℝ) : Space (h + 1) :=
  WithLp.toLp 2 (Fin.cons t x)

private def gridNormal {h : ℕ} (R : ℝ) (l : Fin h → ℤ) : Space (h + 1) :=
  WithLp.toLp 2 (Fin.cons 1 (fun i ↦ (l i : ℝ) / (4 * R)))

private theorem normal_inner {h : ℕ} (R : ℝ) (l : Fin h → ℤ) (t : ℝ) (x : Fin h → ℝ) :
    ⟪gridNormal R l, bandInput t x⟫_ℝ = t + (∑ i, (l i : ℝ) * x i) / (4 * R) := by
  simp only [gridNormal, bandInput, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Real.inner_apply, one_mul, Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem normal_range {h : ℕ} {R : ℝ} (hR : 0 < R) (l : Fin h → ℤ)
    {x : Fin h → ℝ} (hx : x ∈ transverseCube h) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |⟪gridNormal R l, bandInput t x⟫_ℝ| ≤ (gridRadius R l : ℝ) := by
  let w := slopeWeight R l
  have hw : 1 ≤ w := slopeWeight_one_le hR l
  have hs (i : Fin h) : |((l i : ℝ) * x i) / (4 * R)| ≤ w := by
    have hxi := hx i
    have hxi' : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hli := slopeWeight_coordinate hR l i
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * R), div_le_iff₀ (by positivity)]
    have h : |(l i : ℝ)| ≤ w * R := (div_le_iff₀ hR).mp (by dsimp [w]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left hxi' (abs_nonneg (l i : ℝ)), mul_nonneg (by linarith : 0 ≤ w) hR.le]
  rw [normal_inner, Finset.sum_div]
  calc
    _ ≤ |t| + ∑ i, |((l i : ℝ) * x i) / (4 * R)| :=
      (abs_add_le ..).trans (add_le_add_right (Finset.abs_sum_le_sum_abs ..) _)
    _ ≤ w + ∑ _ : Fin h, w := add_le_add (by linarith) (sum_le_sum fun i _ ↦ hs i)
    _ = ((h : ℝ) + 1) * w := by simp; ring
    _ ≤ _ := Nat.le_ceil _

private theorem cast_nat_circle (n : ℕ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [show (n : ℝ) = n • (1 : ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]

/-- At every shift the real part of the multidimensional spline is a single network
with the stated width, pointwise on the cube. -/
theorem bandSpline_network {h k : ℕ} (hk : 1 ≤ k) {R v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (hm : ∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * R) :
    ∃ n : ℕ, (n : ℝ) ≤ (2 * ((h : ℝ) + 2) + (k + 1 : ℕ)) * 4 ^ h * R ^ (h + 1) * v ∧
      ∀ θ : UnitAddCircle, ∃ G : Network (h + 1) n, ∀ t : ℝ, |t| ≤ 1 / 2 →
        ∀ x ∈ transverseCube h, G.eval k (bandInput t x) = (bandSpline hk R v M N c θ x t).re := by
  let S := activeSlopes h R v
  let w (l : Fin h → ℤ) := (k + 1) + gridKnots R v l * (2 * gridRadius R l)
  have hR₀ : 0 < R := by linarith
  refine ⟨∑ l ∈ S, w l, ?_, fun θ ↦ ?_⟩
  · push_cast
    simpa only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, S,
      add_comm ((k : ℝ) + 1)] using (activeSlopes_width (h := h) (p := k + 1) hR hv)
  have hdir (l : Fin h → ℤ) : ∃ G : Network (h + 1) (w l), l ∈ S → ∀ t : ℝ, |t| ≤ 1 / 2 →
      ∀ x ∈ transverseCube h, G.eval k (bandInput t x) =
        (retainedProfile hk R v M N c θ l ((t : UnitAddCircle) + gridOffset R l x)).re := by
    by_cases hl : l ∈ S
    · have hK := (mem_activeSlopes hR hv l).mp hl
      have hn : 0 < gridKnots R v l := by
        exact_mod_cast (show (0 : ℝ) < gridKnots R v l by linarith)
      let : NeZero (gridKnots R v l) := ⟨hn.ne'⟩
      have hnd (m : ℤ) (hm' : m ∈ M) : ¬(gridKnots R v l : ℤ) ∣ m := by
        intro he
        have hlt : |m| < (gridKnots R v l : ℤ) := by
          exact_mod_cast (show |(m : ℝ)| < (gridKnots R v l : ℝ) by linarith [(hm m hm').2])
        have hnat : m.natAbs < (gridKnots R v l : ℤ).natAbs := by
          rw [Int.natAbs_natCast]
          exact_mod_cast (show (m.natAbs : ℤ) < (gridKnots R v l : ℤ) by simpa using hlt)
        have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he hnat
        simpa [hz, hR₀.not_ge] using (hm m hm').1
      obtain ⟨G, hG⟩ := splineBand_network k hk (gridKnots R v l) (2 * gridRadius R l)
        M (fun m ↦ gridCoefficient R N c m l) hnd θ (gridNormal R l) (gridRadius R l)
      refine ⟨G, fun _ t ht x hx ↦ ?_⟩
      have hb := abs_le.mp (normal_range hR₀ l hx ht)
      have hi : ⟪gridNormal R l, bandInput t x⟫_ℝ + gridRadius R l ∈
          Icc (0 : ℝ) (↑(2 * gridRadius R l : ℕ) : ℝ) := by
        push_cast
        constructor <;> linarith [hb.1, hb.2]
      rw [hG _ hi]
      have he : ((⟪gridNormal R l, bandInput t x⟫_ℝ + gridRadius R l : ℝ) : UnitAddCircle) =
          (t : UnitAddCircle) + gridOffset R l x := by
        rw [AddCircle.coe_add, cast_nat_circle, add_zero, normal_inner, AddCircle.coe_add]
        rfl
      have hla : l ∈ activeSlopes h R v := hl
      simp only [he, retainedProfile, dite_eq_left hla, dite_eq_left hn, splineProfile,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    · exact ⟨fun _ ↦ ⟨0, 0, 0⟩, fun h ↦ (hl h).elim⟩
  choose G hG using hdir
  obtain ⟨net, hnet⟩ := network_sum_pointwise S w G k
  refine ⟨net, fun t ht x hx ↦ ?_⟩
  rw [hnet, bandSpline, Complex.re_sum]
  exact sum_congr rfl fun l hl ↦ hG l hl t ht x hx


/-- Representative of the longitudinal coordinate in the centered period. -/
def centeredPosition (t : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) t).1

private theorem real_part_energy_le {h : ℕ} (f : (Fin h → ℝ) → UnitAddCircle → ℂ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in transverseCube h, ∫ t, (f x t).re ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∫ x in transverseCube h, ∫ t, ‖f x t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hc : Continuous (Function.uncurry fun x t ↦ (f x t).re ^ 2) :=
    (Complex.continuous_re.comp hf).pow 2
  have hd : Continuous (Function.uncurry fun x t ↦ ‖f x t‖ ^ 2) := hf.norm.pow 2
  have intC {g : (Fin h → ℝ) → UnitAddCircle → ℝ} (hg : Continuous (Function.uncurry g)) :
      IntegrableOn (fun x ↦ ∫ t, g x t ∂AddCircle.haarAddCircle) (transverseCube h) := by
    apply integrableOn_transverseCube
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := AddCircle.haarAddCircle) hg (s := Set.univ) isCompact_univ
  apply integral_mono (intC hc) (intC hd)
  intro x
  have intf (g : (Fin h → ℝ) → UnitAddCircle → ℝ) (hg : Continuous (Function.uncurry g)) :
      Integrable (g x) AddCircle.haarAddCircle := by
    have hh : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
    exact hh.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply integral_mono (intf _ hc) (intf _ hd)
  intro t
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f x t)) 2

/-- The one-band network upper bound on the normalized spatial cube. The comparison
constant depends only on dimension and activation degree. Every shift realizes the
same width and satisfies the relative error estimate. -/
theorem one_band_approximation (h k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (R v : ℝ), 1 ≤ R → 1 ≤ v →
    ∀ (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ),
    (∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * R) →
    (∀ ν ∈ N, ∀ i, |(ν i : ℝ)| ≤ 2 * R) →
    ∃ n : ℕ, (n : ℝ) ≤ (2 * ((h : ℝ) + 2) + (k + 1 : ℕ)) * 4 ^ h * R ^ (h + 1) * v ∧
      ∀ θ : UnitAddCircle, ∃ G : Network (h + 1) n,
        (∀ t : ℝ, |t| ≤ 1 / 2 → ∀ x ∈ transverseCube h,
          G.eval k (bandInput t x) = (bandSpline hk R v M N c θ x t).re) ∧
        (∫ x in transverseCube h, ∫ t, ((bandPolynomial M N c x t).re -
          G.eval k (bandInput (centeredPosition t) x)) ^ 2 ∂AddCircle.haarAddCircle) ≤
          C * (1 / v) ^ (2 * (k + 1)) *
            ∫ x in transverseCube h, ∫ t, ‖bandPolynomial M N c x t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  obtain ⟨C, hC, H⟩ := one_band_spline_error h k hk
  refine ⟨C, hC, fun R v hR hv M N c hm hν ↦ ?_⟩
  obtain ⟨n, hn, HG⟩ := bandSpline_network hk hR hv M N c hm
  refine ⟨n, hn, fun θ ↦ ?_⟩
  obtain ⟨G, hG⟩ := HG θ
  refine ⟨G, hG, ?_⟩
  let e (x : Fin h → ℝ) (t : UnitAddCircle) := bandPolynomial M N c x t - bandSpline hk R v M N c θ x t
  have hc : Continuous (Function.uncurry e) := by
    dsimp [e, Function.uncurry, bandPolynomial, bandSpline, gridOffset]
    fun_prop
  rw [bandPolynomial_energy]
  apply le_trans _ ((real_part_energy_le e hc).trans (H R v hR hv M N c hm hν θ))
  apply le_of_eq
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ ↦ measurableSet_Ioc))
  intro x hx
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  have ht := (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) t).property
  have hb : |centeredPosition t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1.le, by
    dsimp only [centeredPosition]; linarith [ht.2]⟩
  have hcast : ((centeredPosition t : ℝ) : UnitAddCircle) = t := AddCircle.coe_equivIoc
  simp only [hG _ hb _ hx, hcast, e, Complex.sub_re]

end ShallowSobolev
