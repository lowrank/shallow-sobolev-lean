module

public import ShallowSobolev.MultiscaleCone
public import ShallowSobolev.ModulatedTest

/-! # Spatial tests of signed trigonometric polynomials in the Fourier cone

A finite collection of offset bands gives one real `L²` test on the ball.
It kills all polynomial units and its value on every remaining ridge is the
signed orbit average at the corresponding hyperplane parameters.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Polynomial Finset Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal Real

namespace ShallowSobolev

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem torusPolynomial_energy {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (∫ x, ‖torusPolynomial S c x‖^2 ∂torusMeasure d) = ∑ n ∈ S, ‖c n‖^2 := by
  let f := torusPolynomial S c
  have hLp : ContinuousMap.toLp 2 volume ℂ f=∑ n ∈ S, c n • mFourierLp 2 n := by
    simp [f,torusPolynomial,map_sum,mFourierLp]
  have hsum := (orthonormal_mFourier (d := Fin d)).inner_sum c c S
  apply Complex.ofReal_injective
  calc
    _ = ∫ x, f x*conj (f x) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [f,Complex.mul_conj,Complex.sq_norm])
    _ = ⟪ContinuousMap.toLp 2 volume ℂ f,ContinuousMap.toLp 2 volume ℂ f⟫_ℂ :=
      (ContinuousMap.inner_toLp volume f f).symm
    _ = _ := by rw [hLp,hsum]; simp [mul_comm (conj _),Complex.mul_conj,Complex.sq_norm,Complex.ofReal_sum]

private theorem signedPolynomial_energy {d : ℕ} (p : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (∫⁻ x, ENNReal.ofReal ((signedTorusPolynomial p S c x)^2) ∂torusMeasure d) ≤
      ENNReal.ofReal (∑ n ∈ S, ‖c n‖^2) := by
  have : IsProbabilityMeasure (torusMeasure d) := by dsimp [torusMeasure]; infer_instance
  let f := torusPolynomial S c
  let g (x : UnitAddTorus (Fin d)) := (f x).re
  have hg : Continuous g := Complex.continuous_re.comp f.continuous
  have hi : Integrable (fun x ↦ (signedTorusPolynomial p S c x)^2) (torusMeasure d) := ((signedTorusPolynomial p S c).continuous.pow 2).integrable_of_hasCompactSupport
    (μ := torusMeasure d) (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun x ↦ sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  apply (signedOrbitAverage_energy p hg).trans
  rw [← torusPolynomial_energy S c]
  apply integral_mono ((hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  change (f x).re^2 ≤ ‖f x‖^2
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f x)) 2

/-- The node evaluation includes the fixed angular and offset windows.
The squared norm is bounded by the weighted coefficient energy, independently
of the band count and of all coefficients. -/
theorem finite_cone_test (h k L N : ℕ) (hk : 1≤k) (hL : (h:ℝ)/2+(k+1:ℕ)<L+1/2)
    (hpL : k+1≤L) (hNL : N≤L) (hN : 2*(k+1)+h+1≤2*N) :
    let p := k+1
    let M := 2*p+h
    ∃ C : ℝ, 0<C ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ) (S : ℕ → Finset (Fin (h+1) → ℤ))
      (c : ℕ → (Fin (h+1) → ℤ) → ℂ),
      (∀ i ∈ I, 0<q i) → (∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i≤q j) →
      (∀ i ∈ I, ∀ n ∈ S i, inTestCone L n ∧ (n (Fin.last h)).natAbs<q i) →
      ∃ Z : Target (h+1),
        ‖Z‖^2 ≤ C*∑ i ∈ I, (q i:ℝ)^M*∑ n ∈ S i, ‖c i n‖^2 ∧
        (∀ w : Space (h+1), ∀ b, ⟪powerProfile k w b,Z⟫_ℝ=0) ∧
        ∀ (u : UnitNormal h) (b : ℝ), |b| ≤ 1 → ⟪ridgeProfile k u b,Z⟫_ℝ =
          lastAngularWindow u*((-1:ℝ)^p*k.factorial*positivePower (L+1/2) (1-b^2))*
            ∑ i ∈ I, signedTorusPolynomial p (S i) (c i) (nodeAngles u.val b) := by
  let p := k+1
  let M := 2*p+h
  obtain ⟨K,hK,H⟩ := multiscale_cone_norm h p L N (by dsimp [p]; omega) hpL hNL hN
  refine ⟨K,hK,fun I q S c hq hsep hc ↦ ?_⟩
  let P (i : ℕ) := coneOffsetPolynomial p (S i) (c i)
  let U (i : ℕ) := signedTorusPolynomial p (S i) (c i)
  obtain ⟨z,hz,hzk,hzero,hpr⟩ := (finite_cone_profile hL I S c (fun i hi n hn ↦ (hc i hi n hn).1)).realize_real
  let f (x : Space (h+1)) : ℂ := z x
  have hfc : Continuous f := Complex.continuous_ofReal.comp hz
  have hfk : HasCompactSupport f := hzk.comp_left (g := Complex.ofReal) rfl
  have hm : MemLp f 2 volume := hfc.memLp_of_hasCompactSupport hfk
  have hi : Integrable f := hfc.integrable_of_hasCompactSupport hfk
  let Z : Target (h+1) := (memLp_ball hz 1).toLp z
  have hz0 : globalNorm 0 (hm.toLp f) = ENNReal.ofReal ‖Z‖ := (supported_real_extends hz hzk hzero).2
  have hpr' (u : UnitNormal h) (b : ℝ) : radonProfile u f b = (lastAngularWindow u:ℂ)*
      (((deriv^[p]) (weightedOffset (L+1/2) (∑ i ∈ I, P i u)) b:ℝ):ℂ) := by simpa only [Complex.ofReal_mul] using hpr u b
  have hσ : (p:ℝ)<L+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hpair := realBallTest_of_polynomial_data hk hσ hfc hfk (fun x hx ↦ by simp [f,hzero x hx]) hpr'
  have hreal : realBallTest hfc=Z := Lp.ext ((MemLp.coeFn_toLp _).trans ((MemLp.coeFn_toLp _).symm))
  rw [hreal] at hpair
  refine ⟨Z,?_,hpair.1,fun u b hb ↦ ?_⟩
  · have he (i : ℕ) (hi : i∈I) : ∀ u, (P i u).natDegree<q i :=
      coneOffsetPolynomial_degree (hq i hi) (S i) (c i) (fun n hn ↦ (hc i hi n hn).2)
    have ha := H I q P U f he hsep (fun i _ ↦ coneOffsetPolynomial_chart (S i) (c i)) hpr' hi hm
    rw [hz0,← ENNReal.ofReal_pow (norm_nonneg _)] at ha
    have hn (i : ℕ) : 0 ≤ ∑ n ∈ S i, ‖c i n‖^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    let e (i : ℕ) := (q i:ℝ)^M*∑ n ∈ S i, ‖c i n‖^2
    have he' (i : ℕ) : 0≤ e i := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hn i)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le (sum_nonneg (fun i _ ↦ he' i)))).mp
    apply ha.trans
    rw [ENNReal.ofReal_mul hK.le,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ he' i)]
    apply mul_le_mul_right _ _
    apply sum_le_sum
    intro i _
    rw [show ENNReal.ofReal (e i)=_ from ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_mul_right (signedPolynomial_energy p (S i) (c i)) _
  · rw [hpair.2,weightedOffset,Polynomial.eval_finsetSum,nodeAngles_eq_chart]
    have hv (i : ℕ) : (P i u).eval b=U i (angleOffset (sphereAngles u) (unitAngle b)) := by
      have h := coneOffsetPolynomial_chart (p := p) (S i) (c i) u (Real.arccos b)
      simpa only [Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2,unitAngle] using h
    simp only [hv]; ring

end ShallowSobolev
