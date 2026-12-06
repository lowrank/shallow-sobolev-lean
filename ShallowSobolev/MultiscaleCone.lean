module

public import ShallowSobolev.ConeSynthesis
public import ShallowSobolev.ConeBandNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The spatial norm for a sum of cone bands

The adjacent Fourier estimates are summed before integration over directions.
The resulting bound uses the sum of the weighted squared torus norms of the
bands, uniformly in their number.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Polynomial Finset Set UnitAddTorus
open scoped InnerProductSpace ENNReal Real

namespace ShallowSobolev

private theorem continuous_chart_energy {h : ℕ} (P : UnitNormal h → ℝ[X])
    {U : UnitAddTorus (Fin (h+1)) → ℝ} (hU : Continuous U)
    (he : ∀ (u : UnitNormal h) (t : ℝ), (P u).eval (Real.cos t) =
      U (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle))) :
    Continuous (fun u ↦ angleEnergy (P u)) := by
  have hθ : Continuous (sphereAngles (h := h)) := continuous_pi fun i ↦
    continuous_unitAngle.comp ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtype_val)
  let g (u : UnitNormal h) (t : ℝ) := U (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle))^2
  have hg : Continuous (Function.uncurry g) := by
    have hc : Continuous (fun z : UnitNormal h × ℝ ↦ (sphereAngles z.1, ((z.2/(2*Real.pi):ℝ):UnitAddCircle))) :=
      (hθ.comp continuous_fst).prodMk (by fun_prop)
    exact (hU.comp ((continuous_angleOffset h).comp hc)).pow 2
  unfold angleEnergy
  simp_rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _

/-- Squared spatial energy of an inverse whose Radon profiles come from
polynomials in separated offset bands. This estimate holds for arbitrary
angular coefficients represented by continuous functions on the torus. -/
theorem multiscale_cone_norm (h p L N : ℕ) (hp : 1 ≤ p) (hpL : p ≤ L) (hNL : N ≤ L)
    (hN : 2*p+h+1 ≤ 2*N) :
    ∃ C : ℝ, 0<C ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ) (P : ℕ → UnitNormal h → ℝ[X])
      (U : ℕ → C(UnitAddTorus (Fin (h+1)),ℝ)) (z : Space (h+1) → ℂ),
      (∀ i ∈ I, ∀ u, (P i u).natDegree < q i) →
      (∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i ≤ q j) →
      (∀ i ∈ I, ∀ (u : UnitNormal h) (t : ℝ), (P i u).eval (Real.cos t) =
        U i (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle))) →
      (∀ u b, radonProfile u z b = (lastAngularWindow u:ℂ)*
        (((deriv^[p]) (weightedOffset (L+1/2) (∑ i ∈ I, P i u)) b:ℝ):ℂ)) →
      ∀ (hz : Integrable z) (hm : MemLp z 2 volume),
        (globalNorm 0 (hm.toLp z))^2 ≤ ENNReal.ofReal C*
          ∑ i ∈ I, ENNReal.ofReal ((q i:ℝ)^(2*p+h))*
            ∫⁻ x, ENNReal.ofReal ((U i x)^2) ∂torusMeasure (h+1) := by
  let M := 2*p+h
  let σ : ℝ := L+1/2
  have heM : M-1+1=M := by dsimp [M]; omega
  have hσ (j : ℕ) (hj : j ≤ L) : (j:ℝ)<σ := by
    dsimp [σ]; have h' : (j:ℝ)≤L := by exact_mod_cast hj
    linarith
  obtain ⟨B,hB,H⟩ := sum_offset_bands N (M-1) (hσ N hNL) (by dsimp [M]; omega)
  let D := (2*Real.pi)^(2*p)
  let T := 2*Real.pi * (((2*(h+1):ℕ):ℝ)*(2*Real.pi)^h)
  have hD : 0<D := by dsimp [D]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  refine ⟨D*B*T,by positivity,fun I q P U z hQ hsep hE hprof hz hm ↦ ?_⟩
  let v (i : ℕ) := ENNReal.ofReal ((q i:ℝ)^M)
  let S (i : ℕ) (u : UnitNormal h) := ENNReal.ofReal ((lastAngularWindow u)^2)*ENNReal.ofReal (angleEnergy (P i u))
  let E (i : ℕ) := ∫⁻ x, ENNReal.ofReal ((U i x)^2) ∂torusMeasure (h+1)
  have hSm (i : ℕ) (hi : i∈I) : Measurable (S i) := by
    have hlast : Continuous (lastAngularWindow (h := h)) :=
      (((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2)
    exact ((hlast.pow 2).measurable.ennreal_ofReal).mul
      ((continuous_chart_energy (P i) (U i).continuous (hE i hi)).measurable.ennreal_ofReal)
  have hEn (i : ℕ) (u : UnitNormal h) : 0 ≤ angleEnergy (P i u) :=
    intervalIntegral.integral_nonneg Real.pi_nonneg (fun _ _ ↦ sq_nonneg _)
  have hangle (i : ℕ) (hi : i∈I) : (∫⁻ u, S i u ∂(volume : Measure (Space (h+1))).toSphere) ≤ ENNReal.ofReal T*E i := by
    apply (angular_offset_energy (P i) (U i).continuous (hE i hi)).trans_eq
    congr 1
    symm
    dsimp only [T]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
    push_cast; rfl
  have hr (u : UnitNormal h) : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (|r|^h*‖𝓕 (radonProfile u z) r‖^2)) ≤
      ENNReal.ofReal (D*B)*∑ i ∈ I, v i*S i u := by
    let V := weightedOffset σ (∑ i ∈ I, P i u)
    let f (b : ℝ) : ℂ := V b
    have hv : ContDiff ℝ p V := ((contDiff_positivePower p (hσ p hpL)).comp
      (contDiff_const.sub (contDiff_id.pow 2))).mul (by exact_mod_cast (∑ i ∈ I, P i u).contDiff_aeval p)
    have hk : HasCompactSupport V := compact_weightedOffset (by dsimp [σ]; positivity) _
    let g (r : ℝ) := (1+|r|)^M*‖𝓕 f r‖^2
    have hn (r : ℝ) : 0 ≤ g r := by dsimp [g]; positivity
    obtain ⟨hi,he⟩ := H I q (fun i ↦ P i u) (fun i hi ↦ hQ i hi u) hsep
    rw [heM] at hi he
    let c := D*(lastAngularWindow u)^2
    have hc : 0 ≤ c := mul_nonneg hD.le (sq_nonneg _)
    calc
      _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (c*g r) := by
        apply lintegral_mono; intro r; apply ENNReal.ofReal_le_ofReal
        rw [profile_deriv_norm (lastAngularWindow u) hv hk (hprof u) r]
        have hpow : |r|^M ≤ (1+|r|)^M := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖𝓕 f r‖)) hc)
        dsimp only [c,D,M,f,V]; rw [pow_add]; ring_nf; exact le_rfl
      _ ≤ ∫⁻ r, ENNReal.ofReal (c*g r) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (c*(∫ r, g r)) := (ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
        (.of_forall (fun r ↦ mul_nonneg hc (hn r)))).symm.trans (by rw [integral_const_mul])
      _ ≤ ENNReal.ofReal (c*(B*∑ i ∈ I, (q i:ℝ)^M*angleEnergy (P i u))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hc)
      _ = _ := by
        dsimp only [c,S,v]
        have hs := ENNReal.ofReal_sum_of_nonneg (s := I) (fun i (_ : i∈I) ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg (q i)) M) (hEn i u))
        rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hB.le,hs,ENNReal.ofReal_mul hD.le,ENNReal.ofReal_mul hD.le]
        simp only [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),Finset.mul_sum]
        apply sum_congr rfl; intro i _; ac_rfl
  rw [globalNorm_sq_radon 0 hz hm]
  simp only [Real.rpow_zero,one_mul]
  calc
    _ ≤ _ := lintegral_mono hr
    _ = ENNReal.ofReal (D*B)*∑ i ∈ I, v i*∫⁻ u, S i u ∂(volume : Measure (Space (h+1))).toSphere := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum I (f := fun i u ↦ v i*S i u) (fun i hi ↦ measurable_const.mul (hSm i hi))]
      simp only [v,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (D*B)*∑ i ∈ I, v i*(ENNReal.ofReal T*E i) :=
      mul_le_mul_right (sum_le_sum fun i hi ↦ mul_le_mul_right (hangle i hi) (v i)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_pos hD hB).le]
      simp only [Finset.mul_sum]
      apply sum_congr rfl; intro i _; dsimp only [M,v,E]; ac_rfl

end ShallowSobolev
