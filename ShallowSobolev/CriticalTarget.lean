module

public import ShallowSobolev.EndpointDensity
public import ShallowSobolev.RadialLift

/-! # A single normalization for the family of critical radial targets -/

@[expose] public noncomputable section

open MeasureTheory Set Polynomial Finset Metric
open scoped Real ENNReal InnerProductSpace

namespace ShallowSobolev

/-- The fixed window used for the radial density in the note. -/
def criticalWindow (d k : ℕ) := 2*d*(k+1)+2*d

def criticalDensity (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) :=
  normalizedEndpointDensity (criticalWindow (h+1) k) ((h:ℝ)*((k+1:ℕ)-1/2)) I q

theorem criticalDensity_continuous (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) :
    Continuous (criticalDensity h k I q) := by
  unfold criticalDensity normalizedEndpointDensity endpointOffsetDensity
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_weightedOffset (Nat.cast_nonneg _) _))

private theorem criticalDensity_support (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (b : ℝ) (hb : 1 < |b|) :
    criticalDensity h k I q b = 0 := by
  have hx : 1-b^2 ≤ 0 := by nlinarith [sq_abs b]
  have hw : 0 < (criticalWindow (h+1) k : ℝ) := by unfold criticalWindow; positivity
  simp [criticalDensity,normalizedEndpointDensity,endpointOffsetDensity,weightedOffset,positivePower,max_eq_right hx,Real.zero_rpow hw.ne']

/-- All separated frequency families share a positive normalization depending
only on dimension and activation degree. The target is the ridge synthesis
of the stated density, and it lies in the actual restriction Sobolev unit ball. -/
theorem critical_radial_targets (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    let s := ((h+1:ℕ):ℝ)*(k+1:ℕ)
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ), I.Nonempty → (∀ i ∈ I, 1 ≤ q i) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j) →
      ∃ Z : Target (h+1), ∃ F : Extension (h+1), Extends F Z ∧ globalNorm s F ≤ 1 ∧
        restrictionNorm s Z ≤ 1 ∧ IsRadialPolynomial Z ∧
        Z =ᵐ[ballVolume (h+1)] fun x ↦ c*(k.factorial:ℝ)⁻¹ *
          ∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ,
            (⟪x,u.val⟫_ℝ-b)^k*criticalDensity h k I q b) ∂(volume : Measure (Space (h+1))).toSphere := by
  let p := k+1
  let d := h+1
  let s := (d:ℝ)*p
  let β := (h:ℝ)*((p:ℝ)-1/2)
  let L := criticalWindow d k
  let N := d*p+1
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hp' : 2 ≤ (p:ℝ) := by dsimp [p]; exact_mod_cast (show 2 ≤ k+1 by omega)
  have hβ : 1 ≤ β := by
    dsimp [β]; nlinarith [mul_nonneg (sub_nonneg.mpr hh') (by linarith : 0 ≤ (p:ℝ)-1/2)]
  have hN : β+1 ≤ (N:ℝ) := by dsimp [β,N,d]; push_cast; nlinarith
  have hL : N < L := by dsimp [N,L,d,p,criticalWindow]; nlinarith
  have he : 2*s=2*β+2*(k+1:ℕ)+h := by dsimp [s,β,d,p]; push_cast; ring
  obtain ⟨C,hC,H⟩ := endpointDensity_energy_and_polynomial h k L N hβ hN hL
  obtain ⟨K,hK,Hext⟩ := radial_synthesis_extension h k hk hs (zero_le_one.trans hβ) he
  let c := (Real.sqrt (K*C))⁻¹
  have hpos : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hpos,fun I q hI hq hsep ↦ ?_⟩
  let a := criticalDensity h k I q
  obtain ⟨hi,hw,Q,hQ⟩ := H I q hI hq hsep
  obtain ⟨Z,F,hF,hbound,hZ⟩ := Hext (criticalDensity_continuous h k I q) (criticalDensity_support h k I q) hi
  have hscaled := hF.smul c
  have hnorm : globalNorm s F ≤ ENNReal.ofReal (Real.sqrt (K*C)) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (2:ℕ))).mp
    simp only [ENNReal.rpow_natCast,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (mul_pos hK hC).le]
    exact hbound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw hK.le))
  have hunit : globalNorm s ((c:ℂ) • F) ≤ 1 := by
    rw [globalNorm_smul,abs_of_pos hpos]
    apply (mul_le_mul_right hnorm (ENNReal.ofReal c)).trans_eq
    rw [← ENNReal.ofReal_mul hpos.le, show c * Real.sqrt (K*C) = 1 from inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]
  have hu : restrictionNorm s (c • Z) ≤ 1 :=
    (iInf₂_le (f := fun F (_ : Extends F (c • Z)) ↦ globalNorm s F) _ hscaled).trans hunit
  let T (x : Space (h+1)) := ∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ,
    (⟪x,u.val⟫_ℝ-b)^k*a b) ∂(volume : Measure (Space (h+1))).toSphere
  have ha : (c • Z : Target (h+1)) =ᵐ[ballVolume (h+1)] fun x ↦ c*(k.factorial:ℝ)⁻¹ * T x := by
    filter_upwards [hZ,Lp.coeFn_smul c Z] with x hx hy
    rw [hy,Pi.smul_apply,smul_eq_mul,hx,mul_assoc]
  refine ⟨c • Z,(c:ℂ) • F,hscaled,hunit,hu,⟨(c*(k.factorial:ℝ)⁻¹) • Q,?_⟩,ha⟩
  filter_upwards [ha,ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxin
  rw [hx,eval_smul,smul_eq_mul,← hQ x (mem_ball_zero_iff.mp hxin).le]
  rfl

end ShallowSobolev
