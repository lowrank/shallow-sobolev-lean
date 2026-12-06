module

public import ShallowSobolev.AngularMeasure
public import ShallowSobolev.Hyperplanes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! # Averaging over the nodes of one hyperplane

Coordinate reflections turn a character into a product of cosines. The common
half-period translation projects onto the terms of even total degree.
-/

@[expose] public noncomputable section

open MeasureTheory Set UnitAddTorus Finset
open scoped ComplexConjugate

namespace ShallowSobolev

abbrev NodeSymmetry (d : ℕ) := (Fin d → Bool) × Bool

def reflectedPoint {d : ℕ} (g : NodeSymmetry d) (x : UnitAddTorus (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (if g.1 i then -(x i) else x i) + (if g.2 then ((1/2:ℝ):UnitAddCircle) else 0)

theorem reflectedPoint_continuous {d : ℕ} (g : NodeSymmetry d) : Continuous (reflectedPoint g) := by
  apply continuous_pi
  intro i
  cases hg : g.1 i <;> simp only [reflectedPoint,hg,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem reflectedPoint_preserves {d : ℕ} (g : NodeSymmetry d) :
    MeasurePreserving (reflectedPoint g) (torusMeasure d) (torusMeasure d) := by
  apply measurePreserving_pi (fun _ : Fin d ↦ AddCircle.haarAddCircle) (fun _ ↦ AddCircle.haarAddCircle)
    (f := fun i t ↦ (if g.1 i then -t else t) + (if g.2 then ((1/2:ℝ):UnitAddCircle) else 0))
  intro i
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let c : UnitAddCircle := if g.2 then ((1/2:ℝ):UnitAddCircle) else 0
  cases he : g.1 i
  · exact measurePreserving_add_right μ c
  · exact (measurePreserving_add_right μ c).comp (Measure.measurePreserving_neg μ)

def orbitAverage {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : UnitAddTorus (Fin d) → E) (x : UnitAddTorus (Fin d)) : E :=
  ((Fintype.card (NodeSymmetry d) : ℝ)⁻¹) • ∑ g : NodeSymmetry d, U (reflectedPoint g x)

theorem orbitAverage_continuous {d : ℕ} {U : UnitAddTorus (Fin d) → ℝ} (hU : Continuous U) :
    Continuous (orbitAverage U) := by
  unfold orbitAverage
  simp only [smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun g _ ↦ hU.comp (reflectedPoint_continuous g))

theorem orbitAverage_one {d : ℕ} (x : UnitAddTorus (Fin d)) : orbitAverage (fun _ ↦ (1:ℝ)) x = 1 := by
  simp [orbitAverage, smul_eq_mul]
  field_simp

theorem orbitAverage_sub {d : ℕ} (U V : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    orbitAverage (U-V) x = orbitAverage U x - orbitAverage V x := by
  simp [orbitAverage, sum_sub_distrib, mul_sub]

theorem orbitAverage_energy {d : ℕ} {U : UnitAddTorus (Fin d) → ℝ} (hU : Continuous U) :
    (∫ x, (orbitAverage U x)^2 ∂torusMeasure d) ≤ ∫ x, (U x)^2 ∂torusMeasure d := by
  let μ := torusMeasure d
  have : IsProbabilityMeasure μ := by dsimp [μ, torusMeasure]; infer_instance
  let C := (Fintype.card (NodeSymmetry d):ℝ)
  have hC : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos
  have hi (g : NodeSymmetry d) : Integrable (fun x ↦ (U (reflectedPoint g x))^2) μ :=
    (((hU.comp (reflectedPoint_continuous g)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  calc
    _ ≤ ∫ x, C⁻¹ * ∑ g : NodeSymmetry d, (U (reflectedPoint g x))^2 ∂μ := by
      apply integral_mono (((orbitAverage_continuous hU).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((integrable_finsetSum _ (fun g _ ↦ hi g)).const_mul _)
      intro x
      have he := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (NodeSymmetry d))) (f := fun g ↦ U (reflectedPoint g x))
      change (C⁻¹ * _)^2 ≤ C⁻¹ * _
      rw [mul_pow]
      calc
        _ ≤ (C⁻¹)^2 * (C * ∑ g : NodeSymmetry d, U (reflectedPoint g x)^2) :=
          mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = _ := by field_simp
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun g _ ↦ hi g)]
      have he (g : NodeSymmetry d) : (∫ x, (U (reflectedPoint g x))^2 ∂μ) = ∫ x, (U x)^2 ∂μ := by
        have hg := reflectedPoint_preserves g
        have hU' : AEStronglyMeasurable (fun x ↦ U x ^ 2) (μ.map (reflectedPoint g)) := (hU.pow 2).aestronglyMeasurable
        rw [← integral_map hg.aemeasurable hU', show μ.map (reflectedPoint g) = μ from hg.map_eq]
      simp only [he, sum_const, card_univ, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hC.ne' _

def nodeAngles {d : ℕ} (u : Space d) (b : ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ unitAngle (if i.val+1=d then b else u i)

/-- The orbit in the finite average is precisely the list of hyperplane nodes. -/
theorem orbitAverage_zero_of_nodes {d : ℕ} (u : Space d) (b : ℝ) (V : UnitAddTorus (Fin d) → ℝ)
    (hn : ∀ j, V (hyperplaneNodes u b j) = 0) : orbitAverage V (nodeAngles u b) = 0 := by
  let e : Fin (2^(d+1)) ≃ NodeSymmetry d := Fintype.equivOfCardEq (by simp [NodeSymmetry, pow_succ])
  have hc (j : Fin (2^(d+1))) : reflectedPoint (e j) (nodeAngles u b) = hyperplaneNodes u b j := by
    funext i
    dsimp only [hyperplaneNodes, nodeAngles, unitAngle, reflectedPoint]
    cases h : (e j).1 i <;> cases ht : (e j).2 <;> simp [e] at h ht ⊢
  unfold orbitAverage
  rw [sum_eq_zero, smul_zero]
  intro g _
  obtain ⟨j, rfl⟩ := e.surjective g
  rw [hc, hn]

theorem fourier_point_add (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_half (n : ℤ) :
    fourier n ((1/2:ℝ):UnitAddCircle) = (-1:ℂ)^n.natAbs := by
  rw [fourier_coe_apply]
  have he : 2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(((1/2:ℝ):ℂ))/↑(1:ℝ) = n*((Real.pi:ℂ)*Complex.I) := by
    push_cast; ring
  rw [he, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  cases n <;> simp [← inv_pow]

private theorem signed_fourier_sum (n : ℤ) (x : UnitAddCircle) :
    (∑ e : Bool, fourier n (if e then -x else x)) = 2 * ((fourier n x).re:ℂ) := by
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  have hneg : fourier n (-x) = conj (fourier n x) := by simp only [fourier_apply, smul_neg, fourier_neg']
  rw [hneg, add_comm, Complex.add_conj]
  push_cast; rfl

private theorem shifted_character {d : ℕ} (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) (ε : Fin d → Bool) (δ : Bool) :
    mFourier n (reflectedPoint (ε,δ) x) =
      (∏ i, fourier (n i) (if ε i then -(x i) else x i)) *
        (if δ then (-1:ℂ)^(∑ i, (n i).natAbs) else 1) := by
  change (∏ i, fourier (n i) ((if ε i then -(x i) else x i) +
    (if δ then ((1/2:ℝ):UnitAddCircle) else 0))) = _
  simp only [fourier_point_add, Finset.prod_mul_distrib]
  cases δ <;> simp only [Bool.false_eq_true, ite_false, ite_true, fourier_eval_zero, fourier_half, Finset.prod_pow_eq_pow_sum, prod_const_one]

/-- Independent sign changes project a character onto its cosine product.
Translation by a half period keeps exactly the even total degrees. -/
theorem orbitAverage_mFourier {d : ℕ} (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    orbitAverage (mFourier n) x =
      if (∑ i, (n i).natAbs)%2 = 0 then ∏ i, ((fourier (n i) (x i)).re:ℂ) else 0 := by
  let D := ∑ i, (n i).natAbs
  let A (ε : Fin d → Bool) := ∏ i, fourier (n i) (if ε i then -(x i) else x i)
  let P := ∏ i, ((fourier (n i) (x i)).re:ℂ)
  have hsum : (∑ ε : Fin d → Bool, A ε) = (2:ℂ)^d * P := by
    unfold A P
    rw [← Fintype.prod_sum (fun i (e : Bool) ↦ fourier (n i) (if e then -(x i) else x i))]
    simp only [signed_fourier_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have he (ε : Fin d → Bool) :
      (∑ δ : Bool, mFourier n (reflectedPoint (ε,δ) x)) = A ε * (1+(-1:ℂ)^D) := by
    simp only [shifted_character, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      mul_one, A, D]; ring
  unfold orbitAverage
  rw [Fintype.sum_prod_type, show (∑ ε : Fin d → Bool, ∑ δ : Bool, mFourier n (reflectedPoint (ε,δ) x)) =
      (∑ ε : Fin d → Bool, A ε) * (1+(-1:ℂ)^D) by simp only [he, sum_mul], hsum]
  change _ = if D%2=0 then P else 0
  have hd : Fintype.card (NodeSymmetry d) = 2^d*2 := by simp [NodeSymmetry]
  rw [hd, Complex.real_smul]
  push_cast
  rw [neg_one_pow_eq_pow_mod_two D]
  by_cases h : D%2=0
  · simp only [h, ite_true, pow_zero]; field_simp; ring
  · have ho : D%2=1 := by omega
    simp [ho]

/-- The half-period shift in the Radon parameter coordinates has sign
`(-1)^p`. Reflections in the separate coordinates keep positive sign. -/
def signedOrbitAverage {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (p : ℕ)
    (U : UnitAddTorus (Fin d) → E) (x : UnitAddTorus (Fin d)) : E :=
  ((Fintype.card (NodeSymmetry d):ℝ)⁻¹) • ∑ g : NodeSymmetry d,
    (if g.2 then (-1:ℝ)^p else 1) • U (reflectedPoint g x)

theorem signedOrbitAverage_continuous {d p : ℕ} {U : UnitAddTorus (Fin d) → ℝ} (hU : Continuous U) :
    Continuous (signedOrbitAverage p U) := by
  unfold signedOrbitAverage
  simp only [smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ (fun g _ ↦ continuous_const.mul (hU.comp (reflectedPoint_continuous g))))

theorem signedOrbitAverage_energy {d : ℕ} (p : ℕ) {U : UnitAddTorus (Fin d) → ℝ} (hU : Continuous U) :
    (∫ x, (signedOrbitAverage p U x)^2 ∂torusMeasure d) ≤ ∫ x, (U x)^2 ∂torusMeasure d := by
  have : IsProbabilityMeasure (torusMeasure d) := by dsimp [torusMeasure]; infer_instance
  have h (x : UnitAddTorus (Fin d)) : |signedOrbitAverage p U x| ≤ orbitAverage (fun t ↦ |U t|) x := by
    simp only [signedOrbitAverage,orbitAverage,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (NodeSymmetry d))))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun g _ ↦ by cases g.2 <;> simp
  calc
    _ ≤ ∫ x, orbitAverage (fun t ↦ |U t|) x^2 ∂torusMeasure d := by
      apply integral_mono (((signedOrbitAverage_continuous hU).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((orbitAverage_continuous hU.abs).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x; change (signedOrbitAverage p U x)^2 ≤ (orbitAverage (fun t ↦ |U t|) x)^2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ ≤ _ := by simpa only [sq_abs] using orbitAverage_energy hU.abs

theorem signedOrbitAverage_zero_of_nodes {d : ℕ} (p : ℕ) (u : Space d) (b : ℝ) (V : UnitAddTorus (Fin d) → ℝ)
    (hn : ∀ j, V (hyperplaneNodes u b j)=0) : signedOrbitAverage p V (nodeAngles u b)=0 := by
  let e : Fin (2^(d+1)) ≃ NodeSymmetry d := Fintype.equivOfCardEq (by simp [NodeSymmetry,pow_succ])
  have hc (j : Fin (2^(d+1))) : reflectedPoint (e j) (nodeAngles u b) = hyperplaneNodes u b j := by
    funext i
    dsimp only [hyperplaneNodes,nodeAngles,unitAngle,reflectedPoint]
    cases h : (e j).1 i <;> cases ht : (e j).2 <;> simp [e] at h ht ⊢
  unfold signedOrbitAverage
  rw [sum_eq_zero,smul_zero]
  intro g _
  obtain ⟨j,rfl⟩ := e.surjective g
  rw [hc,hn,smul_zero]

theorem signedOrbitAverage_mFourier {d : ℕ} (p : ℕ) (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    signedOrbitAverage p (mFourier n) x =
      if (∑ i, (n i).natAbs)%2=p%2 then ∏ i, ((fourier (n i) (x i)).re:ℂ) else 0 := by
  let D := ∑ i, (n i).natAbs
  let A (ε : Fin d → Bool) := ∏ i, fourier (n i) (if ε i then -(x i) else x i)
  let P := ∏ i, ((fourier (n i) (x i)).re:ℂ)
  have hsum : (∑ ε : Fin d → Bool, A ε) = (2:ℂ)^d * P := by
    unfold A P
    rw [← Fintype.prod_sum (fun i (e : Bool) ↦ fourier (n i) (if e then -(x i) else x i))]
    simp only [signed_fourier_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have he (ε : Fin d → Bool) :
      (∑ t : Bool, (if t then (-1:ℝ)^p else 1) • mFourier n (reflectedPoint (ε,t) x)) = A ε*(1+(-1:ℂ)^(D+p)) := by
    simp only [shifted_character,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
      Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,A,D,pow_add]; ring
  unfold signedOrbitAverage
  rw [Fintype.sum_prod_type,show (∑ ε : Fin d → Bool, ∑ t : Bool,
      (if t then (-1:ℝ)^p else 1) • mFourier n (reflectedPoint (ε,t) x)) =
      (∑ ε : Fin d → Bool, A ε)*(1+(-1:ℂ)^(D+p)) by simp only [he,sum_mul],hsum]
  change _ = if D%2=p%2 then P else 0
  rw [show Fintype.card (NodeSymmetry d)=2^d*2 by simp [NodeSymmetry],Complex.real_smul]
  push_cast
  rw [neg_one_pow_eq_pow_mod_two (D+p)]
  by_cases h : D%2=p%2
  · simp only [h,ite_true,show (D+p)%2=0 by omega,pow_zero]; field_simp; ring
  · simp [h,show (D+p)%2=1 by omega]

/-- The real part of any finite Fourier sum after the signed projection. -/
theorem signedOrbitAverage_expansion {d : ℕ} {ι : Type*} (I : Finset ι) (p : ℕ) (n : ι → Fin d → ℤ)
    (c : ι → ℂ) (x : UnitAddTorus (Fin d)) :
    signedOrbitAverage p (fun y ↦ (∑ j ∈ I, c j*mFourier (n j) y).re) x =
      ∑ j ∈ I, (if (∑ i, (n j i).natAbs)%2=p%2 then (c j).re else 0)*
        ∏ i, (fourier (n j i) (x i)).re := by
  classical
  have H : signedOrbitAverage p (fun y ↦ ∑ j ∈ I, c j*mFourier (n j) y) x =
      ∑ j ∈ I, c j*signedOrbitAverage p (mFourier (n j)) x := by
    unfold signedOrbitAverage
    simp only [Complex.real_smul,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl
    intro g _; ring
  have Hre : (signedOrbitAverage p (fun y ↦ ∑ j ∈ I, c j*mFourier (n j) y) x).re =
      signedOrbitAverage p (fun y ↦ (∑ j ∈ I, c j*mFourier (n j) y).re) x := by
    simp only [signedOrbitAverage,Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul,Complex.re_sum]
  rw [← Hre,H,Complex.re_sum]
  apply sum_congr rfl; intro j _
  rw [signedOrbitAverage_mFourier]
  split <;> simp [← Complex.ofReal_prod]

/-- In arccos coordinates the real component of the torus character is the
Chebyshev polynomial of its absolute degree, including negative indices. -/
theorem fourier_unitAngle_real (n : ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    (fourier n (unitAngle x)).re = (Polynomial.Chebyshev.T ℝ (n.natAbs:ℤ)).eval x := by
  unfold unitAngle
  rw [fourier_coe_apply]
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(((Real.arccos x/(2*Real.pi):ℝ):ℂ))/↑(1:ℝ) =
      (((n:ℝ)*Real.arccos x : ℝ):ℂ)*Complex.I := by push_cast; field_simp
  rw [he, Complex.exp_ofReal_mul_I_re]
  have hh := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (n.natAbs:ℤ)
  rw [Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at hh
  rw [hh]
  cases n with
  | ofNat j => simp
  | negSucc j =>
    simp only [Int.cast_negSucc, Int.natAbs_negSucc, Int.cast_natCast, neg_mul, Real.cos_neg]

end ShallowSobolev
