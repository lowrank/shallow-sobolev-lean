module

public import ShallowSobolev.FourierSlice
public import ShallowSobolev.Endpoint
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Polynomial targets from an offset density

Integrating a polynomial offset against a truncated power gives a polynomial
in the ridge coordinate on the ball. Averaging its homogeneous terms over the
sphere eliminates odd powers and leaves a polynomial in the squared radius.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Metric Set
open scoped Real InnerProductSpace Pointwise

namespace ShallowSobolev

/-- An orthogonal change of normal on the unit sphere. -/
def sphereRotation {h : ℕ} (e : Space (h+1) ≃ₗᵢ[ℝ] Space (h+1)) (u : UnitNormal h) : UnitNormal h :=
  ⟨e u.val, mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩

theorem sphereRotation_preserves {h : ℕ} (e : Space (h+1) ≃ₗᵢ[ℝ] Space (h+1)) :
    MeasurePreserving (sphereRotation e) (volume : Measure (Space (h+1))).toSphere
      (volume : Measure (Space (h+1))).toSphere := by
  let f := sphereRotation e
  have hf : Continuous f := (e.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hf.measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hf.measurable hS, Measure.toSphere_apply' _ (hf.measurable hS), Measure.toSphere_apply' _ hS]
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (f ⁻¹' S)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S)) := by
    ext x
    constructor
    · rintro ⟨t,ht,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨t,ht,e u.val,⟨f u,hu,rfl⟩,(e.map_smul t u.val).symm⟩
    · rintro ⟨t,ht,_,⟨u,hu,rfl⟩,he⟩
      let v := sphereRotation e.symm u
      have hv : f v = u := Subtype.ext (e.apply_symm_apply _)
      refine ⟨t,ht,v.val,⟨v,show f v ∈ S from hv.symm ▸ hu,rfl⟩,e.injective ?_⟩
      rw [e.map_smul]
      simpa only [v,sphereRotation,e.apply_symm_apply] using he
  rw [he]
  congr 1
  let T := Ioo (0:ℝ) 1 • (Subtype.val '' S)
  exact (e.toMeasurableEquiv.measurableEmbedding.map_apply (μ := volume) T).symm.trans (congrArg (fun m : Measure _ ↦ m T) e.measurePreserving.map_eq)

private theorem sphere_ridge_integral (h : ℕ) (K : ℝ → ℝ) (hK : Continuous K) (x : Space (h+1)) :
    (∫ u : UnitNormal h, K ⟪x,u.val⟫_ℝ ∂(volume : Measure (Space (h+1))).toSphere) =
      ∫ u : UnitNormal h, K (‖x‖ * ⟪referenceNormal h,u.val⟫_ℝ) ∂(volume : Measure (Space (h+1))).toSphere := by
  by_cases hx : x = 0
  · simp [hx]
  have hx₀ := norm_pos_iff.mpr hx
  let v : UnitNormal h := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by simp [norm_smul,hx₀.ne'])⟩
  let e := normalFrame v
  have he : x = ‖x‖ • e (referenceNormal h) := by rw [normalFrame_normal]; simp [v,smul_smul,hx₀.ne']
  let μ := (volume : Measure (Space (h+1))).toSphere
  let F (u : UnitNormal h) := K ⟪x,u.val⟫_ℝ
  have hF : Continuous F := hK.comp (continuous_const.inner continuous_subtype_val)
  have hh := (integral_map (sphereRotation_preserves e).aemeasurable (hF.aestronglyMeasurable (μ := μ.map (sphereRotation e))))
  rw [(sphereRotation_preserves e).map_eq] at hh
  change (∫ u, F u ∂μ) = _
  rw [hh]
  apply integral_congr_ae
  refine .of_forall fun u ↦ ?_
  change K ⟪x,e u.val⟫_ℝ = _
  conv_lhs => rw [he,real_inner_smul_left,e.inner_map_map]

private def angularMoment (h j : ℕ) : ℝ :=
  ∫ u : UnitNormal h, ⟪referenceNormal h,u.val⟫_ℝ^j ∂(volume : Measure (Space (h+1))).toSphere

private theorem sphere_power_integral (h j : ℕ) (x : Space (h+1)) :
    (∫ u : UnitNormal h, ⟪x,u.val⟫_ℝ^j ∂(volume : Measure (Space (h+1))).toSphere) = ‖x‖^j * angularMoment h j := by
  rw [sphere_ridge_integral h (fun b : ℝ ↦ b^j) (by fun_prop)]
  simp only [mul_pow,integral_const_mul,angularMoment]

private theorem angularMoment_odd (h j : ℕ) (hj : Odd j) : angularMoment h j = 0 := by
  have he := sphere_power_integral h j (-referenceNormal h)
  simp only [inner_neg_left,hj.neg_pow,integral_neg,norm_neg,referenceNormal_norm,one_pow,one_mul] at he
  change -angularMoment h j = angularMoment h j at he
  linarith

/-- The spherical average of any univariate ridge polynomial is radial, with
one representing polynomial valid for all x. -/
theorem sphere_polynomial (h : ℕ) (P : ℝ[X]) : ∃ Q : ℝ[X], ∀ x : Space (h+1),
    (∫ u : UnitNormal h, P.eval ⟪x,u.val⟫_ℝ ∂(volume : Measure (Space (h+1))).toSphere) = Q.eval (‖x‖^2) := by
  induction P using Polynomial.induction_on' with
  | add P T hP hT =>
    obtain ⟨Q,hQ⟩ := hP
    obtain ⟨S,hS⟩ := hT
    refine ⟨Q+S, fun x ↦ ?_⟩
    have hi (P : ℝ[X]) : Integrable (fun u : UnitNormal h ↦ P.eval ⟪x,u.val⟫_ℝ)
        (volume : Measure (Space (h+1))).toSphere :=
      (P.continuous.comp (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [eval_add,integral_add (hi P) (hi T),hQ,hS]
  | monomial j c =>
    rcases Nat.even_or_odd j with ⟨l,hl⟩|hj
    · refine ⟨monomial l (c*angularMoment h j), fun x ↦ ?_⟩
      simp only [eval_monomial,integral_const_mul,sphere_power_integral]
      rw [← pow_mul,show 2*l=j by omega]; ring
    · refine ⟨0, fun x ↦ ?_⟩
      simp [eval_monomial,integral_const_mul,sphere_power_integral,angularMoment_odd h j hj]

private theorem integral_polynomial (P : ℝ[X]) : ∃ Q : ℝ[X], ∀ t : ℝ,
    (∫ b in (-1:ℝ)..t, P.eval b) = Q.eval t := by
  induction P using Polynomial.induction_on' with
  | add P T hP hT =>
    obtain ⟨Q,hQ⟩ := hP
    obtain ⟨S,hS⟩ := hT
    refine ⟨Q+S, fun t ↦ ?_⟩
    simp only [eval_add, intervalIntegral.integral_add (P.continuous.intervalIntegrable ..) (T.continuous.intervalIntegrable ..), hQ,hS]
  | monomial j c =>
    refine ⟨C (c/(j+1)) * (X^(j+1)-C ((-1:ℝ)^(j+1))), fun t ↦ ?_⟩
    simp only [eval_monomial,intervalIntegral.integral_const_mul,integral_pow,eval_mul,eval_C,eval_sub,eval_pow,eval_X]
    ring

private theorem truncated_polynomial (k : ℕ) (P : ℝ[X]) : ∃ Q : ℝ[X], ∀ t : ℝ,
    (∫ b in (-1:ℝ)..t, (t-b)^k * P.eval b) = Q.eval t := by
  induction k generalizing P with
  | zero => simpa using integral_polynomial P
  | succ k ih =>
    obtain ⟨Q,hQ⟩ := ih P
    obtain ⟨S,hS⟩ := ih (X*P)
    refine ⟨X*Q-S,fun t ↦ ?_⟩
    have he (b : ℝ) : (t-b)^(k+1)*P.eval b = t*((t-b)^k*P.eval b)-(t-b)^k*(X*P).eval b := by simp; ring
    have hi (A : ℝ[X]) : IntervalIntegrable (fun b ↦ (t-b)^k*A.eval b) volume (-1) t :=
      Continuous.intervalIntegrable (by fun_prop) ..
    simp only [he]
    rw [intervalIntegral.integral_sub ((hi P).const_mul _) (hi (X*P)), intervalIntegral.integral_const_mul,hQ,hS,eval_sub,eval_mul,eval_X]

/-- For an offset density polynomial on the unit interval, synthesis inside
the ball is a single polynomial in the squared radius. -/
theorem radial_polynomial_synthesis (h k : ℕ) (a : ℝ → ℝ) {P : ℝ[X]}
    (ha : ∀ b, |b| ≤ 1 → a b = P.eval b) :
    ∃ Q : ℝ[X], ∀ x : Space (h+1), ‖x‖ ≤ 1 →
      (∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ, (⟪x,u.val⟫_ℝ-b)^k*a b)
        ∂(volume : Measure (Space (h+1))).toSphere) = Q.eval (‖x‖^2) := by
  obtain ⟨R,hR⟩ := truncated_polynomial k P
  obtain ⟨Q,hQ⟩ := sphere_polynomial h R
  refine ⟨Q, fun x hx ↦ (integral_congr_ae (.of_forall fun u ↦ ?_)).trans (hQ x)⟩
  let t := ⟪x,u.val⟫_ℝ
  have hb : |t| ≤ 1 := (abs_real_inner_le_norm x u.val).trans (by rwa [mem_sphere_zero_iff_norm.mp u.property,mul_one])
  rw [← hR]
  apply intervalIntegral.integral_congr
  intro b h
  rw [Set.uIcc_of_le (abs_le.mp hb).1] at h
  dsimp only
  rw [ha b (abs_le.mpr ⟨h.1,h.2.trans (abs_le.mp hb).2⟩)]

end ShallowSobolev
