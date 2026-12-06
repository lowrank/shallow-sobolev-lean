module

public import ShallowSobolev.NodePolynomial
public import ShallowSobolev.PeriodicExtension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Uniform bounds for the polynomial imposing the heavy-cell constraints

Each differentiated character vector has Euclidean norm at most the square
root of its length times the corresponding frequency power. Orthogonal
projection is a contraction, so the rank and the number of nodes disappear
from the derivative estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus
open scoped InnerProductSpace Real ContDiff

namespace ShallowSobolev

private abbrev Vect (M : ℕ) := EuclideanSpace ℂ (Fin M)

theorem nodePolynomial_projection {d M N : ℕ} (f : Fin M → Fin d → ℤ) (y : Fin N → UnitAddTorus (Fin d))
    (x : UnitAddTorus (Fin d)) :
    nodePolynomial f y x = ‖(nodeSpan f y)ᗮ.orthogonalProjectionOnto (charVector f x)‖^2 / M := by
  let W := (nodeSpan f y)ᗮ
  let b := stdOrthonormalBasis ℂ W
  have he := b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (charVector f x))
  simpa only [nodePolynomial,synthesis_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,W,b] using
    congrArg (fun a : ℝ ↦ a/M) he

theorem nodePolynomial_power_deficit {d M N : ℕ} (f : Fin M → Fin d → ℤ) (hf : Function.Injective f)
    (y : Fin N → UnitAddTorus (Fin d)) (hM : 0<M) (R : ℕ) :
    (∫ x, 1-nodePolynomial f y x^R ∂torusMeasure d) ≤ R*((N:ℝ)/M) := by
  let μ := torusMeasure d
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let P := nodePolynomial f y
  have hP : Continuous P := nodePolynomial_continuous ..
  have H (x : UnitAddTorus (Fin d)) : 1-P x^R ≤ (R:ℝ)*(1-P x) := by
    have h := nodePolynomial_bounds f y hM x
    change 0≤P x ∧ P x≤1 at h
    induction R with
    | zero => simp
    | succ R ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (pow_le_one₀ h.1 h.2 (n := R)))]
  calc
    _ ≤ ∫ x, (R:ℝ)*(1-P x) ∂μ := integral_mono
      ((continuous_const.sub (hP.pow R)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (continuous_const.sub hP)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) H
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (nodePolynomial_deficit f hf y hM) (Nat.cast_nonneg _)

private def phaseVector {d M : ℕ} (a : Fin M → Space d) (x : Space d) : Vect M :=
  WithLp.toLp 2 fun i ↦ charFun (Measure.dirac (a i)) x

private theorem phaseVector_smooth {d M : ℕ} (a : Fin M → Space d) : ContDiff ℝ ∞ (phaseVector a) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact contDiff_charFun' (fun _ ↦ memLp_dirac (by simp))

private theorem phaseVector_derivative {d M : ℕ} (a : Fin M → Space d) {Q : ℝ} (hQ : 0≤Q)
    (ha : ∀ i, ‖a i‖≤Q) (b : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ b (phaseVector a) x‖ ≤ Real.sqrt M*Q^b := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro t
  let T := ∏ j : Fin b, ‖t j‖
  let W := iteratedFDeriv ℝ b (phaseVector a) x t
  have he (i : Fin M) : ‖W i‖≤Q^b*T := by
    let L : Vect M →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin M ↦ ℂ) i
    have H := L.iteratedFDeriv_comp_left (x := x) (phaseVector_smooth a).contDiffAt (i := b) (by simp)
    have HH := congrArg (fun g : ContinuousMultilinearMap ℝ (fun _ : Fin b ↦ Space d) ℂ ↦ g t) H
    change iteratedFDeriv ℝ b (charFun (Measure.dirac (a i))) x t = W i at HH
    rw [← HH,iteratedFDeriv_charFun (memLp_dirac (by simp))]
    simp only [integral_dirac,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_exp_ofReal_mul_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
    calc
      _ ≤ ∏ j : Fin b, Q*‖t j‖ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        (abs_real_inner_le_norm (a i) (t j)).trans (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))
      _ = _ := by simp [T,prod_mul_distrib]
  have hw : ‖W‖^2 ≤ (M:ℝ)*(Q^b*T)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have ht := sum_le_sum (s := (univ : Finset (Fin M))) (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (he i) 2)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ht
  have hT : 0≤T := prod_nonneg fun _ _ ↦ norm_nonneg _
  have h' : ‖W‖^2 ≤ (Real.sqrt M*Q^b*T)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; convert hw using 1; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤Real.sqrt M*Q^b*T)).mp h'

private theorem normalized_projection_derivative {d M : ℕ} (a : Fin M → Space d)
    (W : Submodule ℂ (Vect M)) {Q : ℝ} (hQ : 0≤Q) (ha : ∀ i, ‖a i‖≤Q) (hM : 0<M)
    (b : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ b (fun y ↦ ‖W.orthogonalProjectionOnto (phaseVector a y)‖^2/(M:ℝ)) x‖ ≤ (2*Q)^b := by
  let P := W.orthogonalProjectionOnto.restrictScalars ℝ
  let f := P ∘ phaseVector a
  have hP : ‖P‖≤1 := W.orthogonalProjectionOnto_norm_le
  have hf : ContDiff ℝ ∞ f := P.contDiff.comp (phaseVector_smooth a)
  have hdiff (j : ℕ) : ‖iteratedFDeriv ℝ j f x‖≤Real.sqrt M*Q^j :=
    (P.norm_iteratedFDeriv_comp_left (phaseVector_smooth a).contDiffAt (by simp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans (phaseVector_derivative a hQ ha j x))
  let : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  let B : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  let g (y : Space d) := B (f y) (f y)
  have hg : ContDiff ℝ ∞ g := hf.inner ℝ hf
  have hg' := B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hf x (n := b) (by simp) (norm_innerSL_le ℝ)
  have he : (fun y ↦ ‖W.orthogonalProjectionOnto (phaseVector a y)‖^2/(M:ℝ)) =
      fun y ↦ (M:ℝ)⁻¹ • g y := by
    funext y
    change ‖f y‖^2/(M:ℝ)=(M:ℝ)⁻¹ * ⟪f y,f y⟫_ℝ
    rw [real_inner_self_eq_norm_sq,div_eq_inv_mul]
  rw [he,iteratedFDeriv_const_smul_apply' (hg.of_le (by simp)).contDiffAt,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum : ‖iteratedFDeriv ℝ b g x‖≤(M:ℝ)*(2*Q)^b := by
    apply hg'.trans
    calc
      _ ≤ ∑ j ∈ range (b+1), (b.choose j:ℝ)*(Real.sqrt M*Q^j)*(Real.sqrt M*Q^(b-j)) := by
        apply sum_le_sum; intro j _; gcongr <;> apply hdiff
      _ = ∑ j ∈ range (b+1), (M:ℝ)*Q^b*b.choose j := by
        apply sum_congr rfl; intro j hj
        have hpow : Q^j*Q^(b-j)=Q^b := by rw [← pow_add]; congr 1; have := mem_range.mp hj; omega
        calc
          _ = (Real.sqrt M)^2*(Q^j*Q^(b-j))*b.choose j := by ring
          _ = _ := by rw [hpow,Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = _ := by rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose]; push_cast; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel_left₀ (by exact_mod_cast hM.ne') _)

private theorem charVector_chart {d M : ℕ} (f : Fin M → Fin d → ℤ) (z : Space d) :
    charVector f (toTorus 1 z)=phaseVector (fun i ↦ (2*Real.pi) • latticePoint 1 (f i)) z := by
  ext i
  change mFourier (f i) (toTorus 1 z)=charFun (Measure.dirac ((2*Real.pi) • latticePoint 1 (f i))) z
  rw [mFourier_toTorus,charFun_dirac,spatialWave]
  simp only [real_inner_smul_left,real_inner_comm z (latticePoint 1 (f i))]

theorem nodePolynomial_chart_smooth {d M N : ℕ} (f : Fin M → Fin d → ℤ) (y : Fin N → UnitAddTorus (Fin d)) :
    ContDiff ℝ ∞ (fun x ↦ nodePolynomial f y (toTorus 1 x)) := by
  simp_rw [nodePolynomial_projection,charVector_chart]
  let P := (nodeSpan f y)ᗮ.orthogonalProjectionOnto.restrictScalars ℝ
  exact ((P.contDiff.comp (phaseVector_smooth _)).norm_sq ℂ).div_const _

/-- Bernstein's bound for every derivative of the projected node polynomial.
The constant is independent of the number and configuration of the nodes. -/
theorem nodePolynomial_bernstein {d M N : ℕ} (f : Fin M → Fin d → ℤ)
    (y : Fin N → UnitAddTorus (Fin d)) {Q : ℝ} (hQ : 0≤Q) (hf : ∀ i, 2*Real.pi*‖latticePoint 1 (f i)‖≤Q)
    (hM : 0<M) (b : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ b (fun x ↦ nodePolynomial f y (toTorus 1 x)) x‖ ≤ (2*Q)^b := by
  let a (i : Fin M) := (2*Real.pi) • latticePoint 1 (f i)
  simp_rw [nodePolynomial_projection,charVector_chart]
  exact normalized_projection_derivative a _ hQ (fun i ↦ by simpa [a,norm_smul,Real.norm_eq_abs,abs_of_pos Real.pi_pos] using hf i) hM b x

private def jetConstant : ℕ → ℕ → ℝ
  | 0, _ => 1
  | R+1,b => ∑ j ∈ range (b+1), (b.choose j:ℝ)*jetConstant R j

private theorem jetConstant_nonneg (R b : ℕ) : 0≤jetConstant R b := by
  induction R generalizing b with
  | zero => exact zero_le_one
  | succ R ih => exact sum_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (ih j))

private theorem power_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R b : ℕ) {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (x : E) {Q δ : ℝ}
    (hQ : 0≤Q) (hδ : 0≤δ) (hδ' : δ≤1) (hx : |F x|≤δ)
    (h : ∀ j, ‖iteratedFDeriv ℝ j F x‖≤Q^j) :
    ‖iteratedFDeriv ℝ b (fun y ↦ F y^R) x‖ ≤ jetConstant R b*Q^b*δ^(R-b) := by
  induction R generalizing b with
  | zero =>
    cases b with
    | zero => simp [jetConstant,norm_iteratedFDeriv_zero]
    | succ b => simp only [pow_zero,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,jetConstant,
                  one_mul,Nat.zero_sub,mul_one]; positivity
  | succ R ih =>
    have hf (j : ℕ) : ‖iteratedFDeriv ℝ j F x‖≤Q^j*δ^(1-j) := by
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,Nat.sub_zero,pow_one,one_mul,Real.norm_eq_abs] using hx
      | succ j => simpa using h (j+1)
    simp only [pow_succ (F _)]
    apply (norm_iteratedFDeriv_mul_le (hF.pow R) hF (x := x) (n := b) (by simp)).trans
    rw [jetConstant,Finset.sum_mul,Finset.sum_mul]
    apply sum_le_sum; intro j hj
    have hjb := mem_range.mp hj
    have hδpow : δ^((R-j)+(1-(b-j))) ≤ δ^(R+1-b) := pow_le_pow_of_le_one hδ hδ' (by omega)
    have hpow : Q^j*Q^(b-j)=Q^b := by rw [← pow_add]; congr 1; omega
    calc
      _ ≤ (b.choose j:ℝ)*(jetConstant R j*Q^j*δ^(R-j))*(Q^(b-j)*δ^(1-(b-j))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)) (hf _) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (jetConstant_nonneg ..) (pow_nonneg hQ _)) (pow_nonneg hδ _)))
      _ = (b.choose j:ℝ)*jetConstant R j*(Q^j*Q^(b-j))*(δ^((R-j)+(1-(b-j)))) := by rw [pow_add]; ring
      _ ≤ _ := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hδpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (jetConstant_nonneg ..)) (pow_nonneg hQ _))

/-- On a heavy cell the power of the node polynomial loses one order of
flatness per derivative. Taking δ = 1 also bounds every light-cell derivative. -/
theorem nodePolynomial_power_flatness (R b : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {d M N : ℕ} (f : Fin M → Fin d → ℤ) (y : Fin N → UnitAddTorus (Fin d))
      (Q : ℝ), 0≤Q → (∀ i, 2*Real.pi*‖latticePoint 1 (f i)‖≤Q) → 0<M →
      ∀ (x : Space d) (δ : ℝ), 0≤δ → δ≤1 →
      (δ=1 ∨ ∃ (j : Fin N) (w : Space d), toTorus 1 w=y j ∧ 2*Q*‖x-w‖≤δ) →
      ‖iteratedFDeriv ℝ b (fun z ↦ nodePolynomial f y (toTorus 1 z)^R) x‖≤C*(2*Q)^b*δ^(R-b) := by
  refine ⟨jetConstant R b,jetConstant_nonneg ..,?_⟩
  intro d M N f y Q hQ hf hM x δ hδ hδ' hn
  let F (z : Space d) := nodePolynomial f y (toTorus 1 z)
  have hF : ContDiff ℝ ∞ F := nodePolynomial_chart_smooth f y
  have hb (z : Space d) (j : ℕ) : ‖iteratedFDeriv ℝ j F z‖≤(2*Q)^j := nodePolynomial_bernstein f y hQ hf hM j z
  apply power_jet R b hF x (mul_nonneg (by norm_num) hQ) hδ hδ' _ (hb x)
  obtain rfl|⟨j,w,hw,hd⟩ := hn
  · have ha := nodePolynomial_bounds f y hM (toTorus 1 x)
    rw [abs_of_nonneg ha.1]; exact ha.2
  · have hdiff (w : Space d) : ‖fderiv ℝ F w‖≤2*Q := by
      simpa only [norm_iteratedFDeriv_one,pow_one] using hb w 1
    have H := (convex_univ (𝕜 := ℝ) (E := Space d)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hF.differentiable (by simp) w) (fun w _ ↦ hdiff w) (Set.mem_univ w) (Set.mem_univ x)
    have hw' : F w=0 := by dsimp only [F]; rw [hw,nodePolynomial_vanishes]
    simpa only [hw',sub_zero,Real.norm_eq_abs] using H.trans hd

end ShallowSobolev
