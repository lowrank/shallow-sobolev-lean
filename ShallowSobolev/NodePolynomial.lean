module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # A trigonometric polynomial vanishing at prescribed nodes

This is the finite-rank estimate used in both Fourier lower bounds in Section 3. We
identify the angular torus with a product of copies of `ℝ / ℤ` and use probability Haar
measure. A change of units in the angular coordinates takes this to the note's torus.
-/

@[expose] public noncomputable section

open MeasureTheory UnitAddTorus Finset Module
open scoped ComplexConjugate InnerProductSpace

namespace ShallowSobolev

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d M N : ℕ}
local notation "Torus" => (fun d : ℕ ↦ UnitAddTorus (Fin d))
local notation "V" => (fun M : ℕ ↦ EuclideanSpace ℂ (Fin M))

/-- Probability Haar measure on the angular torus. -/
def torusMeasure (d : ℕ) : Measure (Torus d) :=
  Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle)

def charVector (freq : Fin M → Fin d → ℤ) (x : Torus d) : V M :=
  WithLp.toLp 2 (fun j ↦ mFourier (freq j) x)

def synthesis (freq : Fin M → Fin d → ℤ) (w : V M) : C(Torus d, ℂ) :=
  ∑ j, conj (w j) • mFourier (freq j)

theorem synthesis_apply (freq : Fin M → Fin d → ℤ) (w : V M) (x : Torus d) :
    synthesis freq w x = ⟪w, charVector freq x⟫_ℂ := by
  simp [synthesis, charVector, ContinuousMap.sum_apply, PiLp.inner_apply, mul_comm]

private theorem charVector_norm_sq (freq : Fin M → Fin d → ℤ) (x : Torus d) :
    ‖charVector freq x‖ ^ 2 = M := by
  simp [charVector, PiLp.norm_sq_eq_of_L2, mFourier, fourier_apply, norm_prod]

private theorem synthesis_integral (freq : Fin M → Fin d → ℤ) (hinj : Function.Injective freq)
    (w : V M) : (∫ x, ‖synthesis freq w x‖ ^ 2) = ‖w‖ ^ 2 := by
  classical
  let f := synthesis freq w
  have hon := (orthonormal_mFourier (d := Fin d)).comp freq hinj
  have hsum := hon.inner_sum (fun j ↦ conj (w j)) (fun j ↦ conj (w j)) univ
  have hLp : ContinuousMap.toLp 2 volume ℂ f = ∑ j, conj (w j) • mFourierLp 2 (freq j) := by
    simp [f, synthesis, map_sum, mFourierLp]
  apply Complex.ofReal_injective
  calc
    _ = ∫ x, f x * conj (f x) := by
      change ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) = _
      rw [← integral_complex_ofReal (f := fun x ↦ ‖f x‖ ^ 2)]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [Complex.mul_conj, Complex.sq_norm, f]
    _ = ⟪ContinuousMap.toLp 2 volume ℂ f, ContinuousMap.toLp 2 volume ℂ f⟫_ℂ :=
      (ContinuousMap.inner_toLp volume f f).symm
    _ = ∑ j, (w j) * conj (w j) := by rw [hLp]; simpa using hsum
    _ = _ := by simp [PiLp.norm_sq_eq_of_L2, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sum]

def nodeSpan (freq : Fin M → Fin d → ℤ) (nodes : Fin N → Torus d) : Submodule ℂ (V M) :=
  Submodule.span ℂ (Set.range fun i ↦ charVector freq (nodes i))

/-- The sum of squares of Fourier polynomials from an orthonormal basis perpendicular
to the node evaluations. Its frequencies are differences of members of `freq`. -/
def nodePolynomial (freq : Fin M → Fin d → ℤ) (nodes : Fin N → UnitAddTorus (Fin d))
    (x : UnitAddTorus (Fin d)) : ℝ :=
  let W := (nodeSpan freq nodes)ᗮ
  let b := stdOrthonormalBasis ℂ W
  (∑ j, ‖synthesis freq (b j : V M) x‖ ^ 2) / M

theorem nodePolynomial_continuous (freq : Fin M → Fin d → ℤ) (nodes : Fin N → Torus d) :
    Continuous (nodePolynomial freq nodes) := by
  unfold nodePolynomial
  fun_prop

theorem nodePolynomial_bounds (freq : Fin M → Fin d → ℤ) (nodes : Fin N → Torus d)
    (hM : 0 < M) (x : Torus d) :
    0 ≤ nodePolynomial freq nodes x ∧ nodePolynomial freq nodes x ≤ 1 := by
  let W := (nodeSpan freq nodes)ᗮ
  let b := stdOrthonormalBasis ℂ W
  have horth := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  change Orthonormal ℂ (fun j ↦ (b j : V M)) at horth
  constructor
  · unfold nodePolynomial
    positivity
  · rw [nodePolynomial, div_le_one (by exact_mod_cast hM)]
    change (∑ j, ‖synthesis freq (b j : V M) x‖ ^ 2) ≤ M
    simpa only [synthesis_apply, charVector_norm_sq] using
      horth.sum_inner_products_le (s := univ) (charVector freq x)

theorem nodePolynomial_vanishes (freq : Fin M → Fin d → ℤ) (nodes : Fin N → Torus d) (i : Fin N) :
    nodePolynomial freq nodes (nodes i) = 0 := by
  let S := nodeSpan freq nodes
  have hmem : charVector freq (nodes i) ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hz (w : Sᗮ) : synthesis freq (w : V M) (nodes i) = 0 :=
    (synthesis_apply ..).trans (Submodule.inner_left_of_mem_orthogonal hmem w.property)
  simp only [nodePolynomial, hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, zero_div]

theorem nodePolynomial_deficit (freq : Fin M → Fin d → ℤ) (hinj : Function.Injective freq)
    (nodes : Fin N → Torus d) (hM : 0 < M) :
    (∫ x, 1 - nodePolynomial freq nodes x ∂torusMeasure d) ≤ (N : ℝ) / M := by
  classical
  change (∫ x, 1 - nodePolynomial freq nodes x) ≤ _
  let S := nodeSpan freq nodes
  let b := stdOrthonormalBasis ℂ Sᗮ
  have hc := nodePolynomial_continuous freq nodes
  have hi (j) : Integrable (fun x ↦ ‖synthesis freq (b j : V M) x‖ ^ 2) :=
    ((synthesis freq (b j : V M)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ x, nodePolynomial freq nodes x) = (finrank ℂ Sᗮ : ℝ) / M := by
    unfold nodePolynomial
    rw [integral_div, integral_finsetSum _ (fun j _ ↦ hi j)]
    have hunit (j) : ‖(b j : V M)‖ = 1 := b.orthonormal.1 j
    simp only [synthesis_integral freq hinj, hunit, one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdim := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at hdim
  have hcard : finrank ℂ S ≤ N := by
    let v : Fin N → V M := fun i ↦ charVector freq (nodes i)
    change (Set.range v).finrank ℂ ≤ N
    apply (finrank_span_le_card _).trans
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans_eq (by simp)
  rw [integral_sub (integrable_const _) (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, one_smul, hmass]
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  field_simp
  have he : (finrank ℂ S : ℝ) + finrank ℂ Sᗮ = M := by exact_mod_cast hdim
  have hle : (finrank ℂ S : ℝ) ≤ N := by exact_mod_cast hcard
  linarith

/-- The squared Fourier mass lost on imposing all node conditions. -/
theorem nodePolynomial_squared_deficit (freq : Fin M → Fin d → ℤ)
    (hinj : Function.Injective freq) (nodes : Fin N → Torus d) (hM : 0 < M) :
    (∫ x, (1 - nodePolynomial freq nodes x) ^ 2 ∂torusMeasure d) ≤ (N : ℝ) / M := by
  have hc : Continuous (fun x ↦ 1 - nodePolynomial freq nodes x) :=
    continuous_const.sub (nodePolynomial_continuous freq nodes)
  apply le_trans _ (nodePolynomial_deficit freq hinj nodes hM)
  change (∫ x, (1 - nodePolynomial freq nodes x) ^ 2) ≤ ∫ x, 1 - nodePolynomial freq nodes x
  apply integral_mono
    ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  change (1 - nodePolynomial freq nodes x) ^ 2 ≤ 1 - nodePolynomial freq nodes x
  obtain ⟨h₀, h₁⟩ := nodePolynomial_bounds freq nodes hM x
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

private theorem synthesis_square (freq : Fin M → Fin d → ℤ) (w : V M) (x : Torus d) :
    (↑(‖synthesis freq w x‖ ^ 2) : ℂ) =
      ∑ i, ∑ j, (conj (w i) * w j) * mFourier (freq i - freq j) x := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [synthesis, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- An explicit Fourier expansion. This gives the support control needed when the
polynomial is multiplied by a high-frequency carrier. -/
theorem nodePolynomial_spectrum (freq : Fin M → Fin d → ℤ) (nodes : Fin N → Torus d) :
    ∃ A : Fin M → Fin M → ℂ, ∀ x : Torus d, (nodePolynomial freq nodes x : ℂ) =
      ∑ i, ∑ j, A i j * mFourier (freq i - freq j) x := by
  classical
  let W := (nodeSpan freq nodes)ᗮ
  let b := stdOrthonormalBasis ℂ W
  let w (t : Fin (finrank ℂ W)) : V M := b t
  let a t (i j : Fin M) := (conj (w t i) * w t j) / (M : ℂ)
  refine ⟨fun i j ↦ ∑ t, a t i j, fun x ↦ ?_⟩
  change ((↑((∑ t, ‖synthesis freq (w t) x‖ ^ 2) / (M : ℝ))) : ℂ) = _
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, synthesis_square,
    Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  dsimp [a]
  ring

end ShallowSobolev
