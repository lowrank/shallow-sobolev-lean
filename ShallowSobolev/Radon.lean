module

public import ShallowSobolev.Lower
public import ShallowSobolev.NodePolynomial
public import ShallowSobolev.Hyperplanes

/-! # From a one-frequency inverse on the ball to the subcritical test

The remaining analytic input is a spatial lift of a carrier times a trigonometric
polynomial. The number of Fourier modes, the loss from imposing point evaluations,
and the choice of box size as a function of the network width are handled here.
-/

@[expose] public noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace ShallowSobolev

def HasDifferenceSpectrum {d M : ℕ} (freq : Fin M → Fin d → ℤ)
    (V : C(UnitAddTorus (Fin d), ℝ)) : Prop :=
  ∃ a : Fin M → Fin M → ℂ, ∀ x, (V x : ℂ) =
    ∑ i, ∑ j, a i j * mFourier (freq i - freq j) x

/-- The local inverse norm estimates and the node evaluation identity for one carrier.
For a box of side length m the carrier frequency is at most K m. The lift and its
value at the constant polynomial are chosen before the network. -/
def OneFrequencyLift (d k : ℕ) (s : ℝ) : Prop :=
  let t := (k : ℝ) + ((d : ℝ) + 1) / 2
  ∃ A B C K : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < K ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ (q : ℕ) (freq : Fin (m ^ d) → Fin d → ℤ)
      (lift : C(UnitAddTorus (Fin d), ℝ) → Target d) (F : Extension d),
      0 < q ∧ (q : ℝ) ≤ K * m ∧ Function.Injective freq ∧ Extends F (lift 1) ∧
      globalNorm s F ≤ ENNReal.ofReal (B * (q : ℝ) ^ (s + t)) ∧
      A * (q : ℝ) ^ t ≤ ‖lift 1‖ ∧
      (∀ V, HasDifferenceSpectrum freq V → ‖lift 1 - lift V‖ ≤
        C * (q : ℝ) ^ t * Real.sqrt (∫ x, (1 - V x) ^ 2 ∂torusMeasure d)) ∧
      (∀ V, HasDifferenceSpectrum freq V →
        ∀ u : Space d, ∀ b : ℝ, ⟪powerProfile k u b, lift V⟫_ℝ = 0) ∧
      ∀ V, HasDifferenceSpectrum freq V → ∀ u : Space d, ∀ b : ℝ, ‖u‖ = 1 → |b| < 1 →
        (∀ j, V (hyperplaneNodes u b j) = 0) → ⟪ridgeProfile k u b, lift V⟫_ℝ = 0

theorem oneFrequencyTest_of_lift {d k : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (H : OneFrequencyLift d k s) : OneFrequencyTest d k s := by
  obtain ⟨A, B, C, K, hA, hB, hC, hK, H⟩ := H
  let t := (k : ℝ) + ((d : ℝ) + 1) / 2
  let P : ℝ := 2 ^ (d + 1)
  let D := max 1 (P * (2 * C / A) ^ 2)
  let b : ℝ := 1 / d
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < b := by dsimp [b]; positivity
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨A, B, K * (D ^ b + 1), hA, hB, by positivity, fun n hn ↦ ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  let m : ℕ := ⌈(D * n) ^ b⌉₊
  have hm : (D * n) ^ b ≤ (m : ℝ) := Nat.le_ceil _
  have hm₁ : 1 ≤ m := by
    have hm₀ : 0 < (m : ℝ) := (Real.rpow_pos_of_pos (mul_pos hD₀ hn₀) _).trans_le hm
    exact_mod_cast (show 0 < (m : ℝ) from hm₀)
  have hmupper : (m : ℝ) ≤ (D ^ b + 1) * (n : ℝ) ^ b := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (mul_pos hD₀ hn₀).le b)
    rw [Real.mul_rpow hD₀.le hn₀.le] at h
    change (⌈(D * n) ^ b⌉₊ : ℝ) ≤ _
    rw [Real.mul_rpow hD₀.le hn₀.le, add_mul, one_mul]
    linarith [Real.one_le_rpow hn' hb.le]
  have hsize : D * n ≤ (m : ℝ) ^ d := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (mul_pos hD₀ hn₀).le _) hm d
    rwa [← Real.rpow_mul_natCast (mul_pos hD₀ hn₀).le, show b * d = 1 by
      dsimp [b]; field_simp, Real.rpow_one] at h
  have hmM : 0 < m ^ d := pow_pos (by omega) _
  have hMr : 0 < (m : ℝ) ^ d := by exact_mod_cast hmM
  obtain ⟨q, freq, lift, F, hq, hqsize, hinj, hext, hnorm, hlo, hdist, hmom, hridge⟩ := H m hm₁
  have hpow : 0 ≤ (q : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨q, lift 1, F, hq, hqsize.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmupper hK.le), hext, hnorm, hlo, ?_⟩
  intro G
  let nodes := networkNodes G
  let V : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨nodePolynomial freq nodes, nodePolynomial_continuous freq nodes⟩
  have hs : HasDifferenceSpectrum freq V := nodePolynomial_spectrum freq nodes
  refine ⟨lift V, ?_, network_inner_zero_of_nodes G k (lift V) V (hmom V hs) (hridge V hs)
    (nodePolynomial_vanishes freq nodes)⟩
  have hratio : P * n / (m : ℝ) ^ d ≤ (A / (2 * C)) ^ 2 := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right 1 (P * (2 * C / A) ^ 2)) hn₀.le).trans
      hsize
    rw [div_le_iff₀ hMr, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    nlinarith
  have hdef : (∫ x, (1 - V x) ^ 2 ∂torusMeasure d) ≤ P * n / (m : ℝ) ^ d := by
    simpa only [V, ContinuousMap.coe_mk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, P] using
      nodePolynomial_squared_deficit freq hinj nodes hmM
  have hsqrt := Real.sqrt_le_sqrt (hdef.trans hratio)
  rw [Real.sqrt_sq (div_nonneg hA.le (by positivity))] at hsqrt
  calc
    _ ≤ _ := hdist V hs
    _ ≤ C * (q : ℝ) ^ t * (A / (2 * C)) :=
      mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hC.le hpow)
    _ = A * (q : ℝ) ^ t / 2 := by field_simp
    _ ≤ _ := by linarith

end ShallowSobolev
