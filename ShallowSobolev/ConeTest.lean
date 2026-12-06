module

public import ShallowSobolev.FiniteConeTest
import Mathlib.Data.Nat.Log

/-! # Testing the Fourier cone with its offset Sobolev weight

Group an arbitrary finite part of the cone by dyadic offset size.
The resulting constant is independent of the truncation.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus
open scoped InnerProductSpace Real

namespace ShallowSobolev

/-- The fixed two windows occurring in the ridge response of a spatial test. -/
def coneRidgeWindow {h : ℕ} (k L : ℕ) (u : UnitNormal h) (b : ℝ) : ℝ :=
  lastAngularWindow u*((-1:ℝ)^(k+1)*k.factorial*positivePower (L+1/2) (1-b^2))

/-- Exact evaluation of a torus function on the hyperplane parameters. -/
def IsConeTest {h : ℕ} (k L : ℕ) (V : UnitAddTorus (Fin (h+1)) → ℝ) (z : Target (h+1)) : Prop :=
  (∀ w : Space (h+1), ∀ b, ⟪powerProfile k w b,z⟫_ℝ=0) ∧
  ∀ (u : UnitNormal h) (b : ℝ), |b| ≤ 1 →
    ⟪ridgeProfile k u b,z⟫_ℝ = coneRidgeWindow k L u b*V (nodeAngles u.val b)

/-- A single spatial test represents every coefficient of a finite Fourier
polynomial in the cone. Its squared norm costs exactly the offset weight of
order twice the critical test smoothness. -/
theorem cone_test (h k L N : ℕ) (hk : 1≤k) (hL : (h:ℝ)/2+(k+1:ℕ)<L+1/2)
    (hpL : k+1≤L) (hNL : N≤L) (hN : 2*(k+1)+h+1≤2*N) :
    let M := 2*(k+1)+h
    ∃ C : ℝ, 0<C ∧ ∀ (S : Finset (Fin (h+1) → ℤ)) (c : (Fin (h+1) → ℤ) → ℂ),
      (∀ n ∈ S, inTestCone L n) → ∃ z : Target (h+1),
        ‖z‖^2 ≤ C*∑ n ∈ S, (1+((n (Fin.last h)).natAbs:ℝ))^M*‖c n‖^2 ∧
        IsConeTest k L (signedTorusPolynomial (k+1) S c) z := by
  classical
  let M := 2*(k+1)+h
  let p := k+1
  obtain ⟨C,hC,H⟩ := finite_cone_test h k L N hk hL hpL hNL hN
  refine ⟨C*2^M,by positivity,fun S c hc ↦ ?_⟩
  let amp (n : Fin (h+1) → ℤ) := (n (Fin.last h)).natAbs
  let idx (n : Fin (h+1) → ℤ) := Nat.log 2 (amp n+1)
  let I := S.image idx
  let A (j : ℕ) := S.filter (fun n ↦ idx n=j)
  let Q (j : ℕ) := 2^(j+1)
  have hf (f : (Fin (h+1) → ℤ) → ℝ) :
      (∑ j ∈ I, ∑ n ∈ A j, f n) = ∑ n ∈ S, f n :=
    sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem idx hx) f
  have hscale (n : Fin (h+1) → ℤ) : amp n < Q (idx n) ∧ Q (idx n) ≤ 2*(1+amp n) := by
    constructor
    · exact (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (amp n+1))
    · have h₂ := Nat.pow_log_le_self 2 (show amp n+1 ≠ 0 by omega)
      simpa only [Q,idx,pow_succ,Nat.mul_comm _ 2,Nat.add_comm (amp n) 1] using Nat.mul_le_mul_left 2 h₂
  have hsep (i j : ℕ) (hij : i<j) : 2*Q i≤Q j := by
    change 2*2^(i+1)≤2^(j+1)
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨z,hz,hpol,hval⟩ := H I Q A (fun _ ↦ c) (fun _ _ ↦ pow_pos (by decide) _)
    (fun i _ j _ ↦ hsep i j) (fun i _ n hn ↦ by
      have hnS : n ∈ S ∧ idx n=i := mem_filter.mp hn
      exact ⟨hc n hnS.1,hnS.2 ▸ (hscale n).1⟩)
  refine ⟨z,hz.trans ?_,hpol,fun u b hb ↦ ?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [Finset.mul_sum]
    have H' (n : Fin (h+1) → ℤ) : (Q (idx n):ℝ)^M ≤ 2^M*(1+(amp n:ℝ))^M := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (Nat.cast_nonneg _) ; exact_mod_cast (hscale n).2
    rw [← hf (fun n ↦ (2:ℝ)^M*((1+(amp n:ℝ))^M*‖c n‖^2))]
    apply sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply sum_le_sum; intro n hn
    have hh := (mem_filter.mp hn).2
    rw [← hh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H' n) (sq_nonneg _)
  · rw [hval u b hb]
    congr 1
    let x := nodeAngles u.val b
    change (∑ i ∈ I, signedOrbitAverage p (fun t ↦ (torusPolynomial (A i) c t).re) x) =
      signedOrbitAverage p (fun t ↦ (torusPolynomial S c t).re) x
    simp only [torusPolynomial_apply,signedOrbitAverage_expansion]
    exact hf _

end ShallowSobolev
