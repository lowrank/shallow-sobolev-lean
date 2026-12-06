module

public import ShallowSobolev.GridPacket
public import ShallowSobolev.AtomicInterpolation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Geometry of angular decay outside the testing cone

The same lattice envelope sums both leakage estimates. At high offset
frequency an angular mismatch controls the entire lattice index outside
the cone. At low offset frequency the offset moments supply the small
factor and angular decay absorbs the remaining weight.
-/

@[expose] public noncomputable section

open Finset MeasureTheory FourierTransform
open scoped Real InnerProductSpace SchwartzMap

namespace ShallowSobolev

def modeMass {d : ℕ} (v : Fin d → ℤ) : ℝ := ∑ i, |(v i:ℝ)|

theorem modeMass_nonneg {d : ℕ} (v : Fin d → ℤ) : 0≤modeMass v := sum_nonneg (fun _ _ ↦ abs_nonneg _)

theorem modeMass_angleOffset {h : ℕ} (v : Fin (h+1) → ℤ) :
    modeMass v = modeMass (fun i : Fin h ↦ v i.castSucc)+|(v (Fin.last h):ℝ)| := Fin.sum_univ_castSucc _

private theorem real_natAbs (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
  cases z with
  | ofNat a => simp
  | negSucc a => simp only [Int.natAbs,Int.cast_negSucc,Nat.cast_succ]; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) a])]; ring

theorem coneStride_mass {h : ℕ} (L : ℕ) (v : Fin (h+1) → ℤ) :
    (coneStride L v:ℝ)=4+2*L+modeMass v := by
  rw [coneStride,modeMass_angleOffset]; push_cast
  simp only [modeMass,real_natAbs]; ring

theorem packet_lattice_envelope (d : ℕ) (S : Finset (Fin d → ℤ)) :
    (∑ v ∈ S, ((1+modeMass v)^(2*d))⁻¹)≤((3:ℝ)^d)^2*4^d := by
  have H := lattice_envelope_sum (d := d) (T := 1) le_rfl 0 S
  simp only [zero_sub,norm_neg,show (2:ℝ)+1=3 by norm_num] at H
  apply le_trans _ H
  apply sum_le_sum; intro v _
  have hn : ‖latticePoint 1 v‖≤modeMass v := by
    apply (sq_le_sq₀ (norm_nonneg _) (modeMass_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have H' := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset (Fin d))) (f := fun i ↦ |(v i:ℝ)|) (fun _ _ ↦ abs_nonneg _)
    simpa only [sq_abs,latticePoint,WithLp.ofLp_toLp,div_one,modeMass] using H'
  apply inv_anti₀ (by positivity)
  gcongr

def packetShift {h : ℕ} (v : Fin (h+1) → ℤ) (a₀ : Fin h → ℤ) (q : ℤ) (ζ : Space h) : Space h :=
  latticePoint 1 ((fun i : Fin h ↦ v i.castSucc)-a₀)-(((v (Fin.last h)-q:ℤ):ℝ)) • ζ

theorem packet_angular_mass {h : ℕ} (v : Fin (h+1) → ℤ) (a₀ : Fin h → ℤ) (q : ℤ) (ζ : Space h)
    (hζ : (∑ i, |ζ i|)≤1/32) :
    modeMass (fun i : Fin h ↦ v i.castSucc) ≤
      modeMass a₀+(|(v (Fin.last h):ℝ)|+|(q:ℝ)|)/32+(h:ℝ)*‖packetShift v a₀ q ζ‖ := by
  let m := v (Fin.last h)
  let ξ := packetShift v a₀ q ζ
  have he (i : Fin h) : (v i.castSucc:ℝ)=(a₀ i:ℝ)+((m:ℝ)-(q:ℝ))*ζ i+ξ i := by
    change _ = _+(((v i.castSucc-a₀ i:ℤ):ℝ)/1-((m-q:ℤ):ℝ)*ζ i)
    push_cast; ring
  have hb (i : Fin h) : |(v i.castSucc:ℝ)|≤|(a₀ i:ℝ)|+(|(m:ℝ)|+|(q:ℝ)|)*|ζ i|+‖ξ‖ := by
    rw [he]; apply (abs_add_le ..).trans
    have H : |ξ i|≤‖ξ‖ := PiLp.norm_apply_le ξ i
    apply add_le_add _ H
    apply (abs_add_le ..).trans
    rw [abs_mul]; gcongr; exact abs_sub ..
  have H := sum_le_sum (s := (univ : Finset (Fin h))) (fun i _ ↦ hb i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  apply H.trans
  change _≤modeMass a₀+(|(m:ℝ)|+|(q:ℝ)|)/32+(h:ℝ)*‖ξ‖
  have hmul := mul_le_mul_of_nonneg_left hζ (add_nonneg (abs_nonneg (m:ℝ)) (abs_nonneg (q:ℝ)))
  dsimp only [modeMass]; linarith

/-- Off the cone the mismatch controls both the offset and all the angular
indices once the offset dominates the fixed width of the cone. -/
theorem high_packet_geometry {h : ℕ} (L : ℕ) (v : Fin (h+1) → ℤ) (a₀ : Fin h → ℤ) (q : ℤ) (ζ : Space h)
    (hζ : (∑ i, |ζ i|)≤1/32) (ha : 50*modeMass a₀≤|(q:ℝ)|)
    (hq : |(q:ℝ)|≤2*|(v (Fin.last h):ℝ)|) (hm : 4*(4+2*(L:ℝ))≤|(v (Fin.last h):ℝ)|)
    (hc : ¬inTestCone L v) :
    1+modeMass v ≤ 8*(h+1:ℕ)*‖packetShift v a₀ q ζ‖ := by
  let a := modeMass (fun i : Fin h ↦ v i.castSucc)
  let m := |(v (Fin.last h):ℝ)|
  let X := (h:ℝ)*‖packetShift v a₀ q ζ‖
  have hcone : m ≤ a+4+2*(L:ℝ) := by
    have H : (v (Fin.last h)).natAbs≤(2+∑ i : Fin h, (v i.castSucc).natAbs)+2*L+2 := le_of_not_ge hc
    have H' := Nat.cast_le (α := ℝ).mpr H
    push_cast at H'; simp only [real_natAbs] at H'; dsimp only [m,a,modeMass]; linarith
  have hα : a≤modeMass a₀+(m+|(q:ℝ)|)/32+X := packet_angular_mass v a₀ q ζ hζ
  change |(q:ℝ)|≤2*m at hq
  change 4*(4+2*(L:ℝ))≤m at hm
  rw [modeMass_angleOffset]
  change 1+(a+m)≤_
  push_cast; dsimp only [X] at *
  nlinarith [norm_nonneg (packetShift v a₀ q ζ),Nat.cast_nonneg (α := ℝ) L]

theorem low_packet_geometry {h : ℕ} (v : Fin (h+1) → ℤ) (a₀ : Fin h → ℤ) (q : ℤ) (ζ : Space h)
    (hζ : (∑ i, |ζ i|)≤1/32) {H K : ℝ} (hH : 1≤H) (hK : 1≤K)
    (ha : modeMass a₀≤H) (hq : |(q:ℝ)|≤2*H) (hm : |(v (Fin.last h):ℝ)|≤H) :
    1+modeMass v≤8*(h+1:ℕ)*(H+K)*(1+‖packetShift v a₀ q ζ‖/K) := by
  let ξ := packetShift v a₀ q ζ
  have ht := packet_angular_mass v a₀ q ζ hζ
  rw [modeMass_angleOffset]
  have hdiv : 0≤‖ξ‖/K := div_nonneg (norm_nonneg _) (by linarith)
  have he : K*(‖ξ‖/K)=‖ξ‖ := by field_simp
  have h' : (h:ℝ)*‖ξ‖≤(h:ℝ)*(H+K)*(‖ξ‖/K) := by
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
    exact he.ge.trans (mul_le_mul_of_nonneg_right (by linarith : K≤H+K) hdiv)
  have hplus : (h:ℝ)*‖ξ‖≤8*((h:ℝ)+1)*(H+K)*(‖ξ‖/K) := by
    apply h'.trans; gcongr; linarith [Nat.cast_nonneg (α := ℝ) h]
  change 1+(modeMass (fun i : Fin h ↦ v i.castSucc)+_)≤_*_* (1+‖ξ‖/K)
  push_cast; dsimp only [ξ] at *; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (show 0≤H+K by linarith)]

end ShallowSobolev
