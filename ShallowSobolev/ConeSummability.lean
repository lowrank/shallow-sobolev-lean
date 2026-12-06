module

public import ShallowSobolev.FullConeError
public import ShallowSobolev.PacketGeometry
import Mathlib.Analysis.PSeries

/-! # Absolute convergence from the conic norm and the leakage bound

On the cone, the offset frequency controls every coordinate. The
reciprocal Sobolev weight is summable as soon as its exponent exceeds
the dimension. This yields uniform convergence from the same two finite
estimates used to compare the network and the target.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset UnitAddTorus
open scoped Real

namespace ShallowSobolev

theorem lattice_mass_inverse (d M : ℕ) (hd : 0<d) (hM : d<M) : ∃ C : ℝ, 0≤C ∧ ∀ S : Finset (Fin d → ℤ),
    (∑ v ∈ S, ((1+modeMass v)^M)⁻¹) ≤ C := by
  let s := (M:ℝ)/d
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have hs : 1<s := by rw [show s=(M:ℝ)/d from rfl,lt_div_iff₀ hdp,one_mul]; exact_mod_cast hM
  let g (z : ℤ) := ((1+|(z:ℝ)|)^s)⁻¹
  have hg : Summable g := by
    have H := (Real.summable_one_div_nat_add_rpow 1 s).mpr hs
    have H' : Summable (fun n : ℕ ↦ ((1+(n:ℝ))^s)⁻¹) := by
      have he (n : ℕ) : |(n:ℝ)+1|=1+n := (abs_of_nonneg (by positivity)).trans (add_comm ..)
      simpa only [he,one_div] using H
    apply Summable.of_nat_of_neg <;> simpa [g,abs_of_nonneg] using H'
  have hgn (z : ℤ) : 0≤g z := by dsimp [g]; positivity
  let A := ∑' z, g z
  have hA : 0≤A := tsum_nonneg hgn
  refine ⟨A^d,pow_nonneg hA _,fun S ↦ ?_⟩
  apply le_trans _ (sum_product_bound S (fun _ z ↦ g z) (fun _ z ↦ hgn z) (B := A) (fun _ T ↦ hg.sum_le_tsum _ (fun z _ ↦ hgn z)))
  apply sum_le_sum; intro v _
  have hx : 0<1+modeMass v := by linarith [modeMass_nonneg v]
  have he : ((1+modeMass v)^s)^d=(1+modeMass v)^M := by
    dsimp only [s]; rw [← Real.rpow_mul_natCast hx.le,div_mul_cancel₀ _ hdp.ne',Real.rpow_natCast]
  simp only [g,prod_inv_distrib]
  apply inv_anti₀ (Finset.prod_pos (fun i _ ↦ Real.rpow_pos_of_pos (by positivity) s))
  rw [← he]
  apply (prod_le_prod₀ (fun i (_ : i∈(univ : Finset (Fin d))) ↦ Real.rpow_nonneg (by positivity : 0≤1+|(v i:ℝ)|) _) (g := fun _ ↦ (1+modeMass v)^s) ?_).trans_eq (by simp)
  intro i _
  apply Real.rpow_le_rpow (by positivity) _ (by linarith [hs])
  exact add_le_add_right (single_le_sum (s := (univ : Finset (Fin d))) (f := fun i ↦ |(v i:ℝ)|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)) 1

theorem cone_summable_of_estimates {h L M : ℕ} (hM : h+1<M) (a : (Fin (h+1) → ℤ) → ℂ) {A B : ℝ}
    (hA : ∀ S : Finset (Fin (h+1) → ℤ), (∀ v ∈ S, inTestCone L v) →
      (∑ v ∈ S, (1+|(v (Fin.last h):ℝ)|)^M*‖a v‖^2)≤A)
    (hB : ∀ S : Finset (Fin (h+1) → ℤ), (∀ v ∈ S, ¬inTestCone L v) → (∑ v ∈ S, ‖a v‖)≤B) : Summable a := by
  classical
  obtain ⟨C,hC,HC⟩ := lattice_mass_inverse (h+1) M (by omega) hM
  let w (v : Fin (h+1) → ℤ) := (1+|(v (Fin.last h):ℝ)|)^M
  have hw (v) : 0<w v := by dsimp [w]; positivity
  apply Summable.of_norm
  apply summable_of_sum_le (fun i ↦ norm_nonneg _) (c := Real.sqrt ((2:ℝ)^M*C*A)+B)
  intro S
  let T := S.filter (inTestCone L)
  let U := S.filter (fun v ↦ ¬inTestCone L v)
  have hwt (v : Fin (h+1) → ℤ) (hv : inTestCone L v) : (w v)⁻¹≤(2:ℝ)^M*((1+modeMass v)^M)⁻¹ := by
    have hx : (∑ i : Fin h, (v i.castSucc).natAbs)≤(v (Fin.last h)).natAbs := by unfold inTestCone at hv; omega
    have H := Nat.cast_le (α := ℝ).mpr hx
    have he (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
    push_cast at H; simp only [he] at H
    have hc : 1+modeMass v≤2*(1+|(v (Fin.last h):ℝ)|) := by rw [modeMass_angleOffset]; dsimp only [modeMass]; linarith
    have hbase : 0<1+modeMass v := by linarith [modeMass_nonneg v]
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hbase _),inv_mul_eq_div,div_le_iff₀ (hw v)]
    simpa only [mul_pow,w] using pow_le_pow_left₀ hbase.le hc M
  have hi : (∑ v ∈ T, (w v)⁻¹)≤(2:ℝ)^M*C := by
    apply (sum_le_sum (fun v hv ↦ hwt v (mem_filter.mp hv).2)).trans
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (HC T) (by positivity)
  have ht := hA T (fun _ hv ↦ (mem_filter.mp hv).2)
  have hu := hB U (fun _ hv ↦ (mem_filter.mp hv).2)
  have hsq := sum_sq_le_sum_mul_sum_of_sq_le_mul T (f := fun v ↦ (w v)⁻¹) (g := fun v ↦ w v*‖a v‖^2)
    (r := fun v ↦ ‖a v‖) (fun v _ ↦ (inv_pos.mpr (hw v)).le) (fun v _ ↦ mul_nonneg (hw v).le (sq_nonneg _)) (fun v _ ↦ by rw [inv_mul_cancel_left₀ (hw v).ne'])
  rw [← sum_filter_add_sum_filter_not S (inTestCone L)]
  exact add_le_add (Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul hi ht (sum_nonneg (fun v _ ↦ mul_nonneg (hw v).le (sq_nonneg _))) (by positivity)))) hu

end ShallowSobolev
