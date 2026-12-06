module

public import ShallowSobolev.GridPacket
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Fourier decay of rescaled smooth angular windows

The constant in the angular decay estimate is uniform over the grid.
The scale enters once per derivative. The angular chart has volume one,
so its diameter introduces no additional factor in this estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset FourierTransform
open scoped Real InnerProductSpace SchwartzMap ContDiff

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

theorem angularDerivative_norm {h : ℕ} (i : Fin h) (f : 𝓢(Space h,ℂ)) (b : ℕ) (x : Space h) :
    ‖iteratedFDeriv ℝ b (angularDerivative i f) x‖≤‖iteratedFDeriv ℝ (b+1) f x‖ := by
  let e := EuclideanSpace.single i (1:ℝ)
  have H := norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ f) (c := e) (n := b)
    (x := x) ((SchwartzMap.fderivCLM ℝ _ _ f).smooth ⊤).contDiffAt (by simp)
  rw [norm_iteratedFDeriv_fderiv] at H
  change ‖iteratedFDeriv ℝ b (fun y ↦ fderiv ℝ f y e) x‖≤_
  simpa [e] using H

theorem chart_jet_energy {h : ℕ} {K A : ℝ} (hK : 1≤K) (hA : 0≤A) (l : ℕ) (f : 𝓢(Space h,ℂ))
    (hs : tsupport f ⊆ physicalCube h 1)
    (hb : ∀ b ≤ l, ∀ x, ‖iteratedFDeriv ℝ b f x‖≤A*K^b) :
    angularDerivativeEnergy K l f ≤ (1+(h:ℝ))^l*A^2 := by
  induction l generalizing f A with
  | zero =>
    have hf (x : Space h) : ‖f x‖≤A := by simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hb 0 le_rfl x
    simp only [angularDerivativeEnergy,pow_zero,one_mul]
    rw [← chart_integral (fun x ↦ ‖f x‖^2) (f.continuous.norm.pow 2) (fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hc ↦ hx (hs hc))])]
    have H := norm_integral_le_of_norm_le_const (μ := volume) (f := fun t : UnitAddTorus (Fin h) ↦ ‖f (fromTorus 1 t)‖^2)
      (C := A^2) (Filter.Eventually.of_forall fun t ↦ (Real.norm_of_nonneg (sq_nonneg _)).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2))
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using (le_abs_self _).trans H
  | succ l ih =>
    have hK' := zero_lt_one.trans_le hK
    have hbase := ih hA f hs (fun b hb' ↦ hb b (by omega))
    have hterm (i : Fin h) : angularDerivativeEnergy K l (angularDerivative i f)≤(1+(h:ℝ))^l*(A*K)^2 := by
      apply ih (mul_nonneg hA hK'.le) _ ((SchwartzMap.tsupport_lineDerivOp_subset _ f).trans hs)
      intro b hb' x
      apply (angularDerivative_norm i f b x).trans ((hb (b+1) (by omega) x).trans_eq ?_)
      ring
    have hsum := sum_le_sum (s := (univ : Finset (Fin h))) (fun i _ ↦ hterm i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hfactor : ((2*Real.pi*K)^2)⁻¹≤(K^2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hK'.le]
    have H := add_le_add hbase (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤((2*Real.pi*K)^2)⁻¹))
    apply H.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hfactor (by positivity : 0≤(h:ℝ)*((1+(h:ℝ))^l*(A*K)^2))) _).trans_eq ?_)
    rw [pow_succ]; field_simp; ring

theorem chart_jet_fourier_decay {h : ℕ} {K A : ℝ} (hK : 1≤K) (hA : 0≤A) (l : ℕ) (f : 𝓢(Space h,ℂ))
    (hs : tsupport f ⊆ physicalCube h 1) (hb : ∀ b ≤ l, ∀ x, ‖iteratedFDeriv ℝ b f x‖≤A*K^b)
    (ξ : Space h) :
    (1+‖ξ‖/K)^l*‖𝓕 f ξ‖ ≤ Real.sqrt ((2:ℝ)^l*(1+(h:ℝ))^l)*A := by
  have hK' := zero_lt_one.trans_le hK
  have H := shifted_chart_weighted hK' l f hs (-ξ) ({0} : Finset (Fin h → ℤ))
  have hz : latticePoint 1 (0 : Fin h → ℤ)=0 := by ext i; simp [latticePoint]
  simp only [sum_singleton,hz,zero_sub,neg_neg] at H
  let u := ‖ξ‖/K
  have hu : 0≤u := div_nonneg (norm_nonneg _) hK'.le
  have hd : (1+u)^2≤2*(1+u^2) := by nlinarith [sq_nonneg (u-1)]
  have hpower := pow_le_pow_left₀ (sq_nonneg _) hd l
  have henergy := H.trans (chart_jet_energy hK hA l f hs hb)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,← pow_mul,mul_comm l 2,pow_mul,mul_pow,Real.sq_sqrt (by positivity)]
  change ((1+u)^2)^l*‖𝓕 f ξ‖^2≤_
  calc
    _ ≤ (2*(1+u^2))^l*‖𝓕 f ξ‖^2 := mul_le_mul_of_nonneg_right hpower (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left henergy (by positivity)

end ShallowSobolev
