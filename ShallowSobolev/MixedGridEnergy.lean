module

public import ShallowSobolev.MixedDirections
public import ShallowSobolev.GridPhysical
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The grid volume in the mixed energy of the full profile

The amplitudes assigned to a cell bound its sum over frequency indices
before the square is taken. The estimates therefore retain the factor
equal to the volume of one angular and offset cell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped SchwartzMap Real ContDiff

namespace ShallowSobolev

theorem mixed_energy_of_words {ι : Type*} {h : ℕ} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ)
    {K X : ℝ} (hK : 0<K) (hX : 0≤X) (p l : ℕ)
    (H : ∀ w : List (Fin h), w.length≤l →
      offsetPhysicalEnergy S (fun i ↦ angularWord w (f i)) g p≤K^(2*w.length)*X) :
    mixedPhysicalEnergy S K g p l f≤(1+(h:ℝ))^l*X := by
  induction l generalizing f X with
  | zero => simpa only [angularWord,List.length_nil,mul_zero,pow_zero,one_mul,mixedPhysicalEnergy] using H [] (by simp)
  | succ l ih =>
    have H₀ := ih f hX (fun w hw ↦ H w (by omega))
    have HK : 0≤K^2*X := mul_nonneg (sq_nonneg _) hX
    have H₁ (a : Fin h) := ih (fun i ↦ angularDerivative a (f i)) HK (fun w hw ↦ by
      have hh := H (a::w) (by simpa using hw)
      simp only [angularWord,List.length_cons,Nat.mul_succ,pow_add] at hh
      exact hh.trans_eq (by ring))
    have hsum := sum_le_sum (s := (univ : Finset (Fin h))) (fun a _ ↦ H₁ a)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hfactor : ((2*Real.pi*K)^2)⁻¹≤(K^2)⁻¹ := by
      apply inv_anti₀ (by positivity); gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hK.le]
    exact (add_le_add H₀ (mul_le_mul_of_nonneg_left hsum (by positivity))).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_right hfactor (by positivity : 0≤(h:ℝ)*((1+(h:ℝ))^l*(K^2*X)))) _).trans_eq (by
        rw [pow_succ]; field_simp; ring))

theorem angularWord_support {h : ℕ} (w : List (Fin h)) (f : 𝓢(Space h,ℂ)) : tsupport (angularWord w f) ⊆ tsupport f := by
  induction w generalizing f with
  | nil => exact Subset.rfl
  | cons i w ih => exact (ih _).trans (SchwartzMap.tsupport_lineDerivOp_subset _ _)

set_option maxHeartbeats 800000 in
theorem mixed_grid_energy {ι : Type*} {h K V : ℕ} [NeZero K] [NeZero V]
    (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ) (p l : ℕ)
    (hs : ∀ i∈S, tsupport (f i) ⊆ tsupport (chartCutoff h)) (hg : ∀ i∈S, ContDiff ℝ ∞ (g i))
    (gp : ∀ i∈S, Function.Periodic (g i) 1)
    (P : GridCell h K V → Space (h+1) → ℂ) (hP : ∀ C, ContDiff ℝ ∞ (P C))
    (he : tensorChart S f g=fun z ↦ ∑ C, P C z) (A : GridCell h K V → ℝ)
    (H : ∀ (w : List (Fin h)), w.length≤l → ∀ b, b=0 ∨ b=p → ∀ C,
      let D := wordJet (mixedWord w b) (P C)
      (∀ x, Function.Periodic (fun y ↦ D (joinSpace x y)) 1) ∧
      (∀ x, x∉physicalCube h 1 → ∀ y, D (joinSpace x y)=0) ∧
      (∀ x y, ‖D (joinSpace x y)‖≤(K:ℝ)^w.length*A C) ∧
      ∀ x y, D (joinSpace x y)≠0 → C∈adjacentCells K V x.ofLp y) :
    ∀ M : Finset ℤ,
    (∑ m∈M, (1+|(m:ℝ)|)^(2*p)*angularDerivativeEnergy K l (tensorProjection S f g m)) ≤
      (1+(h:ℝ))^l*(2*((2:ℝ)^(h+1)*((2/(K:ℝ))^h*(2/(V:ℝ)))*(∑ C, (A C)^2))) := by
  intro M
  let X := (2:ℝ)^(h+1)*((2/(K:ℝ))^h*(2/(V:ℝ)))*(∑ C, (A C)^2)
  have hX₀ : 0≤∑ C, (A C)^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hX : 0≤X := by dsimp [X]; positivity
  apply (tensor_mixed_energy S f g hg gp (chartCutoff_compact h) hs K p l M).trans
  apply mixed_energy_of_words S f g (by exact_mod_cast NeZero.pos K) (by positivity : 0≤2*X) p l
  intro w hw
  let f' (i : ι) := angularWord w (f i)
  have supp (i) (hi : i∈S) : tsupport (f' i) ⊆ tsupport (chartCutoff h) := (angularWord_support w (f i)).trans (hs i hi)
  have hterm (b : ℕ) (hb : b=0 ∨ b=p) :
      (∫ x, ∫ y in (0:ℝ)..1, ‖tensorProfile S f' (fun i ↦ iteratedDeriv b (g i)) x y‖^2)≤(K:ℝ)^(2*w.length)*X := by
    let D (C : GridCell h K V) (x : Space h) (y : ℝ) := wordJet (mixedWord w b) (P C) (joinSpace x y)
    have he' (x : Space h) (y : ℝ) : tensorProfile S f' (fun i ↦ iteratedDeriv b (g i)) x y=∑ C, D C x y := by
      have heq := mixedWord_tensor S f g hg w b
      rw [he,wordJet_sum univ P (fun C _ ↦ hP C)] at heq
      have HE := congrFun heq (joinSpace x y)
      simpa only [tensorChart,head_joinSpace,last_joinSpace] using HE.symm
    simp only [he']
    apply (physical_grid_square D (fun C ↦ (K:ℝ)^w.length*A C)
      (fun C ↦ (wordJet_smooth _ (hP C)).continuous.comp (continuous_joinSpace h))
      (fun C ↦ (H w hw b hb C).1) (fun C ↦ (H w hw b hb C).2.1)
      (fun C ↦ (H w hw b hb C).2.2.1) (fun C ↦ (H w hw b hb C).2.2.2)).trans_eq
    simp only [mul_pow,← Finset.mul_sum,X]
    rw [Nat.mul_comm 2, pow_mul]; ring
  have h₀ : (∫ x, ∫ y in (0:ℝ)..1, ‖tensorProfile S f' g x y‖^2)≤(K:ℝ)^(2*w.length)*X := by
    simpa only [iteratedDeriv_zero] using hterm 0 (Or.inl rfl)
  have Hsum := add_le_add h₀ (hterm p (Or.inr rfl))
  change offsetPhysicalEnergy S f' g p≤_
  rw [offsetPhysicalEnergy,integral_add (tensor_slice_integrable S f' g (fun i hi ↦ (hg i hi).continuous) (chartCutoff_compact h) supp)
    (tensor_slice_integrable S f' _ (fun i hi ↦ (hg i hi).continuous_iteratedDeriv p (by simp)) (chartCutoff_compact h) supp)]
  exact Hsum.trans_eq (by ring)

end ShallowSobolev
