module

public import ShallowSobolev.ChartCutoff
public import ShallowSobolev.ChartDecay
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform angular decay for the actual grid cells

The cutoff and each periodic translate on a grid are lifted to the
physical chart. Derivatives of a grid window have one power of the
resolution per derivative, including translates crossing the seam.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset FourierTransform
open scoped Real InnerProductSpace SchwartzMap ContDiff

namespace ShallowSobolev

theorem gridPartition_derivative_bound (l : ℕ) : ∃ A : ℝ, 0≤A ∧
    ∀ {K : ℕ} [NeZero K], 3≤K → ∀ (v : ZMod K) (b : ℕ), b≤l → ∀ x,
    |iteratedDeriv b (gridPartition K v) x|≤A*(K:ℝ)^b := by
  have hc : HasCompactSupport gridWindow :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) gridWindow_support
  obtain ⟨A,hA,HA⟩ := hc.exists_bound_iteratedFDeriv gridWindow_smooth l
  refine ⟨A,hA,?_⟩
  intro K _ hK v b hb x
  let a := offsetCenter v
  let g (u : ℝ) := gridWindow ((K:ℝ)*(u-a))
  have hs : tsupport g ⊆ Set.Ioo (a-1/3) (a+1/3) := by
    intro u hu
    have h := gridWindow_interior (tsupport_comp_subset_preimage (f := fun x : ℝ ↦ (K:ℝ)*(x-a))
      gridWindow (by fun_prop) hu)
    change -1<(K:ℝ)*(u-a) ∧ (K:ℝ)*(u-a)<1 at h
    have hK' : (3:ℝ)≤K := by exact_mod_cast hK
    constructor <;> by_contra! h' <;> nlinarith [h.1,h.2]
  have he : gridPartition K v=(fun y : ℝ ↦ periodicCell a g y) := funext (gridPartition_lift hK v)
  rw [he,periodicCell_derivative hs]
  change |iteratedDeriv b (fun t ↦ (fun z : ℝ ↦ gridWindow ((K:ℝ)*z)) (t-a)) _|≤_
  rw [iteratedDeriv_comp_sub_const (f := fun z : ℝ ↦ gridWindow ((K:ℝ)*z)) (n := b),iteratedDeriv_comp_const_mul (gridWindow_smooth.of_le (by simp)),
    abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg K) b),mul_comm]
  have H := HA b hb ((K:ℝ)*(localOffset a x-a))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at H
  exact mul_le_mul_of_nonneg_right H (by positivity)

private theorem jet_product {h : ℕ} {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E]
    {f g : Space h → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K A B : ℝ} (hK : 0≤K) (hA : 0≤A) (hB : 0≤B) (l : ℕ)
    (hf' : ∀ b ≤ l, ∀ x, ‖iteratedFDeriv ℝ b f x‖≤A*K^b)
    (hg' : ∀ b ≤ l, ∀ x, ‖iteratedFDeriv ℝ b g x‖≤B*K^b) :
    ∀ b ≤ l, ∀ x, ‖iteratedFDeriv ℝ b (fun y ↦ f y*g y) x‖≤((2:ℝ)^l*A*B)*K^b := by
  intro b hb x
  apply (norm_iteratedFDeriv_mul_le hf hg x (n := b) (by simp)).trans
  calc
    _ ≤ ∑ j ∈ range (b+1), (A*B*K^b)*(b.choose j:ℝ) := by
      apply sum_le_sum; intro j hj
      have hjb : j≤b := by have := mem_range.mp hj; omega
      have Hp := mul_le_mul (mul_le_mul_of_nonneg_left (hf' j (hjb.trans hb) x) (Nat.cast_nonneg (b.choose j)))
        (hg' (b-j) (by omega) x) (norm_nonneg _) (by positivity)
      apply Hp.trans_eq
      have he : K^j*K^(b-j)=K^b := by rw [← pow_add,Nat.add_sub_of_le hjb]
      calc
        _ = A*B*(K^j*K^(b-j))*b.choose j := by ring
        _ = _ := by rw [he]
    _ ≤ _ := by
      rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hb) (by positivity : 0≤A*B*K^b)).trans_eq
      ring

theorem chartCutoff_compact (h : ℕ) : HasCompactSupport (chartCutoff h) := by
  let s : Set (Fin h → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (1/16:ℝ) (7/16))
  have hc : IsCompact s := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  apply (hc.image (PiLp.continuous_toLp 2 _)).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  exact ⟨x.ofLp,fun i _ ↦ chartCutoff_support h hx i,rfl⟩

def chartCell {h K : ℕ} (i : Fin h → ZMod K) (x : Space h) : ℂ :=
  ((chartCutoff h x*angularPartition i x.ofLp:ℝ):ℂ)

theorem chartCell_support {h K : ℕ} (i : Fin h → ZMod K) : tsupport (chartCell i) ⊆ tsupport (chartCutoff h) :=
  (tsupport_comp_subset (g := Complex.ofReal) rfl (fun x : Space h ↦ chartCutoff h x*angularPartition i x.ofLp)).trans tsupport_mul_subset_left

theorem chartCell_smooth {h K : ℕ} (i : Fin h → ZMod K) : ContDiff ℝ ∞ (chartCell i) := by
  apply Complex.ofRealCLM.contDiff.comp ((chartCutoff_smooth h).mul ?_)
  exact contDiff_prod (fun t _ ↦ (gridPartition_smooth K (i t)).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin h ↦ ℝ) t).contDiff)

def chartCellSchwartz {h K : ℕ} (i : Fin h → ZMod K) : 𝓢(Space h,ℂ) :=
  (show HasCompactSupport (chartCell i) from (chartCutoff_compact h).of_isClosed_subset (isClosed_tsupport _) (chartCell_support i)).toSchwartzMap (chartCell_smooth i)

theorem chartCell_jet (h l : ℕ) : ∃ A : ℝ, 0≤A ∧ ∀ {K : ℕ} [NeZero K], 3≤K →
    ∀ (i : Fin h → ZMod K) (b : ℕ), b≤l → ∀ x, ‖iteratedFDeriv ℝ b (chartCell i) x‖≤A*(K:ℝ)^b := by
  obtain ⟨A,hA,HA⟩ := gridPartition_derivative_bound l
  obtain ⟨B,hB,HB⟩ := (chartCutoff_compact h).exists_bound_iteratedFDeriv (chartCutoff_smooth h) l
  let C := 2^l*A
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨2^l*B*C^h,by positivity,?_⟩
  intro K _ hK i b hb x
  let f (t : Fin h) (u : Space h) := gridPartition K (i t) (u t)
  have hs (t : Fin h) : ContDiff ℝ ∞ (f t) := (gridPartition_smooth K (i t)).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin h ↦ ℝ) t).contDiff
  have hj (t : Fin h) (a : ℕ) (ha : a≤l) (u : Space h) : ‖iteratedFDeriv ℝ a (f t) u‖≤A*(K:ℝ)^a := by
    let T := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin h ↦ ℝ) t
    have hT : ‖T‖≤1 := T.opNorm_le_bound (by norm_num) (fun z ↦ by rw [one_mul]; change ‖z.ofLp t‖≤‖z‖; exact PiLp.norm_apply_le z t)
    change ‖iteratedFDeriv ℝ a (gridPartition K (i t) ∘ T) u‖≤_
    rw [T.iteratedFDeriv_comp_right (gridPartition_smooth K _) u (by simp)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [prod_const,card_univ,Fintype.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg T) hT)).trans (HA hK _ a ha _)
  have hp (S : Finset (Fin h)) : ∀ a ≤ l, ∀ u, ‖iteratedFDeriv ℝ a (fun z ↦ ∏ t ∈ S, f t z) u‖≤C^S.card*(K:ℝ)^a := by
    induction S using Finset.induction_on with
    | empty =>
      intro a _ u
      simp only [Finset.prod_empty,Finset.card_empty,pow_zero,one_mul]
      by_cases ha : a=0
      · subst a; rw [norm_iteratedFDeriv_zero]; simp
      · simp [iteratedFDeriv_const_of_ne ha]
    | @insert t S ht ih =>
      simp only [prod_insert ht,card_insert_of_notMem ht]
      intro a ha u
      apply (jet_product (hs t) (contDiff_prod (fun t _ ↦ hs t)) (Nat.cast_nonneg K) hA (pow_nonneg hC _) l (hj t) ih a ha u).trans_eq
      rw [pow_succ']
  have hKa : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hprod := jet_product (chartCutoff_smooth h) (contDiff_prod (t := univ) (fun t _ ↦ hs t))
    (Nat.cast_nonneg K) hB (pow_nonneg hC _) l
    (fun a ha u ↦ (HB a ha u).trans (le_mul_of_one_le_right hB (one_le_pow₀ hKa))) (hp univ) b hb x
  let F (z : Space h) := chartCutoff h z*angularPartition i z.ofLp
  have hF : ContDiff ℝ ∞ F := (chartCutoff_smooth h).mul (contDiff_prod (fun t _ ↦ hs t))
  apply (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)).trans
  rw [Complex.ofRealCLM_norm,one_mul]
  simpa only [F,angularPartition,f,card_univ,Fintype.card_fin] using hprod

/-- Decay of the angular Fourier transform in a corrected cell, with
constant independent of the resolution, the cell, and the frequency. -/
theorem chartCell_decay (h l : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ {K : ℕ} [NeZero K], 3≤K →
    ∀ (i : Fin h → ZMod K) (ξ : Space h),
    (1+‖ξ‖/(K:ℝ))^l*‖𝓕 (chartCellSchwartz i) ξ‖≤C := by
  obtain ⟨A,hA,HA⟩ := chartCell_jet h l
  refine ⟨Real.sqrt ((2:ℝ)^l*(1+(h:ℝ))^l)*A,by positivity,?_⟩
  intro K _ hK i ξ
  exact chart_jet_fourier_decay (by exact_mod_cast (show 1≤K by omega)) hA l (chartCellSchwartz i)
    ((chartCell_support i).trans (chartCutoff_cube h)) (HA hK i) ξ

end ShallowSobolev
