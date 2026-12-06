module

public import ShallowSobolev.RawCarrier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The derivative cost of a cell in a frozen grid -/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped Real ContDiff

namespace ShallowSobolev

theorem cellOffsetDifference_properties (t : ℕ) (A : ℕ → ℝ) (hA : ∀ b, 0≤A b) : ∃ B : ℝ, 0≤B ∧
    ∀ {V : ℕ} [NeZero V], 3≤V → ∀ (v : ZMod V) (κ : ℝ → ℝ) (N : ℕ), ContDiff ℝ ∞ κ →
      tsupport κ ⊆ (fun y ↦ (V:ℝ)*(y-offsetCenter v)) ⁻¹' Ioo (-1:ℝ) 1 →
      (∀ b y, |iteratedDeriv b κ y|≤A b*((V:ℝ)*N)^b) →
    let g := cellOffsetDifference v κ
    ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧ (∀ y∈tsupport g, v∈gridNeighbours V y) ∧
      ∀ b ≤ t, ∀ y, |iteratedDeriv b g y|≤B*((V:ℝ)*max 1 (N:ℝ))^b := by
  obtain ⟨E,hE,HE⟩ := gridPartition_derivative_bound t
  let C := ∑ b∈range (t+1), A b
  have hC : 0≤C := sum_nonneg fun _ _ ↦ hA _
  refine ⟨E+C,add_nonneg hE hC,?_⟩
  intro V _ hV v κ N hs hκ hb
  let f (y : ℝ) := periodicCell (offsetCenter v) κ (y:UnitAddCircle)
  have hf : ContDiff ℝ ∞ f := periodicCell_smooth hs (offset_support_third hV hκ)
  have he : cellOffsetDifference v κ=gridPartition V v-f := rfl
  rw [he]
  refine ⟨(gridPartition_smooth V v).sub hf, (gridPartition_periodic V v).sub (by
    intro y; simp [f]),?_,?_⟩
  · intro y hy
    have H := tsupport_sub (gridPartition V v) f hy
    exact H.elim (gridPartition_neighbour hV v y) (periodicCell_neighbour hV v hκ y)
  · intro b hbt y
    rw [iteratedDeriv_sub ((gridPartition_smooth V v).of_le (by simp)).contDiffAt (hf.of_le (by simp)).contDiffAt]
    apply (abs_sub ..).trans
    rw [show iteratedDeriv b f y=iteratedDeriv b κ (localOffset (offsetCenter v) y) from periodicCell_derivative (offset_support_third hV hκ) b y,add_mul]
    have hN : (1:ℝ)≤max 1 (N:ℝ) := le_max_left ..
    have hV' : (V:ℝ)≤(V:ℝ)*max 1 (N:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hN
    apply add_le_add ((HE hV v b hbt y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hV' _) hE))
      ((hb _ _).trans ?_)
    exact mul_le_mul (single_le_sum (fun j _ ↦ hA j) (mem_range.mpr (by omega))) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg V)) _) (by positivity) hC

theorem rawCell_smooth {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q R : ℕ) (u : Space (h+1)) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (rawCell F C q R u g) :=
  ((((chartCell_smooth C.1).comp (chartHead h).contDiff).mul (contDiff_charFun' (fun _ ↦ memLp_dirac (by simp)))).mul
    (Complex.ofRealCLM.contDiff.comp ((nodePolynomial_chart_smooth ..).pow R))).mul (Complex.ofRealCLM.contDiff.comp (hg.comp (chartLast h).contDiff))

theorem rawCell_angular_support {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q R : ℕ) (u : Space (h+1)) (g : ℝ → ℝ)
    (w : List (Space (h+1))) (x : Space (h+1)) (hx : wordJet w (rawCell F C q R u g) x≠0) : chartHead h x∈physicalCube h 1 := by
  have H := wordJet_support w _ (subset_tsupport _ hx)
  exact chartCutoff_cube h (chartCell_support C.1 (tsupport_comp_subset_preimage (chartCell C.1) (chartHead h).continuous
    (tsupport_mul_subset_left (tsupport_mul_subset_left (tsupport_mul_subset_left H)))))

/-- The same constant bounds every mixed derivative through p offset
and l angular derivatives on the entire grid. The occupancy enters
only through its p-th power. -/
theorem frozen_cell_estimate (h R p l : ℕ) (A : ℕ → ℝ) (hA : ∀ b, 0≤A b) :
    ∃ E : ℝ, 0≤E ∧ ∀ {K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q], 3≤K → K≤D*Q →
    ∀ (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q : ℕ), q≤K →
    ∀ (ζ : Space h), ‖ζ‖≤1 → ∀ (κ : ℝ → ℝ) (N : ℕ), ContDiff ℝ ∞ κ →
      tsupport κ ⊆ (fun y ↦ ((D*Q:ℕ):ℝ)*(y-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1 →
      (∀ b y, |iteratedDeriv b κ y|≤A b*(((D*Q:ℕ):ℝ)*N)^b) →
    ∀ δ : ℝ, 4*Real.pi*(h+1:ℕ)^2*(q:ℝ)/(K:ℝ)≤δ → δ≤1 →
    ∀ (w : List (Fin h)), w.length≤l → ∀ b≤p, ∀ x : Space (h+1),
      let P := rawCell F C q R (carrierDirection q ζ) (cellOffsetDifference C.2 κ)
      ‖wordJet (mixedWord w b) P x‖≤(K:ℝ)^w.length*
        (E*(((D*Q:ℕ):ℝ)*max 1 (N:ℝ))^p*(if C∈F then δ^(R-(l+p)) else 1)) := by
  classical
  obtain ⟨B,hB,HB⟩ := cellOffsetDifference_properties (l+p) A hA
  obtain ⟨U,hU,HU⟩ := rawCell_jet h R (l+p) (4*Real.pi) (by linarith [Real.pi_gt_three])
  refine ⟨U*B,mul_nonneg hU hB,?_⟩
  intro K D Q _ _ _ hK hKV F C q hq ζ hζ κ N hs hκ hj δ hδ hδ' w hw b hb x
  let V := ((D*Q:ℕ):ℝ)
  let L := V*max 1 (N:ℝ)
  let g := cellOffsetDifference C.2 κ
  let u := carrierDirection q ζ
  let P := rawCell F C q R u g
  have hk : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hkL : (K:ℝ)≤L := (show (K:ℝ)≤V by dsimp only [V]; exact_mod_cast hKV).trans (le_mul_of_one_le_right (by dsimp [V]; positivity) (le_max_left 1 _))
  have hL := hk.trans hkL
  obtain ⟨hg,_,hng,hgj⟩ := HB (by omega : 3≤D*Q) C.2 κ N hs hκ hj
  have hu : ‖u‖≤4*Real.pi*K := (carrierDirection_norm q ζ hζ).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by positivity))
  have hd₀ : 0≤δ := le_trans (by positivity) hδ
  dsimp only
  by_cases hn : wordJet (mixedWord w b) P x=0
  · change ‖wordJet (mixedWord w b) P x‖≤_
    rw [hn,norm_zero]
    split <;> positivity
  have hcell := rawCell_support hK F C q R u g hng (mixedWord w b) x hn
  let δ' := if C∈F then δ else 1
  have h₀ : 0≤δ' := by dsimp [δ']; split <;> positivity
  have h₁ : δ'≤1 := by dsimp [δ']; split <;> first | assumption | rfl
  have hd : δ'=1 ∨ C∈F ∧ C∈adjacentCells K (D*Q) (fun i : Fin h ↦ x i.castSucc) (x (Fin.last h)) ∧
      4*Real.pi*(h+1:ℕ)^2*(q:ℝ)/(K:ℝ)≤δ' := by
    by_cases hm : C∈F
    · exact Or.inr ⟨hm,hcell,by simpa [δ',hm] using hδ⟩
    · exact Or.inl (ite_eq_right hm)
  have H := HU hK hKV F C q hq u x hu g L B δ' hg (by linarith) hB (fun b hb ↦ hgj b hb _) h₀ h₁ hd
  have J := mixedWord_bound (zero_lt_one.trans_le hk) hkL w b (by omega) (rawCell_smooth F C q R u g hg) x H
  have he : δ'^(R-(l+p))=(if C∈F then δ^(R-(l+p)) else 1) := by by_cases hc : C∈F <;> simp [δ',hc]
  rw [← he]
  exact J.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hb) (by positivity : 0≤(K:ℝ)^w.length))
    (mul_nonneg (mul_nonneg hU hB) (pow_nonneg h₀ _))).trans_eq (by dsimp only [L,V]; ring))

end ShallowSobolev
