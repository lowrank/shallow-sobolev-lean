module

public import ShallowSobolev.OffsetGrouping
public import ShallowSobolev.GridFamilyEnergy
public import ShallowSobolev.CombinedBudget

/-! # Mixed Fourier energy of the actual frozen frequency family

The same interpolants and occupancies are used at every frequency.
After accounting for the angular factor in the slope estimate, the
light contribution is bounded by a constant times N times B^(2p-1).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Set
open scoped ContDiff Real Classical

namespace ShallowSobolev

def frozenFamily {h K V : ℕ} [NeZero K] (I : Finset ℕ) (q : ℕ → ℕ) (G : ∀ j, OffsetGrouping V (q j))
    (F : ℕ → Finset (GridCell h K V)) (R : ℕ) (c : ℕ → ℝ) (B : GridCell h K V → C(UnitAddCircle,ℂ)) (ζ : Space h) :=
  ∑ j∈I, c j • ((G j).main (F j) R ζ-(G j).correction (F j) R B ζ)

set_option maxHeartbeats 1000000 in
theorem frozen_family_energy (h R p l : ℕ) (hp : 2≤p) (A : ℕ → ℝ) (hA : ∀ b, 0≤A b) :
    ∃ C : ℝ, 0≤C ∧ ∀ {K V N : ℕ} [NeZero K] [NeZero V], 3≤K → K≤V → 1≤N →
      ∀ (θ : Fin N → Fin h → ℝ) (y : Fin N → ℝ) (I : Finset ℕ) (q : ℕ → ℕ)
        (G : ∀ j, OffsetGrouping V (q j)) (x : ℕ → ℝ) (B δ : ℝ), 0<B → δ≤1 →
      (∀ j∈I, 0<x j) → (∀ i∈I, ∀ j∈I, i<j → 2*x i≤x j) →
      (∀ j∈I, q j≤K ∧ 4*Real.pi*(h+1:ℕ)^2*(q j:ℝ)/(K:ℝ)≤δ) → 0≤δ →
      ∀ (κ : GridCell h K V → ℝ → ℝ) (W : GridCell h K V → C(UnitAddCircle,ℂ)),
      (∀ C, ContDiff ℝ ∞ (κ C) ∧ tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1 ∧
        ∀ b y', |iteratedDeriv b (κ C) y'|≤A b*((V:ℝ)*(cellNodes θ y C).card)^b) →
      (∀ C y', W C y'=(periodicCell (offsetCenter C.2) (κ C) y':ℂ)) →
      ∀ (ζ : Space h), ‖ζ‖≤1 → ∀ M T,
      let occ := fun C : GridCell h K V ↦ (cellNodes θ y C).card
      let F := fun j ↦ heavyCells occ (B/(V*x j))
      let γ := fun j ↦ (x j)^((p:ℝ)-1/2)
      let S := ∑ j∈I, γ j
      let Z := δ^(R-(l+p))
      (K:ℝ)^h*sampledSpectrum p l K ζ M T (frozenFamily I q G F R γ W ζ) ≤
        C*(2*(K:ℝ)^h*((V:ℝ)^p*S+((V:ℝ)*N)^p*Z*S)^2+8*B^(2*p-1)*(2^(h+1)*N:ℕ)) := by
  obtain ⟨E,hE,HE⟩ := OffsetGrouping.physical_jet h R p l A hA
  let C := (1+(h:ℝ))^l*2*((2:ℝ)^(h+1))*((2:ℝ)^h*2)*E^2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro K V N _ _ hK hKV hN θ y I q G x B δ hB hδ' hx hsep hq hδ κ W hκ hW ζ hζ M T
  let occ (a : GridCell h K V) := (cellNodes θ y a).card
  let F (j : ℕ) := heavyCells occ (B/(V*x j))
  let γ (j : ℕ) := (x j)^((p:ℝ)-1/2)
  let Z := δ^(R-(l+p))
  let B₀ (j : ℕ) (a : GridCell h K V) := ((V:ℝ)*max 1 (occ a:ℝ))^p*(if a∈F j then Z else 1)
  let S₀ (a : GridCell h K V) := ∑ j∈I, γ j*B₀ j a
  have hKV' : 3≤V := hK.trans hKV
  have Aex (j : ℕ) (a : GridCell h K V) : ∃ P : ChartTensor h, P.value=(G j).physical (F j) R ζ a κ :=
    (G j).physical_tensor (by have := (G j).positive; have := (G j).upper; omega) hKV' (F j) R ζ a κ (hκ a).1 (hκ a).2.1
  choose P hP using Aex
  let U := frozenFamily I q G F R γ W ζ
  have hU (z : UnitAddTorus (Fin (h+1))) : U z=∑ j∈I, γ j • ∑ a,(P j a).value (joinSpace (fromTorus 1 (angularPart z)) (tiltOffset ζ z)) := by
    simp only [U,frozenFamily,ContinuousMap.sum_apply,ContinuousMap.smul_apply,hP]
    apply sum_congr rfl; intro j _; rw [(G j).band_physical (F j) R κ W hW]
  have H := grid_family_energy p l I γ (fun j hj ↦ Real.rpow_nonneg (hx j hj).le _) P
    (fun j a ↦ E*B₀ j a) (fun j hj a w hw b hb x' y' ↦ by
      rw [hP]
      have hb' : b≤p := by rcases hb with rfl|rfl <;> omega
      obtain ⟨hn,ha⟩ := HE hK hKV (hq j hj).1 (G j) (F j) a ζ hζ κ (occ a)
        (hκ a).1 (hκ a).2.1 (hκ a).2.2 δ (hq j hj).2 hδ' w hw b hb' x' y'
      exact ⟨hn.trans_eq (by dsimp only [B₀,Z]; ring),ha⟩) ζ U hU M T
  have hsum (a : GridCell h K V) : (∑ j∈I, γ j*(E*B₀ j a))=E*S₀ a := by
    dsimp only [S₀]; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  simp only [hsum,mul_pow,← mul_sum] at H
  have hvol : (0:ℝ)<V := by exact_mod_cast NeZero.pos V
  have hk : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  have hcost := combined_grid_budget (K := K) (V := V) hN θ y p hp I x hx hsep hB (pow_nonneg hδ (R-(l+p)))
  dsimp only
  apply (mul_le_mul_of_nonneg_left H (pow_nonneg hk.le _)).trans
  apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcost (show 0≤C by dsimp [C]; positivity))
  change _=C*((∑ a, (S₀ a)^2)/(V:ℝ))
  dsimp only [C]; rw [div_pow]; field_simp

end ShallowSobolev
