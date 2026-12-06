module

public import ShallowSobolev.CellTensor
public import ShallowSobolev.FrozenCell

/-! # Grouping a common offset grid at several frequencies

All cells and their occupancies are indexed on the same grid of size V.
Only the grouping of its offset windows changes with the frequency.
-/

@[expose] public noncomputable section

open Finset Set MeasureTheory
open scoped Real ContDiff

namespace ShallowSobolev

structure OffsetGrouping (V q : ℕ) where
  D : ℕ
  Q : ℕ
  total : D*Q=V
  lower : 4*q≤D
  upper : D≤8*q
  positive : 0<D
  classes : 3≤Q

namespace OffsetGrouping

instance {V q : ℕ} (G : OffsetGrouping V q) : NeZero G.D := ⟨G.positive.ne'⟩
instance {V q : ℕ} (G : OffsetGrouping V q) : NeZero G.Q := ⟨by have := G.classes; omega⟩

def main {h K V q : ℕ} [NeZero K] (G : OffsetGrouping V q) (F : Finset (GridCell h K V)) (R : ℕ) (ζ : Space h) :=
  mainGridBand (G.total.symm ▸ F) q R ζ

def correction {h K V q : ℕ} [NeZero K] (G : OffsetGrouping V q) (F : Finset (GridCell h K V)) (R : ℕ)
    (B : GridCell h K V → C(UnitAddCircle,ℂ)) (ζ : Space h) :=
  correctionGridBand (G.total.symm ▸ F) q R (G.total.symm ▸ B) ζ

def physical {h K V q : ℕ} [NeZero K] (G : OffsetGrouping V q) (F : Finset (GridCell h K V)) (R : ℕ)
    (ζ : Space h) (C : GridCell h K V) (κ : GridCell h K V → ℝ → ℝ) :=
  rawCell (G.total.symm ▸ F) (G.total.symm ▸ C) q R (carrierDirection q ζ) (cellOffsetDifference C.2 (κ C))

theorem band_physical {h K V q : ℕ} [NeZero K] [NeZero V] (G : OffsetGrouping V q) (F : Finset (GridCell h K V))
    (R : ℕ) (κ : GridCell h K V → ℝ → ℝ) (B : GridCell h K V → C(UnitAddCircle,ℂ))
    (hB : ∀ C y, B C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ)) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    (G.main F R ζ-G.correction F R B ζ) x=
      ∑ C, G.physical F R ζ C κ (joinSpace (fromTorus 1 (angularPart x)) (tiltOffset ζ x)) := by
  rcases G with ⟨D,Q,rfl,hD,hD',hD₀,hQ⟩
  let : NeZero D := ⟨hD₀.ne'⟩
  let : NeZero Q := ⟨by omega⟩
  exact raw_grid_sum F q R κ B hB ζ x

theorem physical_tensor {h K V q : ℕ} [NeZero K] [NeZero V] (G : OffsetGrouping V q) (hq : 0<q)
    (hV : 3≤V) (F : Finset (GridCell h K V)) (R : ℕ) (ζ : Space h) (C : GridCell h K V) (κ : GridCell h K V → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (κ C)) (hκ : tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1) :
    ∃ A : ChartTensor h, A.value=G.physical F R ζ C κ := by
  rcases G with ⟨D,Q,rfl,hD,hD',hD₀,hQ⟩
  let : NeZero D := ⟨hD₀.ne'⟩
  let : NeZero Q := ⟨by omega⟩
  apply rawCell_tensor F C q R hq hD ζ
  · exact (gridPartition_smooth _ _).sub (periodicCell_smooth hs (offset_support_third hV hκ))
  · exact (gridPartition_periodic _ _).sub (by intro y; simp)

theorem physical_jet (h R p l : ℕ) (A : ℕ → ℝ) (hA : ∀ b, 0≤A b) :
    ∃ E : ℝ, 0≤E ∧ ∀ {K V q : ℕ} [NeZero K] [NeZero V], 3≤K → K≤V → q≤K →
      ∀ (G : OffsetGrouping V q) (F : Finset (GridCell h K V)) (C : GridCell h K V)
        (ζ : Space h), ‖ζ‖≤1 → ∀ (κ : GridCell h K V → ℝ → ℝ) (N : ℕ), ContDiff ℝ ∞ (κ C) →
      tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1 →
      (∀ b y, |iteratedDeriv b (κ C) y|≤A b*((V:ℝ)*N)^b) →
      ∀ δ : ℝ, 4*Real.pi*(h+1:ℕ)^2*(q:ℝ)/(K:ℝ)≤δ → δ≤1 →
      ∀ w : List (Fin h), w.length≤l → ∀ b≤p, ∀ x y,
        let u := wordJet (mixedWord w b) (G.physical F R ζ C κ) (joinSpace x y)
        ‖u‖≤(K:ℝ)^w.length*(E*((V:ℝ)*max 1 (N:ℝ))^p*(if C∈F then δ^(R-(l+p)) else 1)) ∧
          (u≠0 → C∈adjacentCells K V x.ofLp y) := by
  classical
  obtain ⟨E,hE,HE⟩ := frozen_cell_estimate h R p l A hA
  refine ⟨E,hE,?_⟩
  intro K V q _ _ hK hKV hq G F C ζ hζ κ N hs hκ hj δ hδ hδ' w hw b hb x y
  rcases G with ⟨D,Q,rfl,hD,hD',hD₀,hQ⟩
  let : NeZero D := ⟨hD₀.ne'⟩
  let : NeZero Q := ⟨by omega⟩
  refine ⟨HE hK hKV F C q hq ζ hζ (κ C) N hs hκ hj δ hδ hδ' w hw b hb _,?_⟩
  obtain ⟨B,_,H⟩ := cellOffsetDifference_properties (l+p) A hA
  have hg := (H (by omega : 3≤D*Q) C.2 (κ C) N hs hκ hj).2.2.1
  intro hne
  have H := rawCell_support hK F C q R (carrierDirection q ζ) (cellOffsetDifference C.2 (κ C)) hg (mixedWord w b) (joinSpace x y) hne
  simpa only [joinSpace,WithLp.ofLp_toLp,Fin.snoc_castSucc,Fin.snoc_last] using H

end OffsetGrouping

end ShallowSobolev
