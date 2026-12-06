module

public import ShallowSobolev.PeriodicCell
public import ShallowSobolev.FourierSpline

/-! # Grouping the offset grid at a carrier frequency

Collecting every `Q`-th cell of a grid with `D * Q` cells produces a
window of mean `1 / Q`. Its Fourier coefficients vanish outside the
multiples of `D`. Both identities hold for the windows used to interpolate nodes.
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped Real

namespace ShallowSobolev

def circleGrid (K : ℕ) (v : ZMod K) : C(UnitAddCircle,ℝ) :=
  ⟨(gridPartition_periodic K v).lift,continuous_coinduced_dom.mpr (gridPartition_smooth K v).continuous⟩

def groupedWindow (D Q : ℕ) (z : ZMod Q) : C(UnitAddCircle,ℝ) :=
  ⟨fun y ↦ circleGrid Q z (D • y),(circleGrid Q z).continuous.comp (by fun_prop)⟩

theorem groupedWindow_apply (D Q : ℕ) (z : ZMod Q) (y : ℝ) :
    groupedWindow D Q z (y:UnitAddCircle)=gridPartition Q z (D*y) := by
  change circleGrid Q z (D • (y:UnitAddCircle))=_
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]; rfl

def gridClass (D Q : ℕ) : ZMod (D*Q) →+* ZMod Q := ZMod.castHom (dvd_mul_left Q D) _

theorem groupedWindow_eq_grid (D Q : ℕ) [NeZero D] [NeZero Q] (z : ZMod Q) (y : ℝ) :
    groupedWindow D Q z (y:UnitAddCircle) =
      ∑ v ∈ (univ : Finset (ZMod (D*Q))).filter (fun v ↦ gridClass D Q v=z), gridPartition (D*Q) v y := by
  classical
  let t := (D:ℝ)*Q*y
  have he : (Q:ℝ)*((D:ℝ)*y)=t := by dsimp only [t]; ring
  have hf : ((D*Q:ℕ):ℝ)*y=t := by simp [t]
  simp only [groupedWindow_apply,gridPartition_local,he,hf,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_filter,Finset.mem_univ,true_and,map_intCast]

theorem groupedWindow_sum (D Q : ℕ) [NeZero Q] (y : UnitAddCircle) :
    ∑ z : ZMod Q, groupedWindow D Q z y=1 := by
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  simp only [groupedWindow_apply,gridPartition_sum]

private theorem grouped_translate (D Q : ℕ) [NeZero D] [NeZero Q] (hQ : 3≤Q) (z : ZMod Q)
    (y : UnitAddCircle) :
    groupedWindow D Q z y=groupedWindow D Q 0 (y-((offsetCenter z/D:ℝ):UnitAddCircle)) := by
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  change groupedWindow D Q z (y:UnitAddCircle)=groupedWindow D Q 0 ((y:UnitAddCircle)-_)
  rw [← AddCircle.coe_sub,groupedWindow_apply,groupedWindow_apply]
  have hD : (D:ℝ)≠0 := by exact_mod_cast NeZero.ne D
  have he : (D:ℝ)*(y-offsetCenter z/D)=D*y-offsetCenter z := by field_simp
  rw [he,gridPartition_lift hQ,gridPartition_lift hQ]
  simp only [ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero,localOffset,offsetCenter]
  congr 2
  ring

theorem groupedWindow_mean (D Q : ℕ) [NeZero D] [NeZero Q] (hQ : 3≤Q) (z : ZMod Q) :
    (∫ y, groupedWindow D Q z y ∂AddCircle.haarAddCircle)=(Q:ℝ)⁻¹ := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let f := groupedWindow D Q 0
  have he (v : ZMod Q) : (∫ y, groupedWindow D Q v y ∂μ)=∫ y, f y ∂μ := by
    simp only [grouped_translate D Q hQ v,sub_eq_add_neg]
    exact integral_add_right_eq_self (μ := μ) f _
  have hsum : (Q:ℝ)*(∫ y, f y ∂μ)=1 := by
    calc
      _ = ∑ v : ZMod Q, ∫ y, groupedWindow D Q v y ∂μ := by simp only [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      _ = ∫ y, ∑ v : ZMod Q, groupedWindow D Q v y ∂μ :=
        (integral_finsetSum _ (fun v _ ↦ (groupedWindow D Q v).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).symm
      _ = 1 := by simp [groupedWindow_sum,μ]
  change (∫ y, groupedWindow D Q z y ∂μ)=_
  rw [he]
  field_simp at *
  linarith

theorem groupedWindow_sub_knot (D Q : ℕ) [NeZero D] (z : ZMod Q) (j : ZMod D) (y : UnitAddCircle) :
    groupedWindow D Q z (y-ZMod.toAddCircle j)=groupedWindow D Q z y := by
  change circleGrid Q z (D • (y-ZMod.toAddCircle j))=_
  have he : D • ZMod.toAddCircle j=0 := by rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  rw [nsmul_sub,he,sub_zero]; rfl

theorem groupedWindow_fourier_zero (D Q : ℕ) [NeZero D] (z : ZMod Q) {m : ℤ} (hm : ¬ (D:ℤ) ∣ m) :
    fourierCoeff (fun y ↦ (groupedWindow D Q z y:ℂ)) m=0 := by
  let f (y : UnitAddCircle) := (groupedWindow D Q z y:ℂ)
  have h (j : ZMod D) : fourierCoeff f m=fourier (-m) (ZMod.toAddCircle j)*fourierCoeff f m := by
    simpa only [f,groupedWindow_sub_knot] using fourier_translate f (ZMod.toAddCircle j) m
  have hchar : ∑ j : ZMod D, fourier (-m) (ZMod.toAddCircle j)=0 := by
    simpa only [gridKnot,zero_add,Int.dvd_neg,ite_eq_right hm] using knot_sum D 0 (-m)
  have he : (D:ℂ)*fourierCoeff f m=0 := by
    calc
      _ = ∑ _ : ZMod D, fourierCoeff f m := by simp [ZMod.card]
      _ = (∑ j : ZMod D, fourier (-m) (ZMod.toAddCircle j))*fourierCoeff f m := by
        rw [sum_mul]; exact sum_congr rfl fun j _ ↦ h j
      _ = 0 := by rw [hchar,zero_mul]
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast NeZero.ne D)

end ShallowSobolev
