module

public import ShallowSobolev.CellTensor
public import ShallowSobolev.FrozenCell

/-! # Summing the frequency family before taking the cell energies -/

@[expose] public noncomputable section

open MeasureTheory Set Finset UnitAddTorus FourierTransform
open scoped Real ContDiff SchwartzMap

namespace ShallowSobolev

theorem ChartTensor.smooth_value {h : ℕ} (F : ChartTensor h) : ContDiff ℝ ∞ F.value :=
  ContDiff.sum (fun i _ ↦ (((F.angle i).smooth _).comp (chartHead h).contDiff).mul ((F.smooth i).comp (chartLast h).contDiff))

theorem ChartTensor.mixedWord_value {h : ℕ} (F : ChartTensor h) (w : List (Fin h)) (b : ℕ) (x : Space h) (y : ℝ) :
    wordJet (mixedWord w b) F.value (joinSpace x y)=
      tensorProfile F.terms (fun i ↦ angularWord w (F.angle i)) (fun i ↦ iteratedDeriv b (F.offset i)) x y := by
  rw [ChartTensor.value,mixedWord_tensor _ _ _ (fun i _ ↦ F.smooth i),tensorChart,head_joinSpace,last_joinSpace]

theorem ChartTensor.mixedWord_periodic {h : ℕ} (F : ChartTensor h) (w : List (Fin h)) (b : ℕ) (x : Space h) :
    Function.Periodic (fun y ↦ wordJet (mixedWord w b) F.value (joinSpace x y)) 1 := by
  intro y
  simp only [F.mixedWord_value,tensorProfile]
  apply sum_congr rfl; intro i _
  rw [periodic_iteratedDeriv (F.periodic i) b y]

theorem ChartTensor.mixedWord_zero {h : ℕ} (F : ChartTensor h) (w : List (Fin h)) (b : ℕ) {x : Space h} (hx : x∉physicalCube h 1) (y : ℝ) :
    wordJet (mixedWord w b) F.value (joinSpace x y)=0 := by
  rw [F.mixedWord_value,tensorProfile]
  apply sum_eq_zero; intro i hi
  rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (chartCutoff_cube h (F.support i hi (angularWord_support w _ hmem)))),zero_mul]

def sampledSpectrum {h : ℕ} (p l : ℕ) (K : ℝ) (ζ : Space h) (M : Finset ℤ) (T : Finset (Fin h → ℤ))
    (U : UnitAddTorus (Fin (h+1)) → ℂ) :=
  ∑ m∈M, (1+|(m:ℝ)|)^(2*p)*∑ a∈T, tiltWeight l K (latticePoint 1 a) m ζ*
    ‖mFourierCoeff U (Fin.snoc (α := fun _ ↦ ℤ) a m)‖^2

set_option maxHeartbeats 800000 in
/-- There is one cell amplitude for the complete sum of the selected
bands. Squaring this amplitude only after summing preserves the light-cell
occupancy budget. -/
theorem grid_family_energy {h K V : ℕ} [NeZero K] [NeZero V] (p l : ℕ) (I : Finset ℕ)
    (c : ℕ → ℝ) (hc : ∀ j∈I, 0≤c j) (P : ℕ → GridCell h K V → ChartTensor h)
    (A : ℕ → GridCell h K V → ℝ)
    (hp : ∀ j∈I, ∀ C, ∀ (w : List (Fin h)), w.length≤l → ∀ b, b=0 ∨ b=p → ∀ x y,
      let v := wordJet (mixedWord w b) (P j C).value (joinSpace x y)
      ‖v‖≤(K:ℝ)^w.length*A j C ∧ (v≠0 → C∈adjacentCells K V x.ofLp y))
    (ζ : Space h) (U : UnitAddTorus (Fin (h+1)) → ℂ)
    (hU : ∀ z, U z=∑ j∈I, c j • ∑ C, (P j C).value (joinSpace (fromTorus 1 (angularPart z)) (tiltOffset ζ z))) :
    ∀ M T, sampledSpectrum p l K ζ M T U ≤
      (1+(h:ℝ))^l*(2*((2:ℝ)^(h+1)*((2/(K:ℝ))^h*(2/(V:ℝ)))*(∑ C, (∑ j∈I, c j*A j C)^2))) := by
  let G (C : GridCell h K V) := ChartTensor.weightedSum I c (fun j ↦ P j C)
  let F := ChartTensor.weightedSum univ (fun _ ↦ 1) G
  have he (z : Space (h+1)) : F.value z=∑ C, (G C).value z := by simp [F,ChartTensor.weightedSum_value]
  have hu : U=fun z ↦ tensorProfile F.terms F.angle F.offset (fromTorus 1 (angularPart z)) (tiltOffset ζ z) := by
    funext z
    let x := fromTorus 1 (angularPart z)
    let y := tiltOffset ζ z
    have hf : F.value (joinSpace x y)=tensorProfile F.terms F.angle F.offset x y := by simp only [ChartTensor.value,tensorChart,head_joinSpace,last_joinSpace]
    rw [hU,← hf,he]
    simp only [G,ChartTensor.weightedSum_value,Finset.smul_sum]
    rw [sum_comm]
  intro M T
  rw [hu]
  apply (sampled_tensor_energy F.terms F.angle F.offset F.support (fun i ↦ (F.smooth i).continuous) F.periodic ζ p l
    (by exact_mod_cast NeZero.pos K) M T).trans
  apply mixed_grid_energy F.terms F.angle F.offset p l F.support (fun i _ ↦ F.smooth i) (fun i _ ↦ F.periodic i)
    (fun C ↦ (G C).value) (fun C ↦ (G C).smooth_value) (funext he)
  intro w hw b hb C
  refine ⟨(G C).mixedWord_periodic w b,fun x hx ↦ (G C).mixedWord_zero w b hx,?_⟩
  let v := mixedWord w b
  have hDerivative (z : Space (h+1)) :
      wordJet v (G C).value z=∑ j∈I, c j • wordJet v (P j C).value z := by
    rw [show (G C).value=fun z ↦ ∑ j∈I, c j • (P j C).value z from funext (fun z ↦ ChartTensor.weightedSum_value I c (fun j ↦ P j C) z)]
    rw [wordJet_sum I (fun j z ↦ c j • (P j C).value z) (fun j _ ↦ ((c j) • ContinuousLinearMap.id ℝ ℂ).contDiff.comp (P j C).smooth_value)]
    apply sum_congr rfl; intro j _; rw [wordJet_smul v _ (P j C).smooth_value]
  constructor
  · intro x y
    rw [hDerivative,Finset.mul_sum]
    apply (norm_sum_le ..).trans
    apply sum_le_sum; intro j hj
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc j hj)]
    exact (mul_le_mul_of_nonneg_left (hp j hj C w hw b hb x y).1 (hc j hj)).trans_eq (by ring)
  · intro x y hz; contrapose! hz
    rw [hDerivative]; apply sum_eq_zero
    intro j hj; rw [not_ne_iff.mp (fun H ↦ hz ((hp j hj C w hw b hb x y).2 H)),smul_zero]

end ShallowSobolev
