module

public import ShallowSobolev.DirectionalJet
public import ShallowSobolev.GridDecay
public import ShallowSobolev.GridVolume
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Mixed derivatives of the masked interpolation cell

A direction has angular size at most the angular mesh width and offset
size at most the reciprocal interpolation cost. After this rescaling
the light-cell derivative bounds are uniform. On a heavy cell the
additional factor is the distance-to-center bound raised to the mask
order less the number of derivatives.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped InnerProductSpace Real ContDiff

namespace ShallowSobolev

def chartHead (h : ℕ) : Space (h+1) →L[ℝ] Space h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin h ↦ x i.castSucc)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def chartLast (h : ℕ) : Space (h+1) →L[ℝ] ℝ := PiLp.proj 2 _ (Fin.last h)

def cellDirections (h : ℕ) (K L : ℝ) : Set (Space (h+1)) :=
  {v | ‖v‖≤K⁻¹ ∧ ‖chartHead h v‖≤K⁻¹ ∧ ‖chartLast h v‖≤L⁻¹}

theorem grid_mask_derivatives (h R t : ℕ) : ∃ A : ℝ, 0≤A ∧
    ∀ {K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q], K≤D*Q →
    ∀ (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q : ℕ), q≤K →
    ∀ (x : Space (h+1)) (δ : ℝ), 0≤δ → δ≤1 →
    (δ=1 ∨ C∈F ∧ C∈adjacentCells K (D*Q) (fun i : Fin h ↦ x i.castSucc) (x (Fin.last h)) ∧
      4*Real.pi*(h+1:ℕ)^2*(q:ℝ)/(K:ℝ)≤δ) →
    ∀ b≤t, ‖iteratedFDeriv ℝ b (fun z ↦ gridMask (q/boxDenominator (h+1) R) R F (gridClass D Q C.2) (toTorus 1 z)) x‖
      ≤ (A*δ^(R-t))*(K:ℝ)^b := by
  choose E hE HE using fun b ↦ nodePolynomial_power_flatness R b
  let T := 4*Real.pi*(h+1:ℕ)
  have hT : 1≤T := by dsimp [T]; push_cast; nlinarith [Real.pi_gt_three,mul_nonneg Real.pi_pos.le (Nat.cast_nonneg h)]
  have ht₀ := zero_le_one.trans hT
  have hs₀ : 0≤∑ b ∈ range (t+1), E b := sum_nonneg fun i _ ↦ hE i
  let A := (∑ b ∈ range (t+1), E b)*T^t
  have hA : 0≤A := mul_nonneg (sum_nonneg fun i _ ↦ hE i) (pow_nonneg (zero_le_one.trans hT) _)
  refine ⟨A,hA,?_⟩
  intro K D Q _ _ _ hKV F C q hq x δ hδ hδ' hc b hb
  let m := q/boxDenominator (h+1) R
  let z := gridClass D Q C.2
  let f := gridBoxFrequency (h+1) m
  let Y := groupCenters F z
  let W := 2*Real.pi*(h+1:ℕ)*(q:ℝ)
  have hw : 0≤W := by dsimp [W]; positivity
  have hK : 0<(K:ℝ) := by exact_mod_cast NeZero.pos K
  have hm : (m:ℝ)≤q := by exact_mod_cast Nat.div_le_self q _
  have hQ (i) : 2*Real.pi*‖latticePoint 1 (f i)‖≤W :=
    (mul_le_mul_of_nonneg_left (gridBoxFrequency_length ..) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity : 0≤((h+1:ℕ):ℝ))) (by positivity : 0≤2*Real.pi)).trans_eq (by ring))
  have H := HE b f Y W hw hQ (by positivity) x δ hδ hδ' (by
    obtain he|⟨hF,hcell,hclose⟩ := hc
    · exact Or.inl he
    · obtain ⟨w,hw₀,hw₁⟩ := grid_center_lift hKV C x hcell
      have hmem : C∈heavyGroup F z := mem_filter.mpr ⟨hF,rfl⟩
      let j := (heavyGroup F z).equivFin ⟨C,hmem⟩
      have hj : Y j=gridCenter C := by simp [Y,groupCenters,j]
      refine Or.inr ⟨j,w,hw₀.trans hj.symm,?_⟩
      exact (mul_le_mul_of_nonneg_left hw₁ (by positivity)).trans ((le_of_eq (by dsimp [W]; ring)).trans hclose))
  have hf : 2*W≤T*K := by
    rw [show 2*W=T*q by dsimp [W,T]; ring]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (zero_le_one.trans hT)
  have he : E b≤∑ j ∈ range (t+1), E j := single_le_sum (fun j _ ↦ hE j) (mem_range.mpr (by omega))
  have hp := pow_le_pow_of_le_one hδ hδ' (show R-t≤R-b by omega)
  calc
    _ ≤ E b*(2*W)^b*δ^(R-b) := H
    _ ≤ (∑ j ∈ range (t+1), E j)*(T*(K:ℝ))^b*δ^(R-t) := by gcongr
    _ ≤ _ := by
      rw [mul_pow]
      dsimp only [A]
      have hT' := pow_le_pow_right₀ hT hb
      calc
        _ = ((∑ j ∈ range (t+1), E j)*T^b*δ^(R-t))*(K:ℝ)^b := by ring
        _ ≤ _ := by gcongr

theorem phase_derivative_bound {d : ℕ} (u x : Space d) (b : ℕ) :
    ‖iteratedFDeriv ℝ b (charFun (Measure.dirac u)) x‖≤‖u‖^b := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [iteratedFDeriv_charFun (memLp_dirac (by simp))]
  simp only [integral_dirac,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_exp_ofReal_mul_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
  calc
    _ ≤ ∏ j : Fin b, ‖u‖*‖v j‖ := prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ abs_real_inner_le_norm ..)
    _ = _ := by simp [prod_mul_distrib]

def rawCell {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q R : ℕ) (u : Space (h+1))
    (g : ℝ → ℝ) (x : Space (h+1)) : ℂ :=
  chartCell C.1 (chartHead h x)*charFun (Measure.dirac u) x*
    (gridMask (q/boxDenominator (h+1) R) R F (gridClass D Q C.2) (toTorus 1 x):ℂ)*(g (chartLast h x):ℂ)

/-- This estimate applies both to the periodic interpolant and to the
partition window. The offset scale can depend on the occupancy of the cell. -/
theorem rawCell_jet (h R t : ℕ) (P : ℝ) (hP : 1≤P) : ∃ A : ℝ, 0≤A ∧
    ∀ {K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q], 3≤K → K≤D*Q →
    ∀ (F : Finset (GridCell h K (D*Q))) (C : GridCell h K (D*Q)) (q : ℕ), q≤K →
    ∀ (u x : Space (h+1)), ‖u‖≤P*K →
    ∀ (g : ℝ → ℝ) (L B δ : ℝ), ContDiff ℝ ∞ g → 0<L → 0≤B →
      (∀ b ≤ t, |iteratedDeriv b g (chartLast h x)|≤B*L^b) → 0≤δ → δ≤1 →
      (δ=1 ∨ C∈F ∧ C∈adjacentCells K (D*Q) (fun i : Fin h ↦ x i.castSucc) (x (Fin.last h)) ∧
        4*Real.pi*(h+1:ℕ)^2*(q:ℝ)/(K:ℝ)≤δ) →
    BoundedJets (cellDirections h K L) t x (rawCell F C q R u g) (A*B*δ^(R-t)) := by
  obtain ⟨M,hM,HM⟩ := grid_mask_derivatives h R t
  obtain ⟨A,hA,HA⟩ := chartCell_jet h t
  let Z := (2:ℝ)^t
  refine ⟨Z*(Z*(Z*A*P^t)*M),by dsimp [Z]; positivity,?_⟩
  intro K D Q _ _ _ hK hKV F C q hq u x hu g L B δ hg hL hB hgj hδ hδ' hc
  let T := cellDirections h K L
  let μ (z : Space (h+1)) := gridMask (q/boxDenominator (h+1) R) R F (gridClass D Q C.2) (toTorus 1 z)
  have hμ : ContDiff ℝ ∞ μ := (nodePolynomial_chart_smooth ..).pow R
  have hU : ContDiff ℝ ∞ (charFun (Measure.dirac u)) := contDiff_charFun' (fun _ ↦ memLp_dirac (by simp))
  have hk : 0<(K:ℝ) := by exact_mod_cast NeZero.pos K
  have H₁ := boundedJets_comp T t x (chartHead h) (chartCell_smooth C.1) hk
    (fun _ hv ↦ hv.2.1) (fun b hb ↦ HA hK C.1 b hb _)
  let Id := ContinuousLinearMap.id ℝ (Space (h+1))
  have H₂ : BoundedJets T t x (charFun (Measure.dirac u)) (P^t) := by
    apply boundedJets_comp T t x Id hU hk (fun _ hv ↦ hv.1)
    intro b hb
    apply (phase_derivative_bound u _ b).trans
    calc
      _ ≤ (P*K)^b := pow_le_pow_left₀ (norm_nonneg _) hu _
      _ ≤ _ := by rw [mul_pow]; gcongr
  have H₃' : BoundedJets T t x μ (M*δ^(R-t)) := boundedJets_comp T t x Id hμ hk
    (fun _ hv ↦ hv.1) (HM hKV F C q hq x δ hδ hδ' hc)
  have H₃ : BoundedJets T t x (fun y ↦ (μ y:ℂ)) (M*δ^(R-t)) := by
    intro w hw hv
    change ‖wordJet w (Complex.ofRealCLM ∘ μ) x‖≤_
    rw [wordJet_comp_left w _ hμ]; simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using H₃' w hw hv
  have H₄' := boundedJets_comp T t x (chartLast h) hg hL (fun _ hv ↦ hv.2.2)
    (fun b hb ↦ by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hgj b hb)
  have H₄ : BoundedJets T t x (fun y ↦ (g (chartLast h y):ℂ)) B := by
    intro w hw hv
    change ‖wordJet w (Complex.ofRealCLM ∘ (g ∘ chartLast h)) x‖≤_
    rw [wordJet_comp_left w _ (hg.comp (chartLast h).contDiff)]
    simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using H₄' w hw hv
  have HS₁ := (chartCell_smooth C.1).comp (chartHead h).contDiff
  have HS₃ := Complex.ofRealCLM.contDiff.comp hμ
  have HS₄ := Complex.ofRealCLM.contDiff.comp (hg.comp (chartLast h).contDiff)
  have W₁ := boundedJets_mul HS₁ hU hA (pow_nonneg (zero_le_one.trans hP) _) H₁ H₂
  have W₂ := boundedJets_mul (HS₁.mul hU) HS₃ (by positivity) (by positivity) W₁ H₃
  have W₃ := boundedJets_mul ((HS₁.mul hU).mul HS₃) HS₄ (by positivity) hB W₂ H₄
  convert W₃ using 1
  · rfl
  · dsimp [Z]; ring

end ShallowSobolev
