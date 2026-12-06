module

public import ShallowSobolev.CommonGrid
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Periodizing an interpolant across the offset seam

A kernel supported within one third of the cell center fits strictly inside
a fundamental interval. Every derivative agrees locally with a translate
of the original derivative. The periodic Fourier coefficients are exactly
the already bounded continuous Fourier transform at the offset lattice.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace ShallowSobolev

theorem localOffset_periodic (a : ℝ) : Function.Periodic (localOffset a) 1 := by
  intro y
  unfold localOffset
  rw [show y+1-a+1/2 = (y-a+1/2)+1 by ring,Int.floor_add_one,Int.cast_add,Int.cast_one]; ring

def periodicCell (a : ℝ) (f : ℝ → ℝ) : UnitAddCircle → ℝ :=
  ((localOffset_periodic a).comp f).lift

theorem periodicCell_apply (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicCell a f (x:UnitAddCircle)=f (localOffset a x) := rfl

private theorem copy_zero {a : ℝ} {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo (a-1/3) (a+1/3))
    {x : ℝ} (hx : 1/3≤|x-a|) : f x=0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hb := hf h
  exact (not_lt_of_ge hx) (abs_lt.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩)

private theorem locally_one_copy {a : ℝ} {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo (a-1/3) (a+1/3))
    (x : ℝ) :
    (fun y ↦ f (localOffset a y)) =ᶠ[𝓝 x] fun y ↦ f (y-⌊x-a+1/2⌋) := by
  let j := ⌊x-a+1/2⌋
  filter_upwards [Ioo_mem_nhds (show x-1/12<x by linarith) (show x<x+1/12 by linarith)] with y hy
  let i := ⌊y-a+1/2⌋
  change f (y-i)=f (y-j)
  by_cases hi : i=j
  · rw [hi]
  · have hjx : |x-(j:ℝ)-a|≤1/2 := localOffset_centered a x
    have hiy : |y-(i:ℝ)-a|≤1/2 := localOffset_centered a y
    have hc : 1≤|(i:ℝ)-(j:ℝ)| := by
      exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hi)) : 1 ≤ |i-j|)
    have hjy : |y-(j:ℝ)-a| ≤ 7/12 := abs_le.mpr ⟨by linarith [(abs_le.mp hjx).1,hy.1],
      by linarith [(abs_le.mp hjx).2,hy.2]⟩
    have he : (i:ℝ)-(j:ℝ) = (y-j-a)-(y-i-a) := by ring
    have ht := abs_sub (y-(j:ℝ)-a) (y-(i:ℝ)-a)
    rw [← he] at ht
    rw [copy_zero hf (by linarith),copy_zero hf (by linarith)]

theorem periodicCell_smooth {a : ℝ} {f : ℝ → ℝ} (hg : ContDiff ℝ ∞ f)
    (hf : tsupport f ⊆ Ioo (a-1/3) (a+1/3)) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ periodicCell a f y) := by
  rw [contDiff_iff_contDiffAt]; intro x
  exact (hg.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq (locally_one_copy hf x)

theorem periodicCell_support_lift {a : ℝ} {f : ℝ → ℝ}
    (hs : tsupport f ⊆ Ioo (a-1/3) (a+1/3)) (y : ℝ)
    (hy : y∈tsupport (fun t : ℝ ↦ periodicCell a f t)) : localOffset a y∈tsupport f := by
  by_contra h
  have hd : Filter.Tendsto (fun t : ℝ ↦ t-⌊y-a+1/2⌋) (𝓝 y) (𝓝 (localOffset a y)) :=
    (continuous_id.sub continuous_const).continuousAt
  have he := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hd
  exact (notMem_tsupport_iff_eventuallyEq.mpr ((locally_one_copy hs y).trans he)) hy

theorem periodicCell_continuous {a : ℝ} {f : ℝ → ℝ} (hg : ContDiff ℝ ∞ f)
    (hf : tsupport f ⊆ Ioo (a-1/3) (a+1/3)) : Continuous (periodicCell a f) :=
  continuous_coinduced_dom.mpr (periodicCell_smooth hg hf).continuous

theorem periodicCell_derivative {a : ℝ} {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo (a-1/3) (a+1/3))
    (b : ℕ) (x : ℝ) :
    iteratedDeriv b (fun y : ℝ ↦ periodicCell a f y) x=iteratedDeriv b f (localOffset a x) := by
  change iteratedDeriv b (fun y ↦ f (localOffset a y)) x = _
  rw [Filter.EventuallyEq.iteratedDeriv_eq b (locally_one_copy hf x),iteratedDeriv_comp_sub_const]; rfl

theorem periodicCell_coefficient {a : ℝ} {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo (a-1/3) (a+1/3)) (m : ℤ) :
    fourierCoeff (fun t ↦ (periodicCell a f t:ℂ)) m = offsetCoefficient f (-2*Real.pi*m) := by
  let l := a-1/2
  let r := a+1/2
  have hlr : l≤r := by dsimp [l,r]; linarith
  have hper (t : ℝ) (ht : t∈Icc l r) : periodicCell a f t = f t := by
    rw [periodicCell_apply]
    rcases lt_or_eq_of_le ht.2 with h|he
    · have hz : ⌊t-a+1/2⌋=0 := Int.floor_eq_zero_iff.mpr
        ⟨by dsimp only [l] at ht; linarith [ht.1],by dsimp only [r] at h; linarith⟩
      simp only [localOffset,hz,Int.cast_zero,sub_zero]
    · subst t
      have hfloor : ⌊r-a+1/2⌋=1 := by rw [show r-a+1/2=1 by dsimp only [r]; ring]; norm_num
      rw [localOffset,hfloor,Int.cast_one,copy_zero hf (by dsimp only [r]; rw [abs_of_nonpos (by linarith)]; linarith),
        copy_zero hf (by dsimp only [r]; rw [abs_of_nonneg (by linarith)]; linarith)]
  rw [fourierCoeff_eq_intervalIntegral _ _ l]
  simp only [div_one,one_smul,smul_eq_mul]
  rw [show l+1=r by dsimp only [l,r]; ring,intervalIntegral.integral_of_le hlr,offsetCoefficient]
  let g (t : ℝ) := offsetCharacter (-2*Real.pi*m) t*(f t:ℂ)
  have hcut : (∫ t in Ioc l r, g t)=∫ t, g t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : f t=0 := copy_zero hf (by
      by_contra! h; apply ht
      exact ⟨by dsimp only [l]; linarith [(abs_lt.mp h).1],by dsimp only [r]; linarith [(abs_lt.mp h).2]⟩)
    simp [g,hz]
  rw [← hcut]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change fourier (-m) (t:UnitAddCircle)*(periodicCell a f t:ℂ) = g t
  rw [hper t (Ioc_subset_Icc_self ht),fourier_coe_apply]
  dsimp only [g,offsetCharacter]; congr 2; push_cast; ring

end ShallowSobolev
