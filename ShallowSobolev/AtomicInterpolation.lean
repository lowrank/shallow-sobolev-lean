module

public import ShallowSobolev.FiniteConeTest
import Mathlib.Data.Int.Lemmas

/-! # Moving an arbitrary character into the Fourier cone at finitely many nodes

A univariate interpolation factor uses only nonzero multiples of a chosen
stride in the offset coordinate. Its supremum norm is at most one. This
allows unbounded signed neuron coefficients to be handled by spatial duality.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus
open scoped InnerProductSpace ComplexConjugate Real

namespace ShallowSobolev

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem mFourier_mean {d : ℕ} (n : Fin d → ℤ) :
    (∫ x, mFourier n x ∂torusMeasure d) = if n=0 then 1 else 0 := by
  change (∫ x : UnitAddTorus (Fin d), mFourier n x) = _
  have he := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 n
  simpa only [mFourierLp,ContinuousMap.inner_toLp,mFourier_zero,ContinuousMap.one_apply,map_one,mul_one,eq_comm (a := (0 : Fin d → ℤ))] using he

theorem poly_spectrum {d : ℕ} {ι : Type*} (I : Finset ι) (f : ι → Fin d → ℤ)
    (a : ι → ℂ) : ∃ c : (Fin d → ℤ) → ℂ, ∀ x,
      torusPolynomial (I.image f) c x = ∑ j ∈ I, a j*mFourier (f j) x := by
  classical
  let c (n : Fin d → ℤ) := ∑ j ∈ I.filter (fun j ↦ f j=n), a j
  refine ⟨c,fun x ↦ ?_⟩
  rw [torusPolynomial_apply,← sum_fiberwise_of_maps_to (fun j hj ↦ mem_image_of_mem f hj)
    (fun j ↦ a j*mFourier (f j) x)]
  apply sum_congr rfl; intro n _
  simp only [c,Finset.sum_mul]
  exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]

private theorem poly_mean {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (∫ x, torusPolynomial S c x ∂torusMeasure d)=if 0∈S then c 0 else 0 := by
  classical
  let : IsProbabilityMeasure (torusMeasure d) := by dsimp [torusMeasure]; infer_instance
  simp only [torusPolynomial_apply]
  rw [integral_finsetSum _ (fun n _ ↦ ((mFourier n).continuous.integrable_of_hasCompactSupport
    (μ := torusMeasure d) (HasCompactSupport.of_compactSpace _)).const_mul (c n))]
  simp [integral_const_mul,mFourier_mean,Finset.sum_ite_eq',mul_ite]

private def strideFrequency {h M : ℕ} (D : ℕ) (i : Fin M) (t : Fin (h+1)) : ℤ :=
  if t=Fin.last h then (D:ℤ)*i.val else 0

private theorem stride_injective {h M D : ℕ} (hD : 0<D) :
    Function.Injective (strideFrequency (h := h) (M := M) D) := by
  intro i j he
  have ha := congrFun he (Fin.last h)
  simp only [strideFrequency,ite_true] at ha
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ (show (D:ℤ)≠0 by exact_mod_cast hD.ne') ha

theorem node_spectrum {d M N : ℕ} (f : Fin M → Fin d → ℤ)
    (y : Fin N → UnitAddTorus (Fin d)) :
    let S := (univ : Finset (Fin M × Fin M)).image (fun z ↦ f z.1-f z.2)
    ∃ c : (Fin d → ℤ) → ℂ, ∀ x, torusPolynomial S c x=(nodePolynomial f y x:ℂ) := by
  obtain ⟨A,hA⟩ := nodePolynomial_spectrum f y
  obtain ⟨c,hc⟩ := poly_spectrum (univ : Finset (Fin M × Fin M)) (fun z ↦ f z.1-f z.2) (fun z ↦ A z.1 z.2)
  exact ⟨c, fun x ↦ (hc x).trans (by rw [Fintype.sum_prod_type,hA x])⟩

/-- A bounded trigonometric polynomial with no constant term, equal to one
on the prescribed nodes. The Fourier support lies among the nonzero
differences of the supplied frequencies. -/
theorem node_interpolation {d M N : ℕ} (f : Fin M → Fin d → ℤ)
    (hf : Function.Injective f) (y : Fin N → UnitAddTorus (Fin d)) (hM : 0<M) (hN : 2*N≤M) :
    let S := ((univ : Finset (Fin M × Fin M)).image (fun z ↦ f z.1-f z.2)).erase 0
    ∃ c : (Fin d → ℤ) → ℂ, (∀ x, ‖torusPolynomial S c x‖ ≤ 1) ∧
      ∀ j, torusPolynomial S c (y j)=1 := by
  classical
  let P := nodePolynomial f y
  let S := (univ : Finset (Fin M × Fin M)).image (fun z ↦ f z.1-f z.2)
  let μ := torusMeasure d
  let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let m := ∫ x, P x ∂μ
  let i : Fin M := ⟨0,hM⟩
  have hS : 0∈S := mem_image.mpr ⟨(i,i),mem_univ _,sub_self _⟩
  have hi := (nodePolynomial_continuous f y).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hm : 1/2≤m := by
    have h := nodePolynomial_deficit f hf y hM
    change (∫ x, 1-P x ∂μ) ≤ (N:ℝ)/M at h
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at h
    have hNM : (N:ℝ)/(M:ℝ)≤1/2 := by
      rw [div_le_iff₀ (by exact_mod_cast hM)]; have ht : 2*(N:ℝ)≤M := by exact_mod_cast hN
      linarith
    dsimp [m]; linarith
  have hmp : 0<m := by linarith
  obtain ⟨a,ha⟩ := node_spectrum f y
  have ha0 : a 0 = (m:ℂ) := by
    rw [← show (∫ x, torusPolynomial S a x ∂torusMeasure d)=a 0 by rw [poly_mean,ite_eq_left hS]]
    simp_rw [show ∀ x, torusPolynomial S a x=(P x:ℂ) from ha]
    exact integral_complex_ofReal
  let c (n : Fin d → ℤ) := -(m:ℂ)⁻¹*a n
  have he (x : UnitAddTorus (Fin d)) : torusPolynomial (S.erase 0) c x = ((1-P x/m:ℝ):ℂ) := by
    have hd := Finset.sum_erase_add (s := S) (fun n ↦ a n*mFourier n x) hS
    rw [← torusPolynomial_apply S a,ha x] at hd
    simp only [mFourier_zero,ContinuousMap.one_apply,mul_one,ha0] at hd
    rw [torusPolynomial_apply]
    simp only [c,mul_assoc,← Finset.mul_sum,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]
    rw [show (∑ n ∈ S.erase 0, a n*mFourier n x) = (P x:ℂ)-m by linear_combination hd]
    field_simp [show (m:ℂ) ≠ 0 by exact_mod_cast hmp.ne']
    ring
  refine ⟨c, fun x ↦ ?_, fun j ↦ ?_⟩
  · rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hb := nodePolynomial_bounds f y hM x
    change 0 ≤ P x ∧ P x ≤ 1 at hb
    have hdiv : P x/m ≤ 2 := (div_le_iff₀ hmp).mpr (by linarith [hb.2])
    constructor <;> linarith [div_nonneg hb.1 hmp.le]
  · rw [he]; simp [P,nodePolynomial_vanishes]

/-- Stride sufficient to move every nonzero offset difference into the cone. -/
def coneStride {h : ℕ} (L : ℕ) (v : Fin (h+1) → ℤ) : ℕ :=
  2+(∑ i : Fin h, (v i.castSucc).natAbs)+2*L+2+(v (Fin.last h)).natAbs

private theorem stride_geometry {h M L : ℕ} (v : Fin (h+1) → ℤ) (i j : Fin M) (hij : i≠j) :
    let D := coneStride L v
    let w := v+(strideFrequency (h := h) D i-strideFrequency (h := h) D j)
    inTestCone L w ∧ 1+(w (Fin.last h)).natAbs ≤ (M+2)*D := by
  let D := coneStride L v
  let a := v (Fin.last h)
  let b : ℤ := (D:ℤ)*((i.val:ℤ)-j.val)
  have hb : b.natAbs=D*((i.val:ℤ)-j.val).natAbs := by simp [b,Int.natAbs_mul]
  have hd : 0<((i.val:ℤ)-j.val).natAbs := Int.natAbs_sub_pos_iff.mpr (fun eq ↦ hij (Fin.ext (by exact_mod_cast eq)))
  have hl : D≤b.natAbs := by rw [hb]; exact Nat.le_mul_of_pos_right D hd
  have hu : b.natAbs≤D*M := by
    rw [hb]; exact Nat.mul_le_mul_left _ (Int.natAbs_coe_sub_coe_le_of_le i.isLt.le j.isLt.le)
  have hu' := Int.natAbs_add_le a b
  have hl' : b.natAbs ≤ (a+b).natAbs + a.natAbs := by
    simpa only [add_sub_cancel_left] using Int.natAbs_sub_le (a+b) a
  have hlast : (v+(strideFrequency (h := h) D i-strideFrequency (h := h) D j)) (Fin.last h) = a+b := by
    simp only [Pi.add_apply,Pi.sub_apply,strideFrequency,ite_true,a,b,mul_sub]
  have hfirst (t : Fin h) :
      (v+(strideFrequency (h := h) D i-strideFrequency (h := h) D j)) t.castSucc=v t.castSucc := by
    simp [strideFrequency,Fin.castSucc_ne_last]
  change inTestCone L (v+(strideFrequency (h := h) D i-strideFrequency (h := h) D j)) ∧
    1+((v+(strideFrequency (h := h) D i-strideFrequency (h := h) D j) : Fin (h+1) → ℤ) (Fin.last h)).natAbs ≤ (M+2)*D
  simp only [inTestCone,hfirst,hlast]
  have hsize : D = 2+(∑ i : Fin h, (v i.castSucc).natAbs)+2*L+2+a.natAbs := rfl
  constructor
  · omega
  · rw [Nat.add_mul,Nat.mul_comm M D]; omega

/-- Every character coincides at the nodes with a polynomial supported in
the Fourier cone. Its total squared coefficient mass is at most one and
its largest offset index is controlled by the number of nodes and the
original frequency. -/
theorem atomic_cone_interpolation {h N : ℕ} (L : ℕ) (v : Fin (h+1) → ℤ)
    (y : Fin N → UnitAddTorus (Fin (h+1))) :
    ∃ (S : Finset (Fin (h+1) → ℤ)) (c : (Fin (h+1) → ℤ) → ℂ),
      (∀ n ∈ S, inTestCone L n ∧ 1+(n (Fin.last h)).natAbs ≤ (2*N+3)*coneStride L v) ∧
      (∑ n ∈ S, ‖c n‖^2) ≤ 1 ∧ ∀ j, torusPolynomial S c (y j)=mFourier v (y j) := by
  classical
  let M := 2*N+1
  let f : Fin M → Fin (h+1) → ℤ := strideFrequency (coneStride L v)
  have hD : 0<coneStride L v := by dsimp [coneStride]; omega
  let A := ((univ : Finset (Fin M × Fin M)).image (fun z ↦ f z.1-f z.2)).erase 0
  obtain ⟨a,ha,hay⟩ := node_interpolation f (stride_injective hD) y (by dsimp [M]; omega) (by dsimp [M]; omega)
  let S := A.image (fun n ↦ v+n)
  obtain ⟨c,hc⟩ := poly_spectrum A (fun n ↦ v+n) a
  have he (x : UnitAddTorus (Fin (h+1))) :
      torusPolynomial S c x=mFourier v x*torusPolynomial A a x := by
    rw [hc,torusPolynomial_apply,Finset.mul_sum]
    apply sum_congr rfl; intro n _; rw [mFourier_add]; ring
  refine ⟨S,c,?_,?_,fun j ↦ by rw [he,hay j,mul_one]⟩
  · intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨hnz,hw⟩ := mem_erase.mp hw
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hw
    have hij : i≠j := by rintro rfl; exact hnz (sub_self _)
    exact stride_geometry v i j hij
  · let μ := torusMeasure (h+1)
    let : IsProbabilityMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
    rw [← torusPolynomial_energy]
    apply le_trans _ (show (∫ _ : UnitAddTorus (Fin (h+1)), (1:ℝ) ∂μ)=1 by simp).le
    apply integral_mono (((torusPolynomial S c).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const 1)
    intro x
    have hs : ‖mFourier v x‖=1 := by simp [mFourier,fourier_apply,norm_prod]
    change ‖torusPolynomial S c x‖^2 ≤ 1
    rw [he,norm_mul,hs,one_mul]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (ha x) 2

end ShallowSobolev
