module

public import ShallowSobolev.GridFourier
public import ShallowSobolev.TorusResponse
public import ShallowSobolev.PeriodicExtension

/-! # The common nodal test at a fixed slope

The same offset kernels are used for all carriers. A carrier may use a
different polynomial on each cell. The interpolation equalities give an
exact zero at every reflected network node even when coefficients are large.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped InnerProductSpace Real ContDiff

namespace ShallowSobolev

def angularPart {h : ℕ} (x : UnitAddTorus (Fin (h+1))) : UnitAddTorus (Fin h) :=
  fun i ↦ x i.castSucc

def tiltOffset {h : ℕ} (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  centeredPosition (x (Fin.last h))+⟪ζ,fromTorus 1 (angularPart x)⟫_ℝ

def tiltedPoint {h : ℕ} (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) : UnitAddTorus (Fin (h+1)) :=
  angleOffset (angularPart x) ((tiltOffset ζ x:ℝ):UnitAddCircle)

def gridDifference {h K V : ℕ} [NeZero K] [NeZero V] (κ : GridCell h K V → ℝ → ℝ)
    (P : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℝ) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  ∑ i : Fin h → ZMod K, angularPartition i (fromTorus 1 (angularPart x))*
    ∑ v : ZMod V, P (i,v) (tiltedPoint ζ x) *
      (gridPartition V v (tiltOffset ζ x)-periodicCell (offsetCenter v) (κ (i,v)) (tiltOffset ζ x))

def gridTest {h K V : ℕ} [NeZero K] [NeZero V] (κ : GridCell h K V → ℝ → ℝ)
    (P : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℝ)
    (b : UnitAddTorus (Fin h) → ℝ) (q : ℕ) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  b (angularPart x)*(fourier (q:ℤ) (x (Fin.last h))).re*gridDifference κ P ζ x

private theorem all_offset_bounds {V : ℕ} [NeZero V] (y : ℝ) {A : ℝ} (hA : 0≤A)
    (κ : ZMod V → ℝ → ℝ)
    (hs : ∀ v, tsupport (κ v) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter v)) ⁻¹' Ioo (-1:ℝ) 1)
    (hb : ∀ v u, |κ v u|≤A) :
    ∑ v : ZMod V, |gridPartition V v y - periodicCell (offsetCenter v) (κ v) y| ≤ 1+2*A := by
  classical
  let S := gridNeighbours V y
  let f (v : ZMod V) := periodicCell (offsetCenter v) (κ v) y
  have hz (v : ZMod V) (hv : v∉S) : f v=0 := by
    change κ v (localOffset (offsetCenter v) y)=0
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hv (localOffset_neighbour v y (abs_lt.mpr (hs v ht)))
  have hsum : ∑ v : ZMod V, |f v|≤2*A := by
    calc
      _ = ∑ v ∈ S, |f v| := (sum_subset (subset_univ S) (fun v _ hv ↦ by rw [hz v hv,abs_zero])).symm
      _ ≤ ∑ _ ∈ S, A := sum_le_sum fun v _ ↦ hb v _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast gridNeighbours_card V y) hA
  calc
    _ ≤ ∑ v : ZMod V, (gridPartition V v y + |f v|) := sum_le_sum fun v _ ↦
      (abs_sub ..).trans_eq (by rw [abs_of_nonneg (gridPartition_nonneg ..)])
    _ ≤ _ := by rw [sum_add_distrib,gridPartition_sum]; linarith

theorem gridDifference_bound {h K V : ℕ} [NeZero K] [NeZero V]
    (κ : GridCell h K V → ℝ → ℝ) {A : ℝ} (hA : 0≤A)
    (hs : ∀ C, tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1)
    (hb : ∀ C u, |κ C u|≤A) (P : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℝ)
    (hP : ∀ C x, |P C x|≤1) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    |gridDifference κ P ζ x| ≤ 1+2*A := by
  unfold gridDifference
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i : Fin h → ZMod K, angularPartition i (fromTorus 1 (angularPart x))*(1+2*A) := by
      apply sum_le_sum; intro i _
      rw [abs_mul,abs_of_nonneg (angularPartition_nonneg ..)]
      apply mul_le_mul_of_nonneg_left _ (angularPartition_nonneg ..)
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (all_offset_bounds (tiltOffset ζ x) hA (fun v ↦ κ (i,v)) (fun v ↦ hs (i,v)) (fun v ↦ hb (i,v)))
      apply sum_le_sum; intro v _
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hP ..)
    _ = _ := by rw [← sum_mul,angularPartition_sum,one_mul]

/-- Smooth cell kernels with their scale-dependent Fourier and derivative
estimates, giving one nodal annihilator for every choice of carrier and
bounded cell factors. Constants are independent of the slope and network. -/
theorem fixed_slope_grid_test (R : ℕ) :
    ∃ (A : ℕ → ℝ) (B : ℝ), (∀ r, 0≤A r) ∧ 0≤B ∧
    ∀ {h K V n : ℕ} [NeZero K] [NeZero V], 3≤V → ∀ (ζ : Space h) (G : Network (h+1) n),
      let θ := fun j ↦ (fromTorus 1 (angularPart (networkNodes G j))).ofLp
      let y := fun j ↦ tiltOffset ζ (networkNodes G j)
      ∃ κ : GridCell h K V → ℝ → ℝ,
        (∀ C, let M := (cellNodes θ y C).card
          ContDiff ℝ ∞ (κ C) ∧ tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1 ∧
          (M=0 → κ C=0) ∧ (∀ r u, |iteratedDeriv r (κ C) u|≤A r*((V:ℝ)*M)^r) ∧
          ∀ m : ℤ, ‖fourierCoeff (fun t ↦ (periodicCell (offsetCenter C.2) (κ C) t:ℂ)) m‖ ≤
            (B/V)*min 1 ((|-2*Real.pi*m|/V)^R)) ∧
        ∀ (P : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℝ) (b : UnitAddTorus (Fin h) → ℝ) (q : ℕ),
          (∀ j, gridTest κ P b q ζ (networkNodes G j)=0) ∧
          ((∀ C x, |P C x|≤1) → (∀ t, |b t|≤1) → ∀ x, |gridTest κ P b q ζ x|≤1+2*A 0) := by
  obtain ⟨A,B,hA,hB,H⟩ := common_grid_interpolation R
  refine ⟨A,B,hA,hB,?_⟩
  intro h K V n _ _ hV ζ G
  let θ := fun j ↦ (fromTorus 1 (angularPart (networkNodes G j))).ofLp
  let y := fun j ↦ tiltOffset ζ (networkNodes G j)
  obtain ⟨κ,hκ,hn⟩ := H (K := K) hV θ y
  refine ⟨κ,fun C ↦ ⟨(hκ C).1,(hκ C).2.1,(hκ C).2.2.1,(hκ C).2.2.2.2.1,fun m ↦ ?_⟩,fun P b q ↦ ⟨?_,?_⟩⟩
  · have hs : tsupport (κ C) ⊆ Ioo (offsetCenter C.2-1/3) (offsetCenter C.2+1/3) := by
      intro u hu
      have hc := (hκ C).2.1 hu
      change -1<(V:ℝ)*(u-offsetCenter C.2) ∧ (V:ℝ)*(u-offsetCenter C.2)<1 at hc
      have hv' : (3:ℝ)≤V := by exact_mod_cast hV
      constructor <;> by_contra! h' <;> nlinarith [hc.1,hc.2]
    rw [periodicCell_coefficient hs]; exact (hκ C).2.2.2.2.2 _
  · intro j
    have hz : gridDifference κ P ζ (networkNodes G j)=0 := by
      unfold gridDifference
      apply sum_eq_zero; intro i _
      rw [Finset.mul_sum]; apply sum_eq_zero; intro v _
      rw [mul_left_comm,periodicCell_apply]
      change _ * (angularPartition i (θ j)*(gridPartition V v (y j)-κ (i,v) (localOffset (offsetCenter v) (y j))))=0
      rw [hn (i,v) j,mul_zero]
    rw [gridTest,hz,mul_zero]
  · intro hP hb x
    rw [gridTest,abs_mul,abs_mul]
    have hc : |(fourier (q:ℤ) (x (Fin.last h))).re|≤1 := (Complex.abs_re_le_norm _).trans (by simp [fourier_apply])
    apply (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans hc)).trans
    apply gridDifference_bound κ (hA 0) (fun C ↦ (hκ C).2.1) _ P hP
    intro C u
    simpa only [iteratedDeriv_zero,pow_zero,mul_one] using (hκ C).2.2.2.2.1 0 u

end ShallowSobolev
