module

public import ShallowSobolev.Problem
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # From individual hyperplanes to a network test

In angular coordinates a hyperplane has at most 2^(d+1) nodes after reflection
in each coordinate and simultaneous translation by a half period. Neurons with
zero input weight or with a hyperplane missing the ball contribute polynomials.
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace ShallowSobolev

def Neuron.toLp {d : ℕ} (v : Neuron d) (k : ℕ) : Target d :=
  Network.toLp (fun _ : Fin 1 ↦ v) k

theorem Neuron.coeFn_toLp {d : ℕ} (v : Neuron d) (k : ℕ) :
    v.toLp k =ᵐ[ballVolume d] v.eval k :=
  (Network.coeFn_toLp (fun _ : Fin 1 ↦ v) k).trans
    (.of_forall fun x ↦ by simp [Network.eval])

private theorem network_eq_sum {d n : ℕ} (N : Network d n) (k : ℕ) :
    N.toLp k = ∑ i, (N i).toLp k := by
  apply Lp.ext
  have h := Filter.eventually_all.mpr (fun i ↦ (N i).coeFn_toLp k)
  filter_upwards [N.coeFn_toLp k, Lp.coeFn_fun_finsetSum univ (fun i ↦ (N i).toLp k), h]
    with x h₁ h₂ h₃
  rw [h₁, h₂]
  exact sum_congr rfl fun i _ ↦ (h₃ i).symm

def powerProfile {d : ℕ} (k : ℕ) (u : Space d) (b : ℝ) : Target d :=
  (memLp_ball (f := fun x ↦ (⟪u, x⟫_ℝ + b) ^ k) (by fun_prop) 1).toLp _

theorem powerProfile_ae {d : ℕ} (k : ℕ) (u : Space d) (b : ℝ) :
    powerProfile k u b =ᵐ[ballVolume d] fun x ↦ (⟪u, x⟫_ℝ + b) ^ k :=
  MemLp.coeFn_toLp _

def ridgeProfile {d : ℕ} (k : ℕ) (u : Space d) (b : ℝ) : Target d :=
  (Neuron.mk 1 u (-b)).toLp k

theorem ridgeProfile_ae {d : ℕ} (k : ℕ) (u : Space d) (b : ℝ) :
    ridgeProfile k u b =ᵐ[ballVolume d] fun x ↦ max (⟪u, x⟫_ℝ - b) 0 ^ k :=
  ((Neuron.mk 1 u (-b)).coeFn_toLp k).trans
    (.of_forall fun x ↦ by simp [Neuron.eval, sub_eq_add_neg])

def Neuron.normal {d : ℕ} (v : Neuron d) : Space d := ‖v.weight‖⁻¹ • v.weight
def Neuron.offset {d : ℕ} (v : Neuron d) : ℝ := -v.bias / ‖v.weight‖

private theorem neuron_normalized {d : ℕ} (v : Neuron d) (k : ℕ) (hw : v.weight ≠ 0) :
    v.toLp k = (v.coeff * ‖v.weight‖ ^ k) • ridgeProfile k v.normal v.offset := by
  have hn := norm_pos_iff.mpr hw
  apply Lp.ext
  filter_upwards [v.coeFn_toLp k, Lp.coeFn_smul (v.coeff * ‖v.weight‖ ^ k)
    (ridgeProfile k v.normal v.offset), ridgeProfile_ae k v.normal v.offset] with x hx hy hz
  rw [hx, hy, Pi.smul_apply, hz, smul_eq_mul]
  unfold Neuron.eval Neuron.normal Neuron.offset
  rw [real_inner_smul_left, mul_assoc, ← mul_pow, mul_max_of_nonneg _ _ hn.le, mul_zero]
  congr 3
  field_simp
  ring

/-- Angular and offset coordinates on the torus of period one. The last coordinate
is arccos of the signed offset. Independent signs and the common half-period shift
encode the symmetries in the proof of the cone lemma. -/
def hyperplaneNodes {d : ℕ} (u : Space d) (b : ℝ) :
    Fin (2 ^ (d + 1)) → UnitAddTorus (Fin d) :=
  let e : Fin (2 ^ (d + 1)) ≃ ((Fin d → Bool) × Bool) := Fintype.equivOfCardEq (by simp [pow_succ])
  fun j i ↦
    let t := Real.arccos (if i.val + 1 = d then b else u i) / (2 * Real.pi)
    (((if (e j).1 i then -t else t) + (if (e j).2 then 1 / 2 else 0) : ℝ) : UnitAddCircle)

def networkNodes {d n : ℕ} (N : Network d n) :
    Fin (2 ^ (d + 1) * n) → UnitAddTorus (Fin d) :=
  fun j ↦
    let i : Fin (2 ^ (d + 1)) × Fin n := finProdFinEquiv.symm j
    hyperplaneNodes (N i.2).normal (N i.2).offset i.1

/-- Evaluation of the active normalized neurons on a ridge response. -/
def Network.ridgeFunctional {d n : ℕ} (N : Network d n) (k : ℕ) (R : Space d → ℝ → ℝ) : ℝ :=
  ∑ i, if (N i).weight ≠ 0 ∧ |(N i).offset| < 1 then
    (N i).coeff * ‖(N i).weight‖^k * R (N i).normal (N i).offset else 0

/-- Polynomial and exterior units disappear when pairing with a test
orthogonal to degree-`k` powers. Every interior unit uses its own ridge
response, with its original unrestricted coefficient. -/
theorem network_ridge_pairing {d n : ℕ} (N : Network d n) (k : ℕ) (z : Target d)
    (R : Space d → ℝ → ℝ) (hmom : ∀ w : Space d, ∀ b, ⟪powerProfile k w b,z⟫_ℝ=0)
    (hridge : ∀ i, (N i).weight≠0 → |(N i).offset|<1 →
      ⟪ridgeProfile k (N i).normal (N i).offset,z⟫_ℝ=R (N i).normal (N i).offset) :
    ⟪N.toLp k,z⟫_ℝ=N.ridgeFunctional k R := by
  rw [network_eq_sum,sum_inner,Network.ridgeFunctional]
  apply sum_congr rfl; intro i _
  let v := N i
  change ⟪v.toLp k,z⟫_ℝ=if v.weight≠0 ∧ |v.offset|<1 then v.coeff*‖v.weight‖^k*R v.normal v.offset else 0
  by_cases hw : v.weight = 0
  · have hv : v.toLp k = v.coeff • powerProfile k 0 (max v.bias 0) := by
      apply Lp.ext
      filter_upwards [v.coeFn_toLp k, Lp.coeFn_smul v.coeff (powerProfile k 0 (max v.bias 0)),
        powerProfile_ae (d := d) k 0 (max v.bias 0)] with x hx hy hz
      rw [hx, hy, Pi.smul_apply, hz]
      simp [Neuron.eval, hw]
    rw [hv, real_inner_smul_left, hmom, mul_zero,ite_eq_right (by simp [hw])]
  have hn := norm_pos_iff.mpr hw
  have hu : ‖v.normal‖ = 1 := by
    simp [Neuron.normal, norm_smul, hn.ne']
  rw [neuron_normalized v k hw, real_inner_smul_left]
  by_cases hb : |v.offset| < 1
  · rw [ite_eq_left ⟨hw,hb⟩,hridge i hw hb]
  rw [ite_eq_right (fun H ↦ hb H.2)]
  suffices hz : ⟪ridgeProfile k v.normal v.offset, z⟫_ℝ = 0 by rw [hz,mul_zero]
  have hxv {x : Space d} (hx : x ∈ Metric.ball 0 1) : |⟪v.normal, x⟫_ℝ| < 1 := by
    have he := abs_real_inner_le_norm v.normal x
    rw [hu, one_mul] at he
    exact he.trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  rcases le_or_gt v.offset (-1) with h | h
  · have he : ridgeProfile k v.normal v.offset = powerProfile k v.normal (-v.offset) := by
      apply Lp.ext
      filter_upwards [ridgeProfile_ae k v.normal v.offset, powerProfile_ae k v.normal (-v.offset),
        ae_restrict_mem (μ := (volume : Measure (Space d))) measurableSet_ball] with x hr hp hx
      rw [hr, hp, max_eq_left (by linarith [(abs_lt.mp (hxv hx)).1]), sub_eq_add_neg]
    rw [he, hmom]
  · have hpos : 1 ≤ v.offset := by
      by_contra! h'
      exact hb (abs_lt.mpr ⟨h, h'⟩)
    have he : ridgeProfile k v.normal v.offset = powerProfile k 0 0 := by
      apply Lp.ext
      filter_upwards [ridgeProfile_ae k v.normal v.offset, powerProfile_ae (d := d) k 0 0,
        ae_restrict_mem (μ := (volume : Measure (Space d))) measurableSet_ball] with x hr hp hx
      rw [hr, hp, max_eq_right (by linarith [(abs_lt.mp (hxv hx)).2]), inner_zero_left, zero_add]
    rw [he, hmom]

/-- A test satisfying the moment conditions and the ridge evaluation identity
annihilates the unrestricted network whenever its angular factor vanishes at the nodes. -/
theorem network_inner_zero_of_nodes {d n : ℕ} (N : Network d n) (k : ℕ) (z : Target d)
    (V : UnitAddTorus (Fin d) → ℝ)
    (hmom : ∀ u : Space d, ∀ b : ℝ, ⟪powerProfile k u b, z⟫_ℝ = 0)
    (hridge : ∀ u : Space d, ∀ b : ℝ, ‖u‖ = 1 → |b| < 1 →
      (∀ j, V (hyperplaneNodes u b j) = 0) → ⟪ridgeProfile k u b, z⟫_ℝ = 0)
    (hnode : ∀ j, V (networkNodes N j) = 0) : ⟪N.toLp k, z⟫_ℝ = 0 := by
  rw [network_ridge_pairing N k z (fun _ _ ↦ 0) hmom]
  · simp [Network.ridgeFunctional]
  · intro i hw hb
    have hu : ‖(N i).normal‖=1 := by simp [Neuron.normal,norm_smul,(norm_pos_iff.mpr hw).ne']
    apply hridge _ _ hu hb
    intro j
    simpa only [networkNodes,Equiv.symm_apply_apply] using hnode (finProdFinEquiv (j,i))

end ShallowSobolev
