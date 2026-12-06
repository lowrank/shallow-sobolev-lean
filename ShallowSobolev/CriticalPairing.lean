module

public import ShallowSobolev.MixturePairing
public import ShallowSobolev.Rates

/-! # A spatial test for the explicit critical density

The Sobolev target and its uniform normalization have already been constructed.
It suffices to test the given offset density against the ridge responses of a
single spatial function, with a uniform norm bound for that function.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Filter
open scoped InnerProductSpace ENNReal Topology

namespace ShallowSobolev

/-- The critical common-test assertion on the actual density, after all target
construction, normalization, and spatial duality have been carried out. -/
def CriticalResponseTest (h k : ℕ) : Prop :=
  let d := h+1
  let p := k+1
  let ε : ℝ := 1/(1000*((d:ℝ)+p+1)^2)
  ∀ c : ℝ, 0 < c → ∃ (r : ℕ) (a C : ℝ), 3 ≤ r ∧ 0 < a ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ (J : ℕ) (q : ℕ → ℕ), 0 < J → InFrequencyWindow ε r p n J q →
      ∀ G : Network d n, ‖G.toLp k‖ ≤ 2 → ∃ z : Target d,
        a * Real.sqrt J ≤ criticalResponse k (range J) q c z ∧
        |⟪G.toLp k,z⟫_ℝ| ≤ a*Real.sqrt J/2 ∧ ‖z‖ ≤ C*Real.sqrt J*((n:ℝ)/J)^p

private theorem separated_in_window {ε : ℝ} {p r n J : ℕ} {q : ℕ → ℕ} (hr : 3 ≤ r) (hn : 0 < n)
    (hw : InFrequencyWindow ε r p n J q) :
    (∀ i ∈ range J, 1 ≤ q i) ∧ (∀ i ∈ range J, ∀ j ∈ range J, i < j → 2*q i ≤ q j) := by
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j < J) : q i ≤ q j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans (hw.2 j hj))
  constructor
  · intro i hi
    have hp := (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)) ε).trans_le (hw.1 i (mem_range.mp hi)).1
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by rintro hz; simp [hz] at hp) : 1 ≤ q i)
  · intro i _ j hj hij
    have hj' := mem_range.mp hj
    exact ((Nat.mul_le_mul_right _ (by omega : 2 ≤ r)).trans (hw.2 i (by omega))).trans (hmono _ _ hij hj')

/-- The two responses and the test norm imply the original normalized
critical test for the full Sobolev restriction problem. -/
theorem commonRadonTest_of_criticalResponseTest {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (H : CriticalResponseTest h k) : CommonRadonTest (h+1) k := by
  obtain ⟨c,hc,hnorm⟩ := critical_radial_targets h k hh hk
  obtain ⟨r,a,C,hr,ha,hC,H⟩ := H c hc
  refine ⟨r,a,C,hr,ha,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n Hn hn
  intro J q hJ hw
  obtain ⟨hq,hsep⟩ := separated_in_window hr hn hw
  obtain ⟨Z,_,_,_,hZ,hpoly,hformula⟩ := hnorm (range J) q (by simp [hJ.ne']) hq hsep
  refine ⟨Z,hpoly,hZ,fun G he ↦ ?_⟩
  have hZ' : ‖Z‖ ≤ 1 := by
    simpa only [Lp.norm_def,ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top ((norm_le_restrictionNorm (by positivity) Z).trans hZ)
  have hG : ‖G.toLp k‖ ≤ 2 := by
    have hbound := norm_add_le (G.toLp k-Z) Z
    rw [sub_add_cancel,norm_sub_rev] at hbound; linarith
  obtain ⟨z,hd,hg,hb⟩ := Hn J q hJ hw G hG
  exact ⟨z,(critical_response_eq hk _ _ _ hformula z).symm ▸ hd,hg,hb⟩

/-- A direct reduction of Theorem 1 to the explicit common-test response
estimate. Both noncritical regimes and all Sobolev normalizations are proved. -/
theorem sharpRates_of_criticalResponseTest
    (H : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → CriticalResponseTest h k) : SharpRates := by
  apply sharpRates_of_endpoint
  intro d k hd hk
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact commonRadonTest_of_criticalResponseTest (by omega) hk (H _ _ (by omega) hk)

end ShallowSobolev
