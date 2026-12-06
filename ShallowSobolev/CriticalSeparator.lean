module

public import ShallowSobolev.SharpRates
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # A spatial test that annihilates the network exactly

For fixed inner weights and biases the outputs form a finite-dimensional
linear space in L² of the ball. The residual of the orthogonal projection
therefore gives a single test against every choice of the outer weights.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set Filter
open scoped Real ENNReal InnerProductSpace

namespace ShallowSobolev

private def reweight {d n : ℕ} (G : Network d n) (c : Fin n → ℝ) : Network d n :=
  fun i ↦ {G i with coeff := c i}

private theorem reweight_sum {d n : ℕ} (G : Network d n) (k : ℕ) (c : Fin n → ℝ) :
    (reweight G c).toLp k=∑ i, c i • ((reweight G (fun _ ↦ 1)) i).toLp k := by
  let u (i : Fin n) := (reweight G (fun _ ↦ 1)) i
  have he (i : Fin n) : (c i • (u i).toLp k : Target d) =ᵐ[ballVolume d] fun x ↦ c i*(u i).eval k x := by
    filter_upwards [Lp.coeFn_smul (c i) ((u i).toLp k),(u i).coeFn_toLp k] with x h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]
  apply Lp.ext
  filter_upwards [(reweight G c).coeFn_toLp k,Lp.coeFn_fun_finsetSum univ (fun i ↦ c i • (u i).toLp k),Filter.eventually_all.mpr he] with x h₁ h₂ h₃
  rw [h₁,h₂]
  apply sum_congr rfl; intro i _; rw [h₃ i]
  simp only [reweight,u,Neuron.eval,one_mul]

/-- The test has unit norm and annihilates the full span of the n chosen
ridges. Its response is at least any positive lower bound for the
best width-n error of the target. -/
theorem exact_network_separator {d n k : ℕ} (F : Target d) (G : Network d n) {δ : ℝ} (hδ : 0<δ)
    (he : ENNReal.ofReal δ≤bestError k n F) :
    ∃ z : Target d, ‖z‖=1 ∧ δ≤⟪F,z⟫_ℝ ∧ ⟪G.toLp k,z⟫_ℝ=0 ∧
      ∀ G' : Network d n, (∀ i, (G' i).weight=(G i).weight ∧ (G' i).bias=(G i).bias) → ⟪G'.toLp k,z⟫_ℝ=0 := by
  classical
  let u (i : Fin n) := ((reweight G (fun _ ↦ 1)) i).toLp k
  let V := Submodule.span ℝ (Set.range u)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let P := V.starProjection F
  let v := F-P
  have hP : P∈V := V.starProjection_apply_mem F
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hP
  have heq : (reweight G a).toLp k=P := (reweight_sum G k a).trans ha
  have hv : δ≤‖v‖ := by
    rw [bestError_eq_iInf] at he
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (he.trans ((iInf_le _ (reweight G a)).trans_eq (by rw [heq])))
  have hpos := hδ.trans_le hv
  have hz (x) (hx : x∈V) : ⟪x,v⟫_ℝ=0 := (V.sub_starProjection_mem_orthogonal F) x hx
  have hinner : ⟪F,v⟫_ℝ=‖v‖^2 := by
    have HH := inner_add_left v P v (𝕜 := ℝ)
    rw [show v+P=F by dsimp only [v]; abel,hz P hP,add_zero,real_inner_self_eq_norm_sq] at HH
    exact HH
  let z := ‖v‖⁻¹ • v
  have hz' (G' : Network d n) (hw : ∀ i, (G' i).weight=(G i).weight ∧ (G' i).bias=(G i).bias) : ⟪G'.toLp k,z⟫_ℝ=0 := by
    let c (i : Fin n) := (G' i).coeff
    have hg : G'=reweight G c := by
      funext i; change G' i=⟨(G' i).coeff,(G i).weight,(G i).bias⟩
      rw [← (hw i).1,← (hw i).2]
    have hm : G'.toLp k∈V := by rw [hg,reweight_sum]; exact Submodule.sum_mem _ (fun i _ ↦ V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
    rw [show z=‖v‖⁻¹ • v from rfl,real_inner_smul_right,hz _ hm,mul_zero]
  refine ⟨z,?_,?_,hz' G (fun _ ↦ ⟨rfl,rfl⟩),hz'⟩
  · rw [show z=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
  · rw [show z=‖v‖⁻¹ • v from rfl,real_inner_smul_right,hinner,pow_two,inv_mul_cancel_left₀ hpos.ne']
    exact hv

private theorem criticalResponse_scale {h : ℕ} (k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ) (z : Target (h+1)) :
    criticalResponse k I q c z=c*criticalResponse k I q 1 z := by
  unfold criticalResponse
  rw [← integral_const_mul]; apply integral_congr_ae; exact .of_forall fun _ ↦ by ring

/-- The common spatial response estimate for the explicit density of the
note, at every positive normalization. -/
theorem criticalResponseTest (h k : ℕ) (hh : 1≤h) (hk : 1≤k) : CriticalResponseTest h k := by
  obtain ⟨c₀,hc₀,r,b,hr,hb,H⟩ := critical_family_lower h k hh hk
  intro c hc
  let p := k+1
  let a := c/c₀*b
  have ha : 0<a := mul_pos (div_pos hc hc₀) hb
  refine ⟨r,a,1,hr,ha,zero_lt_one,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn₁
  intro J q hJ hw G _
  obtain ⟨F,_,_,hp,he⟩ := hn J q hJ hw
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn₁
  let ρ := Real.sqrt J*((n:ℝ)/J)^p
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  obtain ⟨z,hz,hf,hg,_⟩ := exact_network_separator F G (by positivity : 0<b*((J:ℝ)/n)^p) he
  have hs : criticalResponse k (range J) q c (ρ • z)=(c/c₀)*(ρ*⟪F,z⟫_ℝ) := by
    rw [← real_inner_smul_right,hp,criticalResponse_scale k _ _ c,criticalResponse_scale k _ _ c₀]; field_simp
  refine ⟨ρ • z,?_,?_,?_⟩
  · rw [hs]
    apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hρ.le) (div_nonneg hc.le hc₀.le))
    have hpow : ((n:ℝ)/J)^p*((J:ℝ)/n)^p=1 := by rw [← mul_pow]; field_simp; exact one_pow p
    dsimp only [a,ρ]; linear_combination - (c/c₀)*b*Real.sqrt J*hpow
  · rw [real_inner_smul_right,hg,mul_zero,abs_zero]; positivity
  · rw [norm_smul,Real.norm_of_nonneg hρ.le,hz,mul_one,one_mul]

/-- The spatial test formulation used in the manuscript. -/
theorem commonRadonTest {d k : ℕ} (hd : 2≤d) (hk : 1≤k) : CommonRadonTest d k := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  exact commonRadonTest_of_criticalResponseTest (by omega) hk (criticalResponseTest h k (by omega) hk)

end ShallowSobolev
