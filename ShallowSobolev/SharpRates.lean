module

public import ShallowSobolev.CriticalGridFamily
public import ShallowSobolev.CriticalConeComparison
public import ShallowSobolev.CriticalPairing

/-! # Sharp approximation rates on isotropic Sobolev balls

At critical smoothness the radial target is chosen before the network.
A finite mixture of frozen grids on a small ball of slopes separates it
from every network with a sufficiently small error.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set Filter Metric UnitAddTorus
open scoped Real ENNReal InnerProductSpace

namespace ShallowSobolev

private theorem slope_ball (h : ℕ) : ∃ Ω : Set (Space h), IsCompact Ω ∧ 0<volume.real Ω ∧
    ∀ ξ∈Ω, ‖ξ‖≤1 ∧ (∑ i, |ξ i|)≤1/32 := by
  let r : ℝ := 1/(32*((h:ℝ)+1))
  have hr : 0<r := by dsimp [r]; positivity
  let Ω := closedBall (0:Space h) r
  have hΩ := isCompact_closedBall (0:Space h) r
  refine ⟨Ω,hΩ,ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hr).ne' hΩ.measure_lt_top.ne,?_⟩
  intro ξ hξ
  have hn : ‖ξ‖≤r := by simpa only [Ω,mem_closedBall,dist_zero_right] using hξ
  have hr₁ : r≤1 := by dsimp only [r]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) h]
  refine ⟨hn.trans hr₁,?_⟩
  calc
    _ ≤ ∑ _ : Fin h, r := sum_le_sum fun i _ ↦ (PiLp.norm_apply_le ξ i).trans hn
    _ = (h:ℝ)*r := by simp
    _ ≤ _ := by dsimp only [r]; rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private theorem response_congr_frequencies {h : ℕ} (k : ℕ) (I : Finset ℕ) {q Q : ℕ → ℕ} (c : ℝ)
    (he : ∀ i∈I, Q i=q i) (z : Target (h+1)) : criticalResponse k I Q c z=criticalResponse k I q c z := by
  have hd : criticalDensity h k I Q=criticalDensity h k I q := by
    funext u
    unfold criticalDensity normalizedEndpointDensity endpointOffsetDensity
    congr 1; apply sum_congr rfl; intro i hi; rw [he i hi]
  unfold criticalResponse; rw [hd]

set_option maxHeartbeats 1200000 in
/-- The endpoint lower bound before counting the frequencies. The same
normalized radial polynomial is used for every width-n network. -/
theorem critical_family_lower (h k : ℕ) (hh : 1≤h) (hk : 1≤k) :
    let p := k+1
    let ε := 1/(1000*(((h+1:ℕ):ℝ)+p+1)^2)
    ∃ c : ℝ, 0<c ∧ ∃ (r : ℕ) (b : ℝ), 3≤r ∧ 0<b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (J : ℕ) (q : ℕ → ℕ), 0<J → InFrequencyWindow ε r p n J q →
      ∃ F : Target (h+1), IsRadialPolynomial F ∧ restrictionNorm (((h+1:ℕ):ℝ)*p) F≤1 ∧
        (∀ z, ⟪F,z⟫_ℝ=criticalResponse k (range J) q c z) ∧
        ENNReal.ofReal (b*((J:ℝ)/n)^p)≤bestError k n F := by
  classical
  let p := k+1
  let l := h+1
  let M := 2*p+h
  let L := criticalWindow (h+1) k
  let ε : ℝ := 1/(1000*(((h+1:ℕ):ℝ)+p+1)^2)
  obtain ⟨c,hc,HF⟩ := critical_radial_targets h k hh hk
  obtain ⟨Ω,hΩ,hv,hΩ'⟩ := slope_ball h
  let v := volume.real Ω
  obtain ⟨C,D,hC,hD,HC⟩ := critical_cone_comparison h k hh hk c
  obtain ⟨r,a,E,W₀,hr,ha,hE,HW⟩ := frozen_window_tests h k hh hk hc
  obtain ⟨P,hP,HP⟩ := averaged_test (l := l) (by dsimp [l]; omega : h<2*l) hΩ
  let T := Real.sqrt (C*(P*(v*E)))
  have hT : 0<T := Real.sqrt_pos.mpr (mul_pos hC (mul_pos hP (mul_pos hv hE)))
  let b := min 1 (v*a/(2*T))
  have hb : 0<b := lt_min zero_lt_one (div_pos (mul_pos hv ha) (by positivity))
  refine ⟨c,hc,r,b,hr,hb,?_⟩
  have hwidth : ∀ᶠ n : ℕ in atTop, 12*D/a≤(n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [dyadic_window (h := h) (p := p) W₀,hwidth,eventually_ge_atTop 1] with n hw hsmall hn
  intro J q hJ hwq
  obtain ⟨m,h₄,hlarge,hn₀,hn₁,hwin⟩ := hw
  let W : ℕ := 2^m
  have hW : 1≤W := by change 1≤2^m; exact one_le_pow₀ (by decide)
  obtain ⟨Q,hQ,hpar,hQeq,hJW,hsep⟩ := padded_window hr hJ hW hwq (hwin hwq)
  let I := range J
  have hI : I.Nonempty := ⟨0,mem_range.mpr hJ⟩
  have hq (i : ℕ) (_ : i∈I) : 1≤Q i := hW.trans (hQ i).1
  have hqsep (i) (hi : i∈I) (j) (hj : j∈I) (hij : i<j) : 2*Q i≤Q j :=
    (Nat.mul_le_mul_right (Q i) (by omega : 2≤r)).trans (hsep i hi j hj hij)
  let groups (i) : OffsetGrouping (W^11) (Q i) := Classical.choice (dyadic_grouping h₄ (hW.trans (hQ i).1) (hQ i).2)
  obtain ⟨F,_,_,_,hSob,hpoly,hformula⟩ := HF I Q hI hq hqsep
  have hF (z) := critical_response_eq hk I Q c hformula z
  have hf : ‖F‖≤1 := by
    simpa only [Lp.norm_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top ((norm_le_restrictionNorm (by positivity) F).trans hSob)
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hJN : J≤n := by
    have he : 3≤windowExponent h p := by dsimp only [windowExponent]; have := one_le_pow₀ (show 1≤h+1+p+1 by omega) (n := 2); omega
    exact hJW.trans ((Nat.pow_le_pow_right hW he).trans hn₀)
  have hsqrt : 0<Real.sqrt J := Real.sqrt_pos.mpr hj
  have hs₁ : 1≤Real.sqrt J := by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤J by exact_mod_cast hJ)
  let s := (n:ℝ)/J
  have hs : 0<s := div_pos hn' hj
  refine ⟨F,hpoly,hSob,fun z ↦ (hF z).trans (response_congr_frequencies k I c hQeq z),?_⟩
  rw [bestError_eq_iInf]
  refine le_iInf fun G ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases herr : ‖F-G.toLp k‖≤1
  · have hG : ‖G.toLp k‖≤2 := by
      have H := norm_sub_le (F:Target (h+1)) (F-G.toLp k)
      rw [sub_sub_cancel] at H; linarith
    have hu (i : Ω) := HW h₄ hlarge hn₀ hn₁ hJ hJW Q hQ hpar hsep groups G i.val
    choose U hU using hu
    let ν := (radialMap (h := h) k I Q c).comp (signedReal k)
    let μ := (networkMap k L G).comp (signedReal k)
    let A := E*((J:ℝ)*s^(2*p))
    let Y := 3/(n:ℝ)^(M+1)
    let τ := a*Real.sqrt J/4
    obtain ⟨X,hν,hμ,he,hy⟩ := HP U (fun i ↦ (hU i).1) ν μ (fun i ↦ (hU i).2.1) p M L ((W:ℝ)^5) A Y
      (a*Real.sqrt J) τ (one_le_pow₀ (by exact_mod_cast hW : (1:ℝ)≤W)) (by dsimp [τ]; positivity)
      (fun i ζ hζ ↦ ((hU i).2.2 ζ (hΩ' ζ hζ).1 (hΩ' ζ hζ).2).2.2)
      (fun i ζ hζ ↦ ((hU i).2.2 ζ (hΩ' ζ hζ).1 (hΩ' ζ hζ).2).2.1)
      (fun i ζ hζ ↦ ((hU i).2.2 ζ (hΩ' ζ hζ).1 (hΩ' ζ hζ).2).1)
    have H := HC I Q hI hq hqsep F hF hn G hG X (P*(v*A)) (v*Y) he hy
    change |ν X-μ X|≤‖F-G.toLp k‖*Real.sqrt (C*(P*(v*A)))+D*(n:ℝ)^M*(v*Y) at H
    have hleak : D*(n:ℝ)^M*(v*Y)≤v*τ := by
      have heq : D*(n:ℝ)^M*(v*Y)=v*(3*D/n) := by dsimp only [Y]; rw [pow_succ]; field_simp
      rw [heq]; apply mul_le_mul_of_nonneg_left _ hv.le
      calc
        _ ≤ a/4 := by rw [div_le_div_iff₀ hn' (by norm_num)]; linarith [(div_le_iff₀ ha).mp hsmall]
        _ ≤ _ := by dsimp only [τ]; linarith [le_mul_of_one_le_right ha.le hs₁]
    have hroot : Real.sqrt (C*(P*(v*A)))=T*Real.sqrt J*s^p := by
      have heq : C*(P*(v*A))=(C*(P*(v*E)))*((J:ℝ)*(s^p)^2) := by dsimp only [A]; rw [Nat.mul_comm 2 p,pow_mul]; ring
      rw [heq,Real.sqrt_mul (by positivity),Real.sqrt_mul hj.le,Real.sqrt_sq (pow_nonneg hs.le _)]
      dsimp only [T]; ring
    rw [hroot] at H
    have hraw : (v*a/2)*Real.sqrt J≤‖F-G.toLp k‖*(T*Real.sqrt J*s^p) := by
      change v*(a*Real.sqrt J)≤ν X at hν
      change |μ X|≤v*τ at hμ
      have hd := le_abs_self (ν X-μ X)
      dsimp only [τ] at hμ hleak
      linarith [(le_abs_self (μ X)).trans hμ]
    have hscl : v*a/2≤‖F-G.toLp k‖*(T*s^p) := by
      apply (mul_le_mul_iff_left₀ hsqrt).mp
      exact hraw.trans_eq (by ring)
    have heq : ((J:ℝ)/n)^p*s^p=1 := by rw [← mul_pow]; dsimp only [s]; field_simp; exact one_pow p
    apply (mul_le_mul_iff_left₀ (mul_pos hT (pow_pos hs _))).mp
    calc
      _ ≤ ((v*a/(2*T))*((J:ℝ)/n)^p)*(T*s^p) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) (by positivity)
      _ = v*a/2 := by calc
        _ = (v*a/2)*(((J:ℝ)/n)^p*s^p) := by field_simp
        _ = _ := by rw [heq,mul_one]
      _ ≤ _ := hscl
  · have hp₁ := pow_le_one₀ (div_nonneg hj.le hn'.le) ((div_le_one hn').mpr (by exact_mod_cast hJN)) (n := p)
    exact ((mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans ((one_mul _).le.trans hp₁)).trans (le_of_not_ge herr)

theorem critical_frequency_test (h k : ℕ) (hh : 1≤h) (hk : 1≤k) : FrequencyTest (h+1) k := by
  obtain ⟨_,_,r,b,hr,hb,H⟩ := critical_family_lower h k hh hk
  refine ⟨r,b,hr,hb,?_⟩
  filter_upwards [H] with n hn
  intro J q hJ hw
  obtain ⟨F,hpoly,hSob,_,he⟩ := hn J q hJ hw
  exact ⟨F,hpoly,hSob,he⟩

/-- A normalized radial polynomial attains the critical lower bound at each width. -/
theorem critical_radial_lower {d k : ℕ} (hd : 2≤d) (hk : 1≤k) :
    ∃ b : ℝ, 0<b ∧ ∀ n : ℕ, 1≤n → ∃ f : Target d,
      IsRadialPolynomial f ∧ restrictionNorm ((d:ℝ)*(k+1:ℕ)) f≤1 ∧
      ENNReal.ofReal (b*(Real.log (2+n)/n)^(k+1))≤bestError k n f := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  exact endpoint_of_frequencyTest (critical_frequency_test h k (by omega) hk)

/-- Theorem 1 of the companion note, for arbitrary real network parameters. -/
theorem sharpRates : SharpRates := by
  intro d k hd hk s hs
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  exact rates_of_estimates (by omega) hs (sobolev_bandApproximation h k hk hs)
    (fun _ ↦ oneFrequencyTest_of_lift (by omega) (oneFrequencyLift h k hk hs.le))
    (fun _ ↦ critical_frequency_test h k (by omega) hk)

end ShallowSobolev
