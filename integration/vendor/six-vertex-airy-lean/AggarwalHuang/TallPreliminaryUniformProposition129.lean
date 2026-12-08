import AggarwalHuang.TallPreliminaryUniformIteration
import AggarwalHuang.TallPreliminaryUniformTerminal
import AggarwalHuang.TallPreliminaryTerminalScale
import AggarwalHuang.TallPreliminaryUniformSteps
import AggarwalHuang.FloorGapInitialCoupling
import AggarwalHuang.FiniteCouplingImprovement

/-!
# The preliminary coupling through the complete finite iteration

All rank ceilings are retained. Conditional couplings are integrated
after genuine exterior resampling, preserving both original bridge laws.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

set_option exponentiation.threshold 64 in
set_option maxRecDepth 2000 in
/-- A common large-aspect condition holds at every intermediate
rounded aspect throughout the admissible exponent range. -/
theorem eventually_tallPreliminary_all_actualAspects_uniform {P : ℝ → Prop}
    (hP : ∀ᶠ A : ℝ in atTop, P A) :
    ∀ᶠ L : ℝ in atTop, ∀ (M : ℕ), M ≤ 258 → ∀ α β : ℝ,
      2*β-9/10 ≤ tallPreliminaryExponentAt α M → ∀ k : ℕ, 0 < k →
      ∀ j : ℕ, j ≤ M → P (tallPreliminaryAspectSequence k L α β j) := by
  obtain ⟨A₀,hA₀⟩ := eventually_atTop.mp hP
  have hPower (n : ℤ) : 0 < (2:ℝ)^n := zpow_pos zero_lt_two n
  have hζ := hPower (-(250:ℤ))
  filter_upwards [(tendsto_rpow_atTop hζ).eventually_ge_atTop A₀,
    eventually_ge_atTop (1:ℝ)] with L hLarge hL
  intro M hM α β hTerminal k hk j hj
  exact hA₀ _ (hLarge.trans
    (tallPreliminaryAspectSequence_universal_lower hk hL hM hTerminal j hj))

theorem exists_tallUnitBridge_preliminary_uniform_cutoff
    {B R : ℝ} (hB : 1 ≤ B) (hR : 4 ≤ R) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ α β : ℝ, 3/8 ≤ β → 2*β-9/10 ≤ α → α ≤ 9/10 →
    ∃ ζ ∈ Icc ((2:ℝ)^(-(250:ℤ))) 1,
      (2*β-7/8-1/250 < α → ζ ≤ 19/20) ∧
      ∀ L' : ℝ, C₀ ≤ L' →
      ∀ (k N : ℕ), 0 < k → ((N+2:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ (L D S c : ℝ), 1 ≤ L → L' ≤ (k:ℝ)^D →
      L^(4*S*tallRectangleChi/ζ) ≤ L' → 1 ≤ S → 0 < c →
      ∀ {x y : Fin (N+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f g : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) →
      (∀ t : UnitTime, f t-L'^α*(onScaleTime k^2/c) ≤ g t) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      let ν := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
      ∃ π : ProbabilityMeasure (Block N × Block N),
        π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
        π.toMeasure (finiteBridgeNearOrder (N+1) ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊
          ((onScaleTime k^2/c)*(L'^ζ)^(2*β-7/8)))ᶜ ≤
          (3:ℝ≥0∞)^(250:ℕ)*μ (tallUnitCompletedInitialCouplingEvent k N L D B β R S c f)ᶜ := by
  have hUniformLocal := eventually_tallPreliminary_resampling_improvement_rounded_uniform hB hR
  have hUniformFirst := eventually_exists_tallUnitBridge_rounded_preliminary_step_uniform hB hR
  have hActual := eventually_tallPreliminary_all_actualAspects_uniform hUniformLocal
  have hActualRank := eventually_tallPreliminary_all_actualAspects_uniform eventually_tallPreliminaryNextRank_lt
  have hActualTwo := eventually_tallPreliminary_all_actualAspects_uniform (eventually_ge_atTop (2:ℝ))
  have hAll := hActual.and (hActualRank.and (hActualTwo.and
    (hUniformFirst.and (eventually_tallPreliminary_terminal_error_uniform.and (eventually_ge_atTop (1:ℝ))))))
  obtain ⟨C₁,hC₁⟩ := eventually_atTop.mp hAll
  refine ⟨max 1 C₁,le_max_left ..,?_⟩
  intro α β hβ hα hMax
  obtain ⟨M,hM,hTerminal,hMargin,_⟩ := exists_tallPreliminary_stop_with_margin hβ hα hMax
  let ζ := tallPreliminaryRankProduct α β M
  have hζ : 0 < ζ := tallPreliminaryRankProduct_pos α β M
  have hAnt := tallPreliminaryRankProduct_antitone_before_terminal hTerminal
  have hζ₁ : ζ ≤ 1 := by
    have h := hAnt (show 0 ∈ Iic M by simp) (show M ∈ Iic M by simp) (Nat.zero_le M)
    simpa only [tallPreliminaryRankProduct_zero] using h
  have hStrictBound : 2*β-7/8-1/250 < α → ζ ≤ 19/20 := by
    intro hStart
    have hMp : 0 < M := by
      by_contra! h
      have h0 : M=0 := by omega
      rw [h0] at hMargin
      simp only [tallPreliminaryExponentAt,Nat.cast_zero,zero_div,sub_zero] at hMargin
      exact hStart.not_ge hMargin
    have hFirst : ζ ≤ tallPreliminaryRankProduct α β 1 :=
      hAnt (by simpa using Nat.succ_le_of_lt hMp) (by simp) (Nat.succ_le_of_lt hMp)
    rw [show (1:ℕ)=0+1 from rfl,tallPreliminaryRankProduct_succ,tallPreliminaryRankProduct_zero,one_mul]
      at hFirst
    simp only [tallPreliminaryRankStep,tallPreliminaryExponentAt,Nat.cast_zero,zero_div,sub_zero] at hFirst
    exact hFirst.trans (tallPreliminaryScaleExponent_bounds hα).2
  refine ⟨ζ,⟨tallPreliminaryRankProduct_universal_lower258 hM,hζ₁⟩,hStrictBound,?_⟩
  have hLower (j : ℕ) (hj : j ≤ M) : 2*β-9/10 ≤ tallPreliminaryExponentAt α j := by
    have hCast : (j:ℝ) ≤ M := by exact_mod_cast hj
    have hBefore : tallPreliminaryExponentAt α M ≤ tallPreliminaryExponentAt α j := by
      unfold tallPreliminaryExponentAt
      linarith only [hCast]
    exact hTerminal.trans hBefore
  have hUpper (j : ℕ) : tallPreliminaryExponentAt α j ≤ 9/10 := by
    have hNat : (0:ℝ) ≤ j := Nat.cast_nonneg _
    unfold tallPreliminaryExponentAt
    linarith only [hMax,hNat]
  intro L' hLarge
  obtain ⟨hActual,hActualRank,hActualTwo,hFirst,hFinal,hL'⟩ :=
    hC₁ L' ((le_max_right ..).trans hLarge)
  have hLoc (k : ℕ) (hk : 0 < k) (j : Fin (M+1)) :=
    hActual M hM α β hTerminal k hk j.val (by omega)
      (tallPreliminaryExponentAt α j.val) β hβ (hLower j.val (by omega)) (hUpper j.val)
  have hRank (k : ℕ) (hk : 0 < k) (j : Fin (M+1)) :=
    hActualRank M hM α β hTerminal k hk j.val (by omega)
  have hTwo (k : ℕ) (hk : 0 < k) (j : Fin (M+1)) :=
    hActualTwo M hM α β hTerminal k hk j.val (by omega)
  have hFirst := hFirst α β hβ hα hMax
  have hFinal := hFinal M hM α β hMax hTerminal hMargin
  intro k N hk hEq L D S c hL hLK hAspect hS hc x y hx hy f g hP hQ hGap
  intro μ ν
  let a := tallPreliminaryAspectSequence k L' α β
  let n := tallPreliminaryRankSequence k (N+2) L' α β
  let K := onScaleTime k^2/c
  let ε := μ (tallUnitCompletedInitialCouplingEvent k N L D B β R S c f)ᶜ
  let C (j : ℕ) := finiteBridgeNearOrder (N+1) (n j) (K*(a j)^(tallPreliminaryExponentAt α j))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hInitial := tallPreliminaryRankSequence_source_identity (α := α) (β := β) hk hEq
  have hStrict : ∀ j < M, n (j+1) < n j :=
    tallPreliminaryRankSequence_strict_step hk hEq hTerminal
      (fun j hj k' hk' => hRank k' hk' ⟨j,by omega⟩ k' hk')
  have hCountAnti : AntitoneOn n (Set.Iic M) := by
    intro i hi j hj hij
    change i ≤ M at hi
    change j ≤ M at hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (hStrict j (by omega)).le.trans (ih (by omega))
  have hALe (j : ℕ) (hj : j ≤ M) : a j ≤ L' :=
    tallPreliminaryAspectSequence_le_initial hk hL' hEq hTerminal hStrict j hj
  have hAsp (j : ℕ) (hj : j ≤ M) : L^(3*S*tallRectangleChi) ≤ a j := by
    have hChi : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
    have hSP : 0 ≤ S*tallRectangleChi := mul_nonneg (zero_le_one.trans hS) hChi
    have hLo : L^(4*S*tallRectangleChi) ≤ L'^ζ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hAspect hζ.le
      rw [← Real.rpow_mul (zero_le_one.trans hL)] at h
      have hExp : (4*S*tallRectangleChi/ζ)*ζ=4*S*tallRectangleChi := div_mul_cancel₀ _ hζ.ne'
      simpa only [hExp] using h
    have hProd : ζ ≤ tallPreliminaryRankProduct α β j :=
      hAnt (by simpa using hj) (by simp) hj
    exact (Real.rpow_le_rpow_of_exponent_le hL (by nlinarith only [hSP])).trans
      (hLo.trans ((Real.rpow_le_rpow_of_exponent_le hL' hProd).trans
        (tallPreliminaryAspectSequence_bounds hk hL' hTerminal j hj).2.1))
  have hTwoCount (j : ℕ) (hj : j ≤ M) : 2 ≤ n j :=
    tallPreliminaryRankSequence_two_le hk hL' hEq hTerminal hj (hTwo k hk ⟨j,by omega⟩)
  have hFullFailure :
      μ (finiteBridgeInitialCouplingEvent k N (N+1) L D B β R S c)ᶜ ≤ ε :=
    measure_mono (compl_subset_compl.mpr (tallUnitCompletedInitialCouplingEvent_subset f))
  have hBase : ∃ π : ProbabilityMeasure (Block N × Block N),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧ π.toMeasure (C 0)ᶜ ≤ 0 := by
    obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_avoidingBridge_floorGap_coupling hx hy f g
      (e := K*L'^α) (by dsimp only [K]; positivity) hP hQ
      (fun t => by simpa only [mul_comm (L'^α)] using hGap t)
    refine ⟨π,hLπ,hRπ,?_⟩
    dsimp only [C,n,a,tallPreliminaryRankSequence,tallPreliminaryAspectSequence,tallPreliminaryExponentAt]
    simp only [Nat.cast_zero,zero_div,sub_zero]
    rw [finiteBridgeNearOrder_of_full_rank (by omega) _,hπ]
  have hAlphaStep (j : ℕ) :
      tallPreliminaryExponentAt α (j+1)=tallPreliminaryExponentAt α j-1/250 := by
    unfold tallPreliminaryExponentAt
    push_cast
    ring
  have hStep : ∀ j < M, ∀ π : ProbabilityMeasure (Block N × Block N),
      π.toMeasure.fst=μ → π.toMeasure.snd=ν →
      ∃ γ : ProbabilityMeasure (Block N × Block N),
        γ.toMeasure.fst=μ ∧ γ.toMeasure.snd=ν ∧ γ.toMeasure (C (j+1))ᶜ ≤ π.toMeasure (C j)ᶜ+2*ε := by
    intro j hj π hπL hπR
    by_cases h0 : j=0
    · subst j
      obtain ⟨_,γ,hγL,hγR,hγ⟩ := hFirst k N hk hEq L D S c hL hLK (hAsp 0 (by omega))
        hS hc hx hy f g hP hQ hGap
      refine ⟨γ,hγL,hγR,?_⟩
      have hNext : C 1 = finiteBridgeNearOrder (N+1)
          (tallPreliminaryNextRank k L' (tallPreliminaryScaleExponent α β))
          (K*(tallPreliminaryNextAspect k L' (tallPreliminaryScaleExponent α β))^(α-1/250)) := by
        dsimp only [C,n,a,tallPreliminaryRankSequence,tallPreliminaryAspectSequence,
          tallPreliminaryRankStep,tallPreliminaryExponentAt]
        norm_num
      rw [hNext]
      exact hγ.trans (le_add_of_nonneg_left zero_le)
    · have hj₁ : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr h0
      have hNLe : n j ≤ N+1 := by
        have h₁ : n j ≤ n 1 := hCountAnti
          (show 1 ∈ Set.Iic M from hj₁.trans hj.le) (show j ∈ Set.Iic M from hj.le) hj₁
        have h₀ := hStrict 0 (by omega)
        change n 1 < N+2 at h₀
        omega
      let m := n j-2
      have hm : m+2=n j := by have hh := hTwoCount j hj.le; dsimp only [m]; omega
      have hTop : m+1 < N+1 := by omega
      have hEq' : ((m+2:ℕ):ℝ)=(a j)^(3/2:ℝ)*(k:ℝ) := by rw [hm]; exact hInitial j
      have hOut := hLoc k hk ⟨j,by omega⟩ k m N hk hTop hEq' L D S c hL
        ((hALe j hj.le).trans hLK) (hAsp j hj.le) hS hc hx hy f g hP hQ π hπL hπR
      obtain ⟨γ,hγL,hγR,hγ⟩ := hOut
      have hCur : C j=finiteBridgeNearOrder (N+1) (m+2) (K*(a j)^(tallPreliminaryExponentAt α j)) := by
        rw [hm]
      have hNext : C (j+1)=finiteBridgeNearOrder (N+1)
          (tallPreliminaryNextRank k (a j) (tallPreliminaryScaleExponent (tallPreliminaryExponentAt α j) β))
          (K*(tallPreliminaryNextAspect k (a j)
            (tallPreliminaryScaleExponent (tallPreliminaryExponentAt α j) β))^
              (tallPreliminaryExponentAt α j-1/250)) := by
        dsimp only [C,n,a,tallPreliminaryRankSequence,tallPreliminaryAspectSequence,tallPreliminaryRankStep]
        rw [hAlphaStep]
      refine ⟨γ,hγL,hγR,?_⟩
      rw [hCur,hNext]
      refine hγ.trans ?_
      exact add_le_add le_rfl (mul_le_mul_right hFullFailure 2)
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_coupling_after_finite_improvements μ ν C M 0 (2*ε) hBase hStep
  have hErr := mul_le_mul_of_nonneg_left (hFinal k hk) hK
  have hRankFinal := tallPreliminary_terminal_rank hk hL' hEq hTerminal
  have hSub : C M ⊆ finiteBridgeNearOrder (N+1) ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊
      (K*(L'^ζ)^(2*β-7/8)) := finiteBridgeNearOrder_mono hRankFinal hErr
  refine ⟨π,hπL,hπR,(measure_mono (compl_subset_compl.mpr hSub)).trans (hπ.trans ?_)⟩
  rw [zero_add]
  have hNat : (M:ℝ≥0∞) ≤ 258 := by exact_mod_cast hM
  have hBound : (M:ℝ≥0∞)*2 ≤ (3:ℝ≥0∞)^(250:ℕ) := calc
    _ ≤ 258*2 := mul_le_mul_left hNat 2
    _ ≤ (3:ℝ≥0∞)^(6:ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [← mul_assoc]
  exact mul_le_mul_left hBound ε

end
end AggarwalHuang
