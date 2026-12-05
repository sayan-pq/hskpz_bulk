module

public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankDyadicCaps
public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankDyadicModulus
public import HalfSpaceKPZ.Polymer.KPZScaledBlockTentForceMoment
public import HalfSpaceKPZ.Probability.LocalHolderPathTightness

/-! # From pointwise to compact-open tightness under scaled soft Gibbs -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Pointwise tightness through a selected rank yields stochastic control
of its (1/4)-Hölder seminorm on every deterministic unit interval. -/
theorem exists_eventually_kpzScaledBottomRank_unit_holder
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, 1 ≤ c n)
    (hPoint : ∀ (j : Fin (m+1+1)) (x : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val x)))
    (hGibbs : ∀ n j b (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior j 0 b T
      let I := oySpatialTopBlockWindow j b T
      (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel j 0 b hT (c n)))
    (a : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (μ n).toMeasure {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
        K*dist s u^(1/4:ℝ) < dist (p (m+1) (a+s)) (p (m+1) (a+u))} ≤ ε := by
  let η := ε/3
  have hη : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have hηSum : η+η+η = ε := by
    calc
      _ = η*3 := by rw [show (3:ℝ≥0∞) = 1+1+1 by norm_num]; simp only [mul_add,mul_one]
      _ = ε := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨M,hM,hCap⟩ := exists_kpzScaledBottomRankDyadicCaps_chord_le μ m hPoint a η hη
    (gaussianVectorMean m) (gaussianVectorMean (m+1)) (continuous_gaussianVectorMean _) (continuous_gaussianVectorMean _)
  let V (j : ℕ) : ℝ≥0 := (4/4)/((j:ℝ≥0)+1)
  let B := 2*M/(√2)
  let W (j : ℕ) := (B+1)/(V j:ℝ)
  let C (j : ℕ) := (√(2*π*(V j:ℝ)))⁻¹ / (gaussianReal 0 (V j)).real (Icc (B+1) (B+2))
  let R (j : ℕ) := ENNReal.ofReal (exp (W j)-1+exp (W j)*C j)
  let Q := ENNReal.ofReal (2*√2/(1-exp (-√2)))*(R m+R (m+1))
  have hQ : Q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
  have hD' : ∀ᶠ D in atTop, kpzDyadicMidpointTailMassBudget 1 Q D < η :=
    (tendsto_kpzDyadicMidpointTailMassBudget (show (0:ℝ≥0) < 1 by norm_num) hQ).eventually_lt_const hη
  obtain ⟨D,hD,hBudget⟩ := ((eventually_gt_atTop (0:ℝ)).and hD').exists
  let A := max M (4*kpzDyadicMidpointTolerance 1 D)
  have hA : 0 ≤ A := hM.trans (le_max_left _ _)
  have hTol : kpzDyadicMidpointTolerance 1 D ≤ A/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).2
    rw [mul_comm]
    exact le_max_right _ _
  let K := (A+2*(A*((3:ℝ)/4))/(1-(3:ℝ)/4))*(2:ℝ)^(1/4:ℝ)
  have hK : 0 ≤ K := by
    unfold K
    have h : 0 < (1:ℝ)-3/4 := by norm_num
    positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hc] with n hn
  have hForce (j : ℕ) : (∫⁻ p in kpzScaledTentForceCap j (a-1) 4 M (gaussianVectorMean j),
      ENNReal.ofReal (kpzScaledAdjacentTentForce j (a-1) 4 (c n) p) ∂(μ n).toMeasure) ≤ R j :=
    lintegral_kpzScaledBlockTentForce_cap_le (μ n) j (a-1) (by norm_num) (c n) hn hM
      (hGibbs n j (a-1) 4 (by norm_num))
  have h := measure_kpzScaledBottomRankDyadic_modulus_le (μ n) m 0 a (show (0:ℝ≥0) < 1 by norm_num)
    (c n) (M := M) hD hA hTol (gaussianVectorMean m) (gaussianVectorMean (m+1))
    (continuous_gaussianVectorMean _) (continuous_gaussianVectorMean _) (R m) (R (m+1))
    (hGibbs n (m+1))
    (by simpa only [NNReal.coe_one,mul_one] using hForce m)
    (by simpa only [NNReal.coe_one,mul_one] using hForce (m+1))
  let S : Set (ℕ → C(ℝ,ℝ)) := {p | A < dist (p (m+1) (a+1)) (p (m+1) a)}
  have hS : (μ n).toMeasure S ≤ η := by
    have hSub : S ⊆ {p | M < dist (p (m+1) (a+1)) (p (m+1) a)} := by
      intro p hp
      change A < dist (p (m+1) (a+1)) (p (m+1) a) at hp
      exact (le_max_left M _).trans_lt hp
    exact (measure_mono hSub).trans (hCap n).2
  have hH : (μ n).toMeasure {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
        K*dist s u^(1/4:ℝ) < dist (p (m+1) (a+s)) (p (m+1) (a+u))} ≤
      ((μ n).toMeasure (kpzScaledTentForceCap m (a-1) 4 M (gaussianVectorMean m) ∩
        kpzScaledTentForceCap (m+1) (a-1) 4 M (gaussianVectorMean (m+1)))ᶜ+(μ n).toMeasure S)+
        kpzDyadicMidpointTailMassBudget 1 Q D := by
    simpa only [K,Q,S,NNReal.coe_one,one_mul,mul_one] using h
  exact hH.trans ((add_le_add (add_le_add (hCap n).1 hS) hBudget.le).trans_eq hηSum)

/-- For scaled soft Gibbs ensembles, tightness of each point evaluation
through a rank implies compact-open tightness of that rank. -/
theorem isTightMeasureSet_kpzScaledBottomRank_of_pointLaws
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, 1 ≤ c n)
    (hPoint : ∀ (j : Fin (m+1+1)) (x : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val x)))
    (hGibbs : ∀ n j b (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior j 0 b T
      let I := oySpatialTopBlockWindow j b T
      (μ n).toMeasure.map (fun p ↦ (E p,I p)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel j 0 b hT (c n))) :
    IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p (m+1))) := by
  let X (p : ℕ → C(ℝ,ℝ)) := p (m+1)
  have mX : Measurable X := measurable_pi_apply _
  let ν (n : ℕ) := (μ n).map X
  change IsTightMeasureSet (range fun n ↦ (ν n).toMeasure)
  apply isTightMeasureSet_continuousPath_of_eventually_unit_holder ν
  · intro x ε hε
    let F (f : C(ℝ,ℝ)) := |f x|
    have cF : Continuous F := (continuous_eval_const x).abs
    have hT : IsTightMeasureSet (range fun n ↦ (ν n).toMeasure.map F) := by
      have h := (hPoint (Fin.last (m+1)) x).map continuous_abs
      rw [← Set.range_comp'] at h
      have e (n : ℕ) : ((μ n).toMeasure.map (fun p ↦ p (Fin.last (m+1)).val x)).map abs =
          (ν n).toMeasure.map F := by
        change ((μ n).toMeasure.map (fun p ↦ X p x)).map abs = ((μ n).toMeasure.map X).map F
        have mE : Measurable (fun p ↦ X p x) := (ContinuousMap.measurable_eval x).comp mX
        rw [Measure.map_map continuous_abs.measurable mE,Measure.map_map cF.measurable mX]
        rfl
      simpa only [e] using h
    obtain ⟨K,hK,hB⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT ε hε
    obtain ⟨B,hB'⟩ := hK.bddAbove
    refine ⟨B,fun n ↦ ?_⟩
    have hSub : {f : C(ℝ,ℝ) | B < |f x|} ⊆ F ⁻¹' Kᶜ :=
      fun _ hf h ↦ hf.not_ge (hB' h)
    refine (measure_mono hSub).trans ?_
    rw [← Measure.map_apply cF.measurable hK.measurableSet.compl]
    exact hB _ (mem_range_self n)
  · intro a ε hε
    obtain ⟨K,hK,h⟩ := exists_eventually_kpzScaledBottomRank_unit_holder μ m c hc hPoint hGibbs a ε hε
    refine ⟨1/4,K,by norm_num,hK,?_⟩
    filter_upwards [h] with n hn
    change ((μ n).toMeasure.map X) _ ≤ ε
    rw [Measure.map_apply mX (isOpen_continuousPath_unit_holder_bad a (1/4:ℝ) K).measurableSet]
    exact hn

end HalfSpaceKPZ.Polymer
