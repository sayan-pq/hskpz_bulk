import AggarwalHuang.AiryIndependentExistence
import AggarwalHuang.HermitePhysicalGibbs

/-!
# Brownian Gibbs for the independently constructed Airy line ensemble
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Airy Brownian Dyson LineEnsemble
open scoped Topology BoundedContinuousFunction

noncomputable section

theorem eventually_integral_physicalEdgeEnsembleLaw_eq_gibbsTestAverage
    {k m : ℕ} {a b : ℝ} (hab : a < b)
    (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ) :
    ∀ᶠ n in atTop,
      (∫ L, ψ (exteriorEvaluations I L,extractBlock a b k m L)
        ∂(physicalEdgeEnsembleLaw n : Measure Ensemble)) =
        ∫ L, gibbsTestAverage 1 I ψ L ∂(physicalEdgeEnsembleLaw n : Measure Ensemble) := by
  let K := Icc a b ∪ range (fun i : I => i.val.val.2)
  have hK : IsCompact K := isCompact_Icc.union (Set.finite_range _).isCompact
  obtain ⟨R₀,hR₀⟩ := (hK.image continuous_abs).bddAbove
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hTime (t : ℝ) (ht : t ∈ K) : |t| ≤ R :=
    (hR₀ (mem_image_of_mem abs ht)).trans (le_max_right _ _)
  have hStep : ∀ᶠ n in atTop, hermiteEdgeStep n < 1/(2*R) :=
    (tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds).eventually_lt_const (by positivity)
  let N := max (k+m+1) (I.sup fun i => i.val.1)
  filter_upwards [eventually_gt_atTop N,hStep] with n hn hStep
  have hn₀ : 0 < n := (Nat.zero_le N).trans_lt hn
  have hRank : k+m+1 < n := (le_max_left _ _).trans_lt hn
  have hI (i : I) : i.val.val.1 < n := ((Finset.le_sup (f := fun i : ExteriorIndex k m a b =>
    i.val.1) i.property).trans (le_max_right _ _)).trans_lt hn
  have hClip (t : ℝ) (ht : t ∈ K) : |hermiteEdgeStep n*t| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg (hermiteEdgeStep_pos hn₀).le]
    refine (mul_le_mul hStep.le (hTime t ht) (abs_nonneg _) (by positivity)).trans ?_
    have h₂ : 2*R ≠ 0 := by positivity
    rw [div_mul_eq_mul_div,show 1*R/(2*R) = (1:ℝ)/2 by field_simp]
  exact integral_physicalEdgeEnsembleLaw_eq_gibbsTestAverage hRank hab
    (fun t ht => hClip t (Or.inl ht)) I hI
    (fun i => hClip i.val.val.2 (Or.inr (mem_range_self i))) ψ

private theorem measurableSet_strictlyOrderedEnsemble :
    MeasurableSet {L : Ensemble | StrictlyOrdered L} := by
  let g (j r : ℕ) (L : Ensemble) : UnitPath :=
    (L j-L (j+1)).comp (physicalTime (-(r+1:ℝ)) (r+1))
  let P := {f : UnitPath | ∀ u, 0 < f u}
  have hG (j r : ℕ) : Continuous (g j r) :=
    (ContinuousMap.continuous_precomp _).comp ((continuous_apply j).sub (continuous_apply (j+1)))
  have hP : IsOpen P := isOpen_positiveUnitPaths
  have hEq : {L : Ensemble | StrictlyOrdered L} = ⋂ j, ⋂ r, (g j r) ⁻¹' P := by
    ext L
    simp only [mem_setOf_eq,mem_iInter,mem_preimage,P,g,ContinuousMap.comp_apply,
      ContinuousMap.sub_apply,sub_pos,StrictlyOrdered]
    refine ⟨fun h j r u => h j _,fun h j t => ?_⟩
    obtain ⟨r,hr⟩ := exists_nat_gt |t|
    have hr' : |t| ≤ (r+1:ℝ) := by linarith only [hr]
    have ht := abs_le.mp hr'
    let a : ℝ := -(r+1:ℝ)
    let b : ℝ := r+1
    have hab : a < b := by
      have hb : 0 < (r+1:ℝ) := by positivity
      dsimp only [a,b]
      linarith only [hb]
    let u : UnitTime := ⟨(t-a)/(b-a),div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩
    have he : physicalTime a b u = t := by
      rw [physicalTime_apply]
      change a+(b-a)*((t-a)/(b-a)) = t
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne']
      ring
    simpa only [a,b,he] using h j r u
  rw [hEq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun r =>
    (hP.preimage (hG j r)).measurableSet

theorem ae_strictlyOrdered_scaledParabolicAiry {A : Measure Ensemble}
    (hA : ∀ᵐ L ∂A, StrictlyOrdered L) :
    ∀ᵐ L ∂A.map scaledParabolicAiry, StrictlyOrdered L := by
  apply (ae_map_iff measurable_scaledParabolicAiry.aemeasurable
    measurableSet_strictlyOrderedEnsemble).mpr
  filter_upwards [hA] with L hL
  intro j t
  simp only [scaledParabolicAiry,affineParabolicAiry,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    smul_eq_mul,zero_mul,add_zero]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hL j t) _) (by positivity)

theorem hasBrownianGibbs_of_softEdgeEnsembleLaw_weakLimit
    {A : ProbabilityMeasure Ensemble} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    (hA : ∀ᵐ L ∂(A : Measure Ensemble), StrictlyOrdered L) :
    HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry) := by
  have hPhys := tendsto_physicalEdgeEnsembleLaw_of_tendsto_softEdge hφ hWeak
  apply hasBrownianGibbs_of_weakLimit_eventual_tests (by norm_num : (0:ℝ)<1) hPhys
    (ae_strictlyOrdered_scaledParabolicAiry hA)
  intro a b k m hab I ψ
  exact hφ.tendsto_atTop.eventually
    (eventually_integral_physicalEdgeEnsembleLaw_eq_gibbsTestAverage hab I ψ)

/-- The extended Airy determinantal law has a continuous realization
whose parabolic shift is diffusion-one Brownian Gibbs. -/
theorem exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge :
    ∃ A : ProbabilityMeasure Ensemble, IsStationaryAiryLaw (A : Measure Ensemble) ∧
      HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry) := by
  obtain ⟨A,hA,φ,hφ,hWeak⟩ := exists_stationaryAiryLaw_of_HermiteEdge
  exact ⟨A,hA,hasBrownianGibbs_of_softEdgeEnsembleLaw_weakLimit hφ hWeak hA.2.1⟩

end

end AggarwalHuang
