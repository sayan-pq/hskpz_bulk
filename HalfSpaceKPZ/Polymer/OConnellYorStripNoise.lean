module

public import HalfSpaceKPZ.Polymer.OConnellYorAnnealed
public import HalfSpaceKPZ.Probability.GaussianField
import HalfSpaceKPZ.Probability.BrownianPathVersion
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # A white-noise realization of the independent Brownian polymer lines -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- Unit-width spatial strip for the line numbered `n`. -/
@[expose] def oySpatialStrip (n : ℕ) : Set ℝ := Ico (n:ℝ) ((n:ℝ)+1)

theorem measurableSet_oySpatialStrip (n : ℕ) : MeasurableSet (oySpatialStrip n) := measurableSet_Ico

private theorem disjoint_oySpatialStrip {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (oySpatialStrip m) (oySpatialStrip n) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · have hn : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast h
    exact Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (hn.trans (le_max_right _ _)))
  · have hm : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast h
    exact Ico_disjoint_Ico.mpr ((min_le_right _ _).trans (hm.trans (le_max_left _ _)))

theorem volume_oyStripRectangle_ne_top (n : ℕ) (a b : ℝ) :
    (volume : Measure (ℝ × ℝ)) (oySpatialStrip n ×ˢ Ioc a b) ≠ ∞ := by
  change (volume.prod volume : Measure (ℝ × ℝ)) (oySpatialStrip n ×ˢ Ioc a b) ≠ ∞
  rw [Measure.prod_prod,oySpatialStrip,Real.volume_Ico,Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The white-noise test for one line increment, using the half-open
time interval prescribed by the two endpoints. -/
@[expose] noncomputable def oyStripIncrementTest (n : ℕ) (a b : ℝ) : NoiseTests :=
  indicatorConstLp 2 ((measurableSet_oySpatialStrip n).prod measurableSet_Ioc)
    (μ := volume) (s := oySpatialStrip n ×ˢ Ioc a b) (volume_oyStripRectangle_ne_top n a b) (1:ℝ)

theorem coeFn_oyStripIncrementTest (n : ℕ) (a b : ℝ) :
    ⇑(oyStripIncrementTest n a b) =ᵐ[volume]
      (oySpatialStrip n ×ˢ Ioc a b).indicator (fun _ ↦ (1:ℝ)) :=
  indicatorConstLp_coeFn

theorem inner_oyStripIncrementTest_same (n : ℕ) (a b c d : ℝ) :
    ⟪oyStripIncrementTest n a b,oyStripIncrementTest n c d⟫_ℝ =
      max 0 (min b d-max a c) := by
  rw [oyStripIncrementTest,oyStripIncrementTest,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ := volume) _ _
      (volume_oyStripRectangle_ne_top n a b) (volume_oyStripRectangle_ne_top n c d),
    prod_inter_prod,inter_self,Ioc_inter_Ioc]
  change (volume.prod volume : Measure (ℝ × ℝ)).real
    (oySpatialStrip n ×ˢ Ioc (max a c) (min b d)) = _
  rw [measureReal_prod_prod,oySpatialStrip,Real.volume_real_Ico,Real.volume_real_Ioc]
  simp [max_comm]

theorem inner_oyStripIncrementTest_of_ne {m n : ℕ} (hmn : m ≠ n) (a b c d : ℝ) :
    ⟪oyStripIncrementTest m a b,oyStripIncrementTest n c d⟫_ℝ = 0 := by
  rw [oyStripIncrementTest,oyStripIncrementTest,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ := volume) _ _
      (volume_oyStripRectangle_ne_top m a b) (volume_oyStripRectangle_ne_top n c d),
    prod_inter_prod,Set.disjoint_iff_inter_eq_empty.mp (disjoint_oySpatialStrip hmn)]
  simp

theorem oyStripIncrementTest_sub (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    oyStripIncrementTest n a c-oyStripIncrementTest n a b = oyStripIncrementTest n b c := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (oyStripIncrementTest n a c) (oyStripIncrementTest n a b),
    coeFn_oyStripIncrementTest n a c,coeFn_oyStripIncrementTest n a b,
    coeFn_oyStripIncrementTest n b c] with z hz hac hab' hbc'
  rw [hz,Pi.sub_apply,hac,hab',hbc']
  by_cases h : z.1 ∈ oySpatialStrip n
  · by_cases hz₀ : z.2 ∈ Ioc a b
    · have hz₁ : z.2 ∈ Ioc a c := ⟨hz₀.1,hz₀.2.trans hbc⟩
      have hz₂ : z.2 ∉ Ioc b c := fun hh ↦ (not_lt_of_ge hz₀.2) hh.1
      simp [h,hz₀,hz₁,hz₂]
    · have hz₁ : z.2 ∈ Ioc a c ↔ z.2 ∈ Ioc b c := by
        constructor
        · intro hh
          exact ⟨lt_of_not_ge fun hh' ↦ hz₀ ⟨hh.1,hh'⟩,hh.2⟩
        · exact fun hh ↦ ⟨hab.trans_lt hh.1,hh.2⟩
      by_cases hz₂ : z.2 ∈ Ioc b c
      · simp [h,hz₀,hz₁.mpr hz₂,hz₂]
      · have hnot : z.2 ∉ Ioc a c := fun hh ↦ hz₂ (hz₁.mp hh)
        simp [h,hz₀,hnot,hz₂]
  · simp [h]

theorem continuous_oyStripPrimitive (n : ℕ) : Continuous (oyStripIncrementTest n 0) := by
  have hDist (a b : ℝ) : dist (oyStripIncrementTest n 0 a) (oyStripIncrementTest n 0 b)^2 =
      |max 0 a-max 0 b| := by
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      inner_oyStripIncrementTest_same,inner_oyStripIncrementTest_same,inner_oyStripIncrementTest_same]
    simp only [min_self,max_self,sub_zero]
    rcases le_total a b with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr (max_le_max_left 0 h))]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr (max_le_max_left 0 h))]
      ring
  apply Metric.continuous_iff.mpr
  intro a ε hε
  refine ⟨ε^2,by positivity,fun b hb ↦ ?_⟩
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [hDist]
  exact (show |max 0 b-max 0 a| ≤ dist b a by
    simpa only [max_comm 0 b,max_comm 0 a,Real.dist_eq] using abs_max_sub_max_le_abs b a 0).trans_lt hb

private noncomputable def oyBranchTest (n : ℕ) (positive : Bool) (v : ℝ≥0) : NoiseTests :=
  if positive then oyStripIncrementTest n 0 v else oyStripIncrementTest n (-(v:ℝ)) 0

private theorem inner_oyBranchTest (n : ℕ) (e : Bool) (u v : ℝ≥0) :
    ⟪oyBranchTest n e u,oyBranchTest n e v⟫_ℝ = min (u:ℝ) (v:ℝ) := by
  cases e
  · simp only [oyBranchTest,Bool.false_eq_true,ite_false,inner_oyStripIncrementTest_same,min_self,zero_sub,
      max_neg_neg,neg_neg]
    exact max_eq_right (le_min u.coe_nonneg v.coe_nonneg)
  · simp only [oyBranchTest,ite_true,inner_oyStripIncrementTest_same,max_self,sub_zero]
    exact max_eq_right (le_min u.coe_nonneg v.coe_nonneg)

private theorem isPreBrownianReal_oyBranch (n : ℕ) (e : Bool) :
    IsPreBrownianReal (fun v (ω : NoiseTests → ℝ) ↦ ω (oyBranchTest n e v)) whiteNoiseLaw := by
  have hG := (GaussianField.isGaussianProcess_coordinate (id : NoiseTests → NoiseTests)).comp_right
    (oyBranchTest n e)
  apply hG.isPreBrownianReal_of_covariance
  · intro v
    exact GaussianField.integral_coordinate id _
  · intro u v huv
    change cov[GaussianField.coordinate (oyBranchTest n e u),
      GaussianField.coordinate (oyBranchTest n e v); GaussianField.law id] = (u:ℝ)
    rw [GaussianField.covariance_coordinate]
    simp only [id_eq,inner_oyBranchTest,min_eq_left (show (u:ℝ) ≤ (v:ℝ) from huv)]

private noncomputable def oyRawBranch (n : ℕ) (e : Bool) (ω : NoiseTests → ℝ) (v : ℝ≥0) : ℝ :=
  ω (oyBranchTest n e v)

private theorem hasLaw_oyRawBranch (n : ℕ) (e : Bool) :
    HasLaw (oyRawBranch n e) preBrownianLaw whiteNoiseLaw := by
  have hM : Measurable (oyRawBranch n e) := Measurable.of_eval fun v ↦ measurable_pi_apply _
  refine ⟨hM.aemeasurable,?_⟩
  have hProj : IsProjectiveLimit (whiteNoiseLaw.map (oyRawBranch n e))
      BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict hM]
    exact ((isPreBrownianReal_oyBranch n e).hasLaw I).map_eq
  exact hProj.unique (fun I ↦ (isPreBrownianReal_eval.hasLaw I).map_eq)

private theorem exists_oyCylinderBrownianPath :
    ∃ Q : (ℝ≥0 → ℝ) → C(ℝ≥0,ℝ), Measurable Q ∧
      HasLaw Q brownianPathLaw preBrownianLaw ∧
      ∀ v : ℝ≥0, (fun x ↦ Q x v) =ᵐ[preBrownianLaw] fun x ↦ x v := by
  obtain ⟨B,hB,hEq⟩ := exists_brownianReal_modification isPreBrownianReal_eval
  obtain ⟨Q,hMQ,hLQ,hBQ⟩ := exists_measurable_brownianPath_of_isBrownianReal hB
  exact ⟨Q,hMQ,hLQ,fun v ↦ ((hEq v).trans (hBQ.mono fun ω h ↦ h v)).symm⟩

private noncomputable def oyCylinderBrownianPath : (ℝ≥0 → ℝ) → C(ℝ≥0,ℝ) :=
  Classical.choose exists_oyCylinderBrownianPath

private theorem measurable_oyCylinderBrownianPath : Measurable oyCylinderBrownianPath :=
  (Classical.choose_spec exists_oyCylinderBrownianPath).1

private theorem hasLaw_oyCylinderBrownianPath :
    HasLaw oyCylinderBrownianPath brownianPathLaw preBrownianLaw :=
  (Classical.choose_spec exists_oyCylinderBrownianPath).2.1

private theorem ae_oyCylinderBrownianPath_eval (v : ℝ≥0) :
    (fun x ↦ oyCylinderBrownianPath x v) =ᵐ[preBrownianLaw] fun x ↦ x v :=
  (Classical.choose_spec exists_oyCylinderBrownianPath).2.2 v

private noncomputable def oyWhiteNoiseBranch (n : ℕ) (e : Bool) (ω : NoiseTests → ℝ) : C(ℝ≥0,ℝ) :=
  oyCylinderBrownianPath (oyRawBranch n e ω)

private theorem measurable_oyWhiteNoiseBranch (n : ℕ) (e : Bool) :
    Measurable (oyWhiteNoiseBranch n e) :=
  measurable_oyCylinderBrownianPath.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private theorem hasLaw_oyWhiteNoiseBranch (n : ℕ) (e : Bool) :
    HasLaw (oyWhiteNoiseBranch n e) brownianPathLaw whiteNoiseLaw :=
  hasLaw_oyCylinderBrownianPath.comp (hasLaw_oyRawBranch n e)

/-- A realization of the independent positive and negative Brownian
branches using their positive- and negative-time white-noise strips. -/
noncomputable def oyWhiteNoiseSample (ω : NoiseTests → ℝ) (n : ℕ) : BrownianPathPair :=
  (oyWhiteNoiseBranch n true ω,oyWhiteNoiseBranch n false ω)

theorem measurable_oyWhiteNoiseSample : Measurable oyWhiteNoiseSample :=
  Measurable.of_eval fun n ↦ (measurable_oyWhiteNoiseBranch n true).prodMk
    (measurable_oyWhiteNoiseBranch n false)

private theorem ae_oyWhiteNoiseBranch_eval (n : ℕ) (e : Bool) (v : ℝ≥0) :
    (fun ω ↦ oyWhiteNoiseBranch n e ω v) =ᵐ[whiteNoiseLaw] fun ω ↦ ω (oyBranchTest n e v) := by
  have hm : MeasurePreserving (oyRawBranch n e) whiteNoiseLaw preBrownianLaw :=
    ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,(hasLaw_oyRawBranch n e).map_eq⟩
  exact hm.quasiMeasurePreserving.ae_eq_comp (ae_oyCylinderBrownianPath_eval v)

/-- Nonnegative-time Brownian increments are the corresponding white-noise
strip integrals under the realization. -/
theorem ae_oyWhiteNoiseSample_increment (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (fun ω ↦ oyBrownianLines (oyWhiteNoiseSample ω) n b-
      oyBrownianLines (oyWhiteNoiseSample ω) n a) =ᵐ[whiteNoiseLaw]
      ⇑(whiteNoiseIntegral (oyStripIncrementTest n a b)) := by
  let A := oyStripIncrementTest n 0 a
  let B := oyStripIncrementTest n 0 b
  have hLin : ⇑(whiteNoiseIntegral (B-A)) =ᵐ[whiteNoiseLaw]
      fun ω ↦ whiteNoiseIntegral B ω-whiteNoiseIntegral A ω := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hb := ha.trans hab
  have eA := ae_oyWhiteNoiseBranch_eval n true a.toNNReal
  have eB := ae_oyWhiteNoiseBranch_eval n true b.toNNReal
  simp only [oyBranchTest,ite_true,Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb] at eA eB
  have hA (ω : NoiseTests → ℝ) : oyBrownianLines (oyWhiteNoiseSample ω) n a =
      oyWhiteNoiseBranch n true ω a.toNNReal-oyWhiteNoiseBranch n true ω 0 := by
    have h := twoSidedBrownianPath_nonneg (oyWhiteNoiseSample ω n) a.toNNReal
    simpa only [Real.coe_toNNReal _ ha,oyBrownianLines,oyWhiteNoiseSample] using h
  have hB (ω : NoiseTests → ℝ) : oyBrownianLines (oyWhiteNoiseSample ω) n b =
      oyWhiteNoiseBranch n true ω b.toNNReal-oyWhiteNoiseBranch n true ω 0 := by
    have h := twoSidedBrownianPath_nonneg (oyWhiteNoiseSample ω n) b.toNNReal
    simpa only [Real.coe_toNNReal _ hb,oyBrownianLines,oyWhiteNoiseSample] using h
  have hT : B-A = oyStripIncrementTest n a b := oyStripIncrementTest_sub n ha hab
  filter_upwards [eA,eB,coeFn_whiteNoiseIntegral A,coeFn_whiteNoiseIntegral B,hLin] with ω e₁ e₂ h₁ h₂ hL
  rw [← hT,hL,h₁,h₂,hA,hB]
  rw [e₁,e₂]
  ring

private theorem ae_oyStripIncrementTest_support (n : ℕ) (a b : ℝ) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∉ oySpatialStrip n ×ˢ Ioc a b →
      oyStripIncrementTest n a b z = 0 :=
  (coeFn_oyStripIncrementTest n a b).mono fun _ hz h ↦
    hz.trans (indicator_of_notMem h _)

private def oyBranchSupport (n : ℕ) (e : Bool) : Set (ℝ × ℝ) :=
  oySpatialStrip n ×ˢ (if e then Ioi 0 else Iic 0)

private noncomputable def oyBranchSupportedTest (n : ℕ) (e : Bool) (v : ℝ≥0) :
    SupportedTests (oyBranchSupport n e) :=
  ⟨oyBranchTest n e v,by
    cases e
    · exact (ae_oyStripIncrementTest_support n (-(v:ℝ)) 0).mono fun _ hz h ↦
        hz fun h' ↦ h ⟨h'.1,h'.2.2⟩
    · exact (ae_oyStripIncrementTest_support n 0 v).mono fun _ hz h ↦
        hz fun h' ↦ h ⟨h'.1,h'.2.1⟩⟩

private theorem hasLaw_oyWhiteNoiseSample_coord (n : ℕ) :
    HasLaw (fun ω ↦ oyWhiteNoiseSample ω n) brownianPathPairLaw whiteNoiseLaw := by
  have hS : Pairwise fun i j ↦ Disjoint (oyBranchSupport n i) (oyBranchSupport n j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact disjoint_left.mpr fun z hz₁ hz₂ ↦ not_lt_of_ge hz₁.2 hz₂.2
    · exact disjoint_left.mpr fun z hz₁ hz₂ ↦ not_lt_of_ge hz₂.2 hz₁.2
    · exact (hij rfl).elim
  have hI : iIndepFun (oyWhiteNoiseBranch n) whiteNoiseLaw :=
    (iIndepFun_whiteNoise_of_disjoint (oyBranchSupport n) hS).comp
      (fun e w ↦ oyCylinderBrownianPath (fun v ↦ w (oyBranchSupportedTest n e v)))
      (fun e ↦ measurable_oyCylinderBrownianPath.comp
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  have hp := (hI.indepFun (i := true) (j := false) (by decide)).map_prod_eq_prod_map_map
    (measurable_oyWhiteNoiseBranch n true).aemeasurable (measurable_oyWhiteNoiseBranch n false).aemeasurable
  exact ⟨((measurable_pi_apply n).comp measurable_oyWhiteNoiseSample).aemeasurable,
    hp.trans (congrArg₂ Measure.prod (hasLaw_oyWhiteNoiseBranch n true).map_eq
      (hasLaw_oyWhiteNoiseBranch n false).map_eq)⟩

private noncomputable def oyFullStripSupportedTest (n : ℕ) (e : Bool) (v : ℝ≥0) :
    SupportedTests (oySpatialStrip n ×ˢ univ) :=
  ⟨oyBranchTest n e v,(oyBranchSupportedTest n e v).property.mono fun _ hz h ↦
    hz fun h' ↦ h ⟨h'.1,mem_univ _⟩⟩

/-- The realization has the original product law on actual Brownian paths. -/
theorem hasLaw_oyWhiteNoiseSample : HasLaw oyWhiteNoiseSample oyBrownianLaw whiteNoiseLaw := by
  have hS : Pairwise fun m n ↦ Disjoint (oySpatialStrip m ×ˢ (univ : Set ℝ))
      (oySpatialStrip n ×ˢ (univ : Set ℝ)) := by
    intro m n hmn
    exact disjoint_left.mpr fun z hm hn ↦ disjoint_left.mp (disjoint_oySpatialStrip hmn) hm.1 hn.1
  have hI : iIndepFun (fun n ω ↦ oyWhiteNoiseSample ω n) whiteNoiseLaw :=
    (iIndepFun_whiteNoise_of_disjoint (fun n ↦ oySpatialStrip n ×ˢ univ) hS).comp
      (fun n w ↦ (oyCylinderBrownianPath (fun v ↦ w (oyFullStripSupportedTest n true v)),
        oyCylinderBrownianPath (fun v ↦ w (oyFullStripSupportedTest n false v))))
      (fun n ↦ (measurable_oyCylinderBrownianPath.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).prodMk
        (measurable_oyCylinderBrownianPath.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hasLaw_oyWhiteNoiseSample_coord
    measurable_oyWhiteNoiseSample.aemeasurable).mp hI

end HalfSpaceKPZ.Polymer
