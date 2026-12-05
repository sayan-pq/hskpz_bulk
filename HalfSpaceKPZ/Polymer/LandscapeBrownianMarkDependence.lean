module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianMarkedAnchoredRow
import Mathlib.Probability.Distributions.Gaussian.Real
import HalfSpaceKPZ.Polymer.LandscapeUnitSheetColumnEnvelope
import HalfSpaceKPZ.Polymer.LandscapeUnitSheetOnePoint
import HalfSpaceKPZ.Polymer.LandscapeBrownianVariationalStationarity
import HalfSpaceKPZ.Polymer.FullSpaceStationaryIncrements

/-! # The stationary Brownian input mark retains dependence on output increments -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_sub_eq_zero_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ} (mX : Measurable X) (mY : Measurable Y)
    (hLaw : μ.map X = μ.map Y) (hInt : Integrable (X-Y) μ) : ∫ p, (X-Y) p ∂μ = 0 := by
  let C (n : ℕ) (x : ℝ) := max (-(n:ℝ)) (min (n:ℝ) x)
  have hC (n : ℕ) : LipschitzWith 1 (C n) :=
    (LipschitzWith.id.const_min (n:ℝ)).const_max (-(n:ℝ))
  have mC (n : ℕ) : Measurable (C n) := (hC n).continuous.measurable
  have hBd (n : ℕ) (x : ℝ) : ‖C n x‖ ≤ n := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)) (min_le_left _ _)⟩
  have hI (Z : Ω → ℝ) (mZ : Measurable Z) (n : ℕ) : Integrable (C n ∘ Z) μ :=
    (integrable_const (n:ℝ)).mono' ((mC n).comp mZ).aestronglyMeasurable (ae_of_all _ fun p ↦ hBd n (Z p))
  have hZero (n : ℕ) : (∫ p, C n (X p)-C n (Y p) ∂μ) = 0 := by
    change (∫ p, (C n ∘ X) p-(C n ∘ Y) p ∂μ) = 0
    rw [integral_sub (hI X mX n) (hI Y mY n)]
    simp only [Function.comp_def]
    rw [← integral_map mX.aemeasurable (mC n).aestronglyMeasurable,
      ← integral_map mY.aemeasurable (mC n).aestronglyMeasurable,hLaw,sub_self]
  have hLim : Tendsto (fun n ↦ ∫ p, C n (X p)-C n (Y p) ∂μ) atTop (𝓝 (∫ p, (X-Y) p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p ↦ ‖(X-Y) p‖)
    · intro n
      exact (((mC n).comp mX).sub ((mC n).comp mY)).aestronglyMeasurable
    · exact hInt.norm
    · intro n
      apply ae_of_all
      intro p
      simpa only [dist_eq_norm_sub,NNReal.coe_one,one_mul,Pi.sub_apply] using (hC n).dist_le_mul (X p) (Y p)
    · apply ae_of_all
      intro p
      refine tendsto_const_nhds.congr' ?_
      have h := tendsto_natCast_atTop_atTop (R := ℝ)
      filter_upwards [h.eventually_ge_atTop |X p|,h.eventually_ge_atTop |Y p|] with n h₁ h₂
      have hX := abs_le.mp h₁
      have hY := abs_le.mp h₂
      change X p-Y p = C n (X p)-C n (Y p)
      rw [show C n (X p) = X p by exact (congrArg (max (-(n:ℝ))) (min_eq_right hX.2)).trans (max_eq_right hX.1),
        show C n (Y p) = Y p by exact (congrArg (max (-(n:ℝ))) (min_eq_right hY.2)).trans (max_eq_right hY.1)]
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr fun n ↦ (hZero n).symm)

/-- If the stationary output is independent of the input mark, the
source-zero row has the same observed law as that stationary output. -/
theorem map_landscapeOriginRow_eq_of_brownianMarkedRewards_factor
    {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → ℝ) (b : ℝ)
    (observe : (ι → ℝ) → (κ → ℝ)) (co : Continuous observe)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (hμ : ∀ᵐ F ∂μ.toMeasure, ∀ i, ∃ U : ℝ, ∀ x, F (x,y i) ≤ U-a*x^2)
    (ρ : ProbabilityMeasure ℝ) (ν : ProbabilityMeasure (κ → ℝ))
    (hFactor : (brownianPathPairLaw.prod μ.toMeasure).map (landscapeBrownianMarkedRewards b y observe) =
      ρ.toMeasure.prod ν.toMeasure) :
    μ.toMeasure.map (fun F ↦ observe (fun i ↦ F (0,y i))) = ν.toMeasure := by
  let G (n : ℕ) (p : BrownianPathPair × C(ℝ × ℝ,ℝ)) := observe (landscapeWholeLineMaxRewards y
    (landscapeBrownianStartPath b p.1-landscapeSourceConePenalty n,p.2))
  let Q (n : ℕ) := (brownianPathPairLaw.toProbabilityMeasure.prod μ).map (G n)
  have hQ (n : ℕ) : (Q n).toMeasure = (ρ.toMeasure.withDensity (landscapeBrownianConeDensity n) univ) • ν.toMeasure := by
    unfold Q
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.coe_toProbabilityMeasure]
    unfold G
    rw [map_landscapeBrownianConeRewards_eq_weighted μ.toMeasure n b y observe co.measurable,hFactor]
    rw [← prod_withDensity_left (measurable_landscapeBrownianConeDensity n),Measure.map_snd_prod]
  have hP (n : ℕ) : Q n = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    have h := congrArg (fun m : Measure (κ → ℝ) ↦ m univ) (hQ n)
    rw [measure_univ (μ := (Q n).toMeasure),smul_apply,measure_univ (μ := ν.toMeasure),smul_eq_mul,mul_one] at h
    rw [hQ n,← h,one_smul]
  have hLim := tendsto_landscapeBrownianConeRewardLaws y b observe co μ ha hμ
  have hEq := tendsto_nhds_unique hLim (tendsto_const_nhds.congr fun n ↦ (hP n).symm)
  have h := congrArg ProbabilityMeasure.toMeasure hEq
  simpa only [ProbabilityMeasure.toMeasure_map] using h

/-- An independent mark would transfer a zero-mean stationary
increment to a source-zero row with parabolic one-point shifts. Those
laws have different increment means at every nonzero target. -/
theorem landscapeBrownianMarkedIncrementRewards_ne_centeredGaussian_product
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : y ≠ 0)
    (hμ : ∀ z : ℝ, ∀ᵐ F ∂μ.toMeasure, ∃ U : ℝ, ∀ x, F (x,z) ≤ U-a*x^2)
    (hSame : μ.toMeasure.map (fun F ↦ F (0,y)+y^2) = μ.toMeasure.map (fun F ↦ F (0,0)))
    (ρ : ProbabilityMeasure ℝ) (v : ℝ≥0) :
    (brownianPathPairLaw.prod μ.toMeasure).map (landscapeBrownianMarkedIncrementRewards 0 (fun _ : Unit ↦ y)) ≠
      ρ.toMeasure.prod ((gaussianReal 0 v).map (fun z (_ : Unit) ↦ z)) := by
  let q (i : Option Unit) := i.elim (0:ℝ) (fun _ ↦ y)
  let O (z : Option Unit → ℝ) (i : Unit) := z (some i)-z none
  have cO : Continuous O := continuous_pi fun i ↦ (continuous_apply (some i)).sub (continuous_apply none)
  let H (z : ℝ) (_ : Unit) := z
  have mH : Measurable H := Measurable.of_eval fun _ ↦ measurable_id
  let ν := (gaussianReal 0 v).toProbabilityMeasure.map H
  intro hFactor
  have hF : (brownianPathPairLaw.prod μ.toMeasure).map (landscapeBrownianMarkedRewards 0 q O) =
      ρ.toMeasure.prod ν.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact hFactor
  have he := map_landscapeOriginRow_eq_of_brownianMarkedRewards_factor q 0 O cO μ ha
    (ae_all_iff.mpr fun i ↦ hμ (q i)) ρ ν hF
  let D (F : C(ℝ × ℝ,ℝ)) := F (0,y)-F (0,0)
  have mD : Measurable D := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hD : μ.toMeasure.map D = gaussianReal 0 v := by
    let U (F : C(ℝ × ℝ,ℝ)) := O (fun i ↦ F (0,q i))
    let E (f : Unit → ℝ) := f ()
    have mU : Measurable U := cO.measurable.comp (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (0,q i))
    have mE : Measurable E := measurable_pi_apply ()
    change μ.toMeasure.map U = ν.toMeasure at he
    have h := congrArg (fun m : Measure (Unit → ℝ) ↦ m.map E) he
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map mE mH,Measure.map_map mE mU,
      show E ∘ U = D from rfl,show E ∘ H = id from rfl,Measure.coe_toProbabilityMeasure,Measure.map_id] at h
    exact h
  have hInt : Integrable D μ.toMeasure := by
    apply (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable mD.aemeasurable).1
    rw [hD]
    exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal 1)
  have hMean : (∫ F, D F ∂μ.toMeasure) = 0 := by
    change (∫ F, id (D F) ∂μ.toMeasure) = 0
    rw [← integral_map mD.aemeasurable (aestronglyMeasurable_id (μ := μ.toMeasure.map D)),hD]
    simp only [id_eq,integral_id_gaussianReal]
  let X (F : C(ℝ × ℝ,ℝ)) := F (0,y)+y^2
  let Y (F : C(ℝ × ℝ,ℝ)) := F (0,0)
  have mX : Measurable X := (ContinuousMap.measurable_eval _).add_const _
  have mY : Measurable Y := ContinuousMap.measurable_eval _
  have hXY : X-Y = fun F ↦ D F+y^2 := by funext F; simp only [Pi.sub_apply,X,Y,D]; ring
  have hZero := integral_sub_eq_zero_of_map_eq mX mY hSame (hXY ▸ hInt.add (integrable_const (y^2)))
  have hPos : 0 < y^2 := sq_pos_of_ne_zero hy
  rw [hXY,integral_add hInt (integrable_const _),hMean,integral_const,probReal_univ,one_smul,zero_add] at hZero
  exact hPos.ne' hZero

/-- On every actual unit-sheet cluster, the mark and a stationary
Gaussian increment cannot have a product law at a nonzero target. -/
theorem landscapeBrownianMarkedIncrementRewards_ne_centeredGaussian_product_of_actualCluster
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hμ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ))
    {y : ℝ} (hy : y ≠ 0) (ρ : ProbabilityMeasure ℝ) (v : ℝ≥0) :
    (brownianPathPairLaw.prod μ.toMeasure).map (landscapeBrownianMarkedIncrementRewards 0 (fun _ : Unit ↦ y)) ≠
      ρ.toMeasure.prod ((gaussianReal 0 v).map (fun z (_ : Unit) ↦ z)) := by
  have hEnv (z : ℝ) : ∀ᵐ L ∂μ.toMeasure, ∃ U : ℝ, ∀ x, L (x,z) ≤ U-(1/4:ℝ)*x^2 := by
    have h := ae_landscapeUnitSheetColumn_quadratic_of_tendsto F mF hLaw T hT hScale Y mY hY μ hμ z
    filter_upwards [h] with L h
    obtain ⟨U,hU⟩ := h
    exact ⟨U,fun x ↦ by linarith only [hU x]⟩
  have hS : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) μ.toMeasure := by
    refine ⟨fun n ↦ (mY n).aemeasurable,measurable_id.aemeasurable,?_⟩
    have hI : (μ.toMeasure.map id).toProbabilityMeasure = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [Measure.coe_toProbabilityMeasure,Measure.map_id]
    rw [hI]
    exact hμ
  have hPoint (z : ℝ) : μ.toMeasure.map (fun L ↦ L (0,z)+z^2) = gueTracyWidomMeasure := by
    let E (L : C(ℝ × ℝ,ℝ)) := L (0,z)
    let A (x : ℝ) := x+z^2
    let B (x : ℝ) := x-(z-0)^2
    have mE : Measurable E := ContinuousMap.measurable_eval _
    have mA : Measurable A := measurable_id.add_const _
    have mB : Measurable B := measurable_id.sub_const _
    change μ.toMeasure.map (A ∘ E) = _
    rw [← Measure.map_map mA mE,map_landscapeUnitSheet_onePoint_eq_of_tendstoInDistribution F mF hLaw T hT hScale Y hY μ hS,
      Measure.map_map mA mB]
    have hAB : A ∘ B = id := by funext x; simp [A,B]
    rw [hAB,Measure.map_id]
  have hz : μ.toMeasure.map (fun L ↦ L (0,0)) = gueTracyWidomMeasure := by simpa only [zero_pow (by norm_num : 2 ≠ 0),add_zero] using hPoint 0
  exact landscapeBrownianMarkedIncrementRewards_ne_centeredGaussian_product μ (by norm_num) hy hEnv
    ((hPoint y).trans hz.symm) ρ v

/-- In the actual stationary variational law the Brownian input mark
is dependent on the output increment to every positive target. -/
theorem not_indepFun_landscapeBrownianMark_stationaryIncrement_of_actualCluster
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hμ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ))
    {y : ℝ} (hy : 0 < y) :
    let J := landscapeBrownianMarkedIncrementRewards 0 (fun _ : Unit ↦ y)
    ¬ IndepFun (Prod.fst ∘ J) (Prod.snd ∘ J) (brownianPathPairLaw.prod μ.toMeasure) := by
  let M := brownianPathPairLaw.prod μ.toMeasure
  let J := landscapeBrownianMarkedIncrementRewards 0 (fun _ : Unit ↦ y)
  let q (i : Option Unit) := i.elim (0:ℝ) (fun _ ↦ y)
  let O (z : Option Unit → ℝ) (i : Unit) := z (some i)-z none
  have mO : Measurable O := Measurable.of_eval fun i ↦ (measurable_pi_apply (some i)).sub (measurable_pi_apply none)
  have mJ : Measurable J := measurable_landscapeBrownianMarkedRewards 0 q O mO
  let ρ := (M.map (Prod.fst ∘ J)).toProbabilityMeasure
  let c := √(2:ℝ)
  let v : ℝ≥0 := NNReal.mk (c^2) (sq_nonneg _) * y.toNNReal
  let H (z : ℝ) (_ : Unit) := z
  have mH : Measurable H := Measurable.of_eval fun _ ↦ measurable_id
  have hB : HasLaw (fun p ↦ landscapeBrownianStart 0 p y) (gaussianReal 0 v) brownianPathPairLaw := by
    have h := gaussianReal_const_mul (hasLaw_twoSidedBrownianPath_increment hy.le) c
    rw [mul_zero,sub_zero] at h
    simpa only [landscapeBrownianStart,c,v,twoSidedBrownianPath_zero,sub_zero,zero_mul,add_zero] using h
  have hOut : M.map (Prod.snd ∘ J) = (gaussianReal 0 v).map H := by
    let PS := Prod.map (landscapeBrownianStartPath 0) (id : C(ℝ × ℝ,ℝ) → C(ℝ × ℝ,ℝ))
    have mPS : Measurable PS := (measurable_landscapeBrownianStartPath 0).prodMap measurable_id
    let G (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) (_ : Unit) :=
      landscapeWholeLineMaxRewards (fun _ : Unit ↦ y) p ()-
      landscapeWholeLineMaxRewards (fun _ : Unit ↦ 0) p ()
    have mG : Measurable G := Measurable.of_eval fun _ ↦
      ((measurable_pi_apply ()).comp (measurable_landscapeWholeLineMaxRewards _)).sub
        ((measurable_pi_apply ()).comp (measurable_landscapeWholeLineMaxRewards _))
    have hEq : Prod.snd ∘ J = G ∘ PS := by funext p i; cases i; rfl
    rw [hEq,← Measure.map_map mG mPS]
    unfold M PS
    rw [← Measure.map_prod_map _ _ (measurable_landscapeBrownianStartPath 0) measurable_id,Measure.map_id]
    have h := map_landscapeBrownianWholeLineMaxRewards_centered_eq F mF T hT hScale Y mY hY 0 (fun _ : Unit ↦ y) hμ
    have mB : Measurable (fun p ↦ landscapeBrownianStart 0 p y) :=
      (ContinuousMap.measurable_eval y).comp (measurable_landscapeBrownianStartPath 0)
    rw [show (fun p (i : Unit) ↦ landscapeBrownianStart 0 p y) = H ∘ (fun p ↦ landscapeBrownianStart 0 p y) from rfl,
      ← Measure.map_map mH mB] at h
    rw [hB.map_eq] at h
    exact h
  change ¬ IndepFun (Prod.fst ∘ J) (Prod.snd ∘ J) M
  intro hI
  have hFact := (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp mJ).aemeasurable
    (measurable_snd.comp mJ).aemeasurable).mp hI
  have hJ : (fun p ↦ ((Prod.fst ∘ J) p,(Prod.snd ∘ J) p)) = J := by funext p; exact Prod.eta _
  rw [hJ,hOut] at hFact
  exact (landscapeBrownianMarkedIncrementRewards_ne_centeredGaussian_product_of_actualCluster
    F mF (fullSHEAiryCrossoverLaw F) T hT hScale Y mY hY μ hμ hy.ne' ρ v) hFact

end HalfSpaceKPZ.Polymer
