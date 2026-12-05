module

public import HalfSpaceKPZ.Polymer.FullSpaceOpposedSlabDecoupling
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Independent narrow-wedge limits at diverging scaled separation -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Conditional on the scalar crossover law, two parabolically restored
narrow-wedge heights whose separation diverges on the landscape scale
converge jointly to independent GUE Tracy–Widom variables. -/
theorem tendstoInDistribution_fullSHEParabolicHeight_pair_of_divergingTarget
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T y : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hy : ∀ N, 0 < y N)
    (hScale : Tendsto T atTop atTop) (hFar : Tendsto y atTop atTop) :
    TendstoInDistribution (fun N ω ↦
      (fullSHEParabolicHeightAfterCut F (hT N) 0 0 zero_lt_one ω,
        fullSHEParabolicHeightAfterCut F (hT N) 0 (y N) zero_lt_one ω))
      atTop id (fun _ ↦ whiteNoiseLaw) (gueTracyWidomMeasure.prod gueTracyWidomMeasure) := by
  obtain ⟨D,mD,_,_⟩ := nonempty_continuousSHEVersion_dirichlet.some.exists_jointlyMeasurable
  let δ (j : ℕ) : ℝ := (1/2)*(1/((j:ℝ)+1))
  have hδ₀ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hδ (j : ℕ) : δ j < 1 := by
    unfold δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have h := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hδLim : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/2:ℝ)
  let X (j N : ℕ) (ω : NoiseTests → ℝ) :=
    (fullSHEParabolicHeightAfterCut F (hT N) (δ j) 0 (hδ j) ω,
      fullSHEParabolicHeightAfterCut F (hT N) (δ j) (y N) (hδ j) ω)
  let Z (j : ℕ) (p : ℝ × ℝ) := (p.1*(1-δ j)^(1/3:ℝ),p.2*(1-δ j)^(1/3:ℝ))
  have mX j N : Measurable (X j N) :=
    (measurable_fullSHEParabolicHeightAfterCut F mF (hT N) (δ j) 0 (hδ j)).prodMk
      (measurable_fullSHEParabolicHeightAfterCut F mF (hT N) (δ j) (y N) (hδ j))
  have m0 N : Measurable (fun ω ↦ (fullSHEParabolicHeightAfterCut F (hT N) 0 0 zero_lt_one ω,
      fullSHEParabolicHeightAfterCut F (hT N) 0 (y N) zero_lt_one ω)) :=
    (measurable_fullSHEParabolicHeightAfterCut F mF (hT N) 0 0 zero_lt_one).prodMk
      (measurable_fullSHEParabolicHeightAfterCut F mF (hT N) 0 (y N) zero_lt_one)
  have hFixed j : TendstoInDistribution (X j) atTop (Z j) (fun _ ↦ whiteNoiseLaw)
      (gueTracyWidomMeasure.prod gueTracyWidomMeasure) :=
    tendstoInDistribution_fullSHEParabolicHeight_cut_pair_of_divergingTarget
      D F mD mF hLaw T y hT hy hScale hFar (hδ₀ j) (hδ j)
  have hLim : TendstoInDistribution Z atTop id
      (fun _ ↦ gueTracyWidomMeasure.prod gueTracyWidomMeasure)
      (gueTracyWidomMeasure.prod gueTracyWidomMeasure) := by
    refine tendstoInDistribution_of_ae_tendsto (fun j ↦ ?_) measurable_id.aemeasurable ?_
    · have hm : Measurable (Z j) :=
        (measurable_fst.mul_const _).prodMk (measurable_snd.mul_const _)
      exact hm.aemeasurable
    · filter_upwards with p
      have hr : Tendsto (fun j ↦ (1-δ j)^(1/3:ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero,one_rpow,Function.comp_def] using
          (continuous_rpow_const (by norm_num : 0 ≤ (1/3:ℝ))).continuousAt.tendsto.comp
            (tendsto_const_nhds.sub hδLim : Tendsto (fun j ↦ 1-δ j) atTop (𝓝 (1-0)))
      simpa only [Z,mul_one,id_eq,Prod.mk.eta] using (hr.const_mul p.1).prodMk_nhds (hr.const_mul p.2)
  refine tendstoInDistribution_of_convergenceTogether m0 mX hFixed hLim ?_
  intro r hr ε hε
  let E (j N : ℕ) (a : ℝ) : Set (NoiseTests → ℝ) := {ω |
    r ≤ dist (fullSHEParabolicHeightAfterCut F (hT N) (δ j) a (hδ j) ω)
      (fullSHEParabolicHeightAfterCut F (hT N) 0 a zero_lt_one ω)}
  have hSmall := eventually_measure_fullSHEParabolicHeight_startCut_le_of_crossoverLaw
    F mF hLaw T hT hScale δ hδ hδLim hr (ENNReal.ofReal_pos.mpr (half_pos hε))
  filter_upwards [hSmall] with j hj
  refine Eventually.of_forall fun N ↦ ?_
  have hL : whiteNoiseLaw.real (E j N 0) ≤ ε/2 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hj N 0) |>.trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  have hR : whiteNoiseLaw.real (E j N (y N)) ≤ ε/2 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hj N (y N)) |>.trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  change whiteNoiseLaw.real {ω | r ≤ dist (X j N ω)
    (fullSHEParabolicHeightAfterCut F (hT N) 0 0 zero_lt_one ω,
      fullSHEParabolicHeightAfterCut F (hT N) 0 (y N) zero_lt_one ω)} ≤ ε
  rw [show {ω | r ≤ dist (X j N ω)
      (fullSHEParabolicHeightAfterCut F (hT N) 0 0 zero_lt_one ω,
        fullSHEParabolicHeightAfterCut F (hT N) 0 (y N) zero_lt_one ω)} =
      E j N 0 ∪ E j N (y N) by
        ext ω
        simp only [X,E,Prod.dist_eq,le_max_iff,mem_ofPred_eq,mem_union]]
  exact (measureReal_union_le _ _).trans (by linarith only [hL,hR])

end HalfSpaceKPZ.Polymer
