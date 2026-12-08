import SixVertexJams.GeometricLPPBoundaryObservations

/-!
# Boundary observation laws at converging exit times
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory ProbabilityTheory Probe Brownian
open scoped ENNReal Topology

noncomputable section

def clippedBoundaryTime {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (-T) T :=
  ⟨max (-T) (min T t), le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem continuous_clippedBoundaryTime {T : ℝ} (hT : 0 ≤ T) :
    Continuous (clippedBoundaryTime hT) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clippedBoundaryTime_eq {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    clippedBoundaryTime hT t = ⟨t, ht⟩ := by
  apply Subtype.ext
  change max (-T) (min T t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem abs_exitTime {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (n : ℕ) (a : AxisEntrance n n) :
    |exitTime q n a| = (exitIndex a : ℝ) / geometricEdgeHorizontal q (n+1) := by
  have h : 0 < geometricEdgeHorizontal q (n+1) := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
  cases a with
  | inl i =>
    simp only [exitTime, exitIndex, Sum.elim_inl, abs_div, abs_neg, abs_of_pos h, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (by positivity)]
  | inr i =>
    simp only [exitTime, exitIndex, Sum.elim_inr, abs_div, abs_of_pos h, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (by positivity)]

def limitingBoundaryObservationLaw {ι : Type*} [Fintype ι] (rL rR : ℝ) (τ : ι → ℝ) :
    ProbabilityMeasure (ι → ℝ) :=
  let F (B : ContinuousPath) (i : ι) := Real.sqrt 2 * B (τ i) +
    ((2*rL) * max (-(τ i)) 0 + (2*rR) * max (τ i) 0)
  have hF : Continuous F := continuous_pi fun i =>
    (continuous_const.mul (continuous_eval_const (τ i))).add continuous_const
  let law : ProbabilityMeasure ContinuousPath := ⟨twoSidedBrownianMeasure, inferInstance⟩
  ProbabilityMeasure.map law hF.measurable.aemeasurable

/-- Any finite family of lattice exits with convergent rescaled times sees
the corresponding independent two-sided Brownian boundary values. -/
theorem tendsto_boundaryObservationLaw {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ)
    (a : ∀ n : ℕ, ι → AxisEntrance n n) {τ : ι → ℝ}
    (hTime : ∀ i, Tendsto (fun n => exitTime q n (a n i)) atTop (𝓝 (τ i)))
    {T S : ℝ} (hT : 0 < T) (hTS : T < S) (hτ : ∀ i, τ i ∈ Ioo (-T) T)
    (M : ℕ → ℕ) (hMle : ∀ n, M n ≤ n)
    (hM : Tendsto M atTop atTop)
    (hMS : Tendsto (fun n => (M n : ℝ)/geometricEdgeHorizontal q n) atTop (𝓝 S)) :
    Tendsto (fun n => boundaryObservationLaw q hq h₁ rL rR (a n)) atTop
      (𝓝 (limitingBoundaryObservationLaw rL rR τ)) := by
  have hS : 0 < S := hT.trans hTS
  have hNext : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  let U := C(Icc (-T) T, ℝ)
  let v (n : ℕ) (i : ι) := clippedBoundaryTime hT.le (exitTime q n (a n i))
  let v₀ (i : ι) : Icc (-T) T := ⟨τ i, ⟨(hτ i).1.le, (hτ i).2.le⟩⟩
  have hV : Tendsto v atTop (𝓝 v₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hv := ((continuous_clippedBoundaryTime hT.le).continuousAt.tendsto.comp (hTime i))
    rw [clippedBoundaryTime_eq hT.le (show τ i ∈ Icc (-T) T from (v₀ i).property)] at hv
    exact hv
  let μ (n : ℕ) := criticalBoundaryWindowLaw q hq h₁ rL rR T S hS (M (n+1)) (n+1)
  let μ₀ := boundaryWindowLaw T (⟨S,hS⟩, Real.sqrt (2*S), Real.sqrt (2*S), 2*rL, 2*rR)
    brownianUnitLaw brownianUnitLaw
  have hμ : Tendsto μ atTop (𝓝 μ₀) :=
    (tendsto_criticalBoundaryWindowLaw hq h₁ rL rR T hS M hM hMS).comp hNext
  have hVdirac := continuous_pointLaw.continuousAt.tendsto.comp hV
  have hPair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hVdirac.prodMk_nhds hμ)
  let E (p : (ι → Icc (-T) T) × U) (i : ι) := p.2 (p.1 i)
  have hE : Continuous E := continuous_pi fun i =>
    continuous_eval.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))
  have hJ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hE
  have hOut : ((pointLaw v₀).prod μ₀).map hE.measurable.aemeasurable =
      limitingBoundaryObservationLaw rL rR τ := by
    apply Subtype.ext
    change ((Measure.dirac v₀).prod (μ₀ : Measure U)).map E = _
    rw [Measure.dirac_prod, Measure.map_map hE.measurable measurable_prodMk_left]
    have hMeasure : (μ₀ : Measure U) = _ := boundaryWindowLaw_brownian_eq T hS hTS.le (2*rL) (2*rR)
    rw [hMeasure, Measure.map_map (hE.measurable.comp measurable_prodMk_left) (by
      exact (ContinuousMap.continuous_restrict _).measurable.comp (by
        unfold shiftedBoundaryBrownianPath
        fun_prop))]
    unfold limitingBoundaryObservationLaw
    congr 1
    funext B i
    change Real.sqrt 2 * B (τ i) + ((2*rL) * max (-(τ i)) 0) +
      ((2*rR) * max (τ i) 0) = _
    ring
  change Tendsto (fun n => ((pointLaw (v n)).prod (μ n)).map hE.measurable.aemeasurable)
    atTop (𝓝 (((pointLaw v₀).prod μ₀).map hE.measurable.aemeasurable)) at hJ
  rw [hOut] at hJ
  apply hJ.congr'
  have hW : ∀ᶠ n in atTop, ∀ i, exitTime q n (a n i) ∈ Ioc (-T) T := by
    rw [eventually_all]
    intro i
    exact ((hTime i).eventually (Ioo_mem_nhds (hτ i).1 (hτ i).2)).mono fun _ h => ⟨h.1,h.2.le⟩
  have hB : ∀ᶠ n in atTop, T < (M (n+1) : ℝ)/geometricEdgeHorizontal q (n+1) :=
    (hMS.comp hNext).eventually_const_lt hTS
  have hScope : ∀ᶠ n in atTop, S/2 ≤ (M (n+1) : ℝ)/geometricEdgeHorizontal q (n+1) :=
    ((hMS.comp hNext).eventually_const_lt (show S/2 < S by linarith)).mono fun _ h => h.le
  filter_upwards [hW, hB, hScope, (hM.comp hNext).eventually_gt_atTop 0] with n hnW hnB hnS hm
  have hW' (i : ι) : exitTime q n (a n i) ∈ Icc (-T) T := ⟨(hnW i).1.le,(hnW i).2⟩
  have hCut (i : ι) : exitIndex (a n i) ≤ M (n+1) := by
    have hA : |exitTime q n (a n i)| ≤ T := abs_le.mpr (hW' i)
    rw [abs_exitTime hq h₁] at hA
    have hH := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
    exact_mod_cast le_of_lt ((div_lt_div_iff_of_pos_right hH).mp (hA.trans_lt hnB))
  apply Subtype.ext
  change ((Measure.dirac (v n)).prod (μ n : Measure U)).map E = _
  have hObs := boundaryObservationLaw_eq_window_eval hq h₁ rL rR hS
    (m := M (n+1)) (n := n) (show 0 < M (n+1) from hm) (hMle (n+1)) (a n) hnS hCut hW'
  rw [Measure.dirac_prod, Measure.map_map hE.measurable measurable_prodMk_left]
  refine Eq.trans ?_ hObs.symm
  congr 1
  funext p i
  change p (clippedBoundaryTime hT.le (exitTime q n (a n i))) = p ⟨exitTime q n (a n i), hW' i⟩
  rw [clippedBoundaryTime_eq hT.le (hW' i)]

end

end SixVertexJams.GeometricLPP
