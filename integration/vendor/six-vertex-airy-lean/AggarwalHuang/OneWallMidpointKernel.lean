import AggarwalHuang.OneWallMidpoint
import AggarwalHuang.KernelCesaro

/-!
# Continuity of the one-wall midpoint update
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

private theorem map_independentMidpoint_centered {n : ℕ} (m : Fin n → ℝ) (v : NNReal) :
    (independentMidpointLaw (fun _ : Fin n => 0) v).map (fun z i => z i + m i) =
      independentMidpointLaw m v := by
  unfold independentMidpointLaw
  have h (i : Fin n) : AEMeasurable (fun z : ℝ => z + m i) (gaussianReal 0 v) :=
    (measurable_id.add_const _).aemeasurable
  rw [Measure.pi_map_pi h]
  simp [gaussianReal_map_add_const]

private theorem ae_independentMidpoint_noEqual {n : ℕ} (m : Fin n → ℝ)
    {v : NNReal} (hv : v ≠ 0) (l : Option ℝ) :
    ∀ᵐ z ∂independentMidpointLaw m v,
      (∀ i j : Fin n, i ≠ j → z i ≠ z j) ∧ ∀ a ∈ l, ∀ i, z i ≠ a := by
  have hEval (i : Fin n) : (independentMidpointLaw m v).map (fun z => z i) = gaussianReal (m i) v :=
    (measurePreserving_eval (fun j => gaussianReal (m j) v) i).map_eq
  have hAtom (i : Fin n) (a : ℝ) : (gaussianReal (m i) v) {a} = 0 := by
    rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hPair (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ z ∂independentMidpointLaw m v, z i ≠ z j := by
    have hi : Measurable (fun z : Fin n → ℝ => z i) := measurable_pi_apply i
    have hj : Measurable (fun z : Fin n → ℝ => z j) := measurable_pi_apply j
    have hI : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) (independentMidpointLaw m v) :=
      iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
    have hp := (indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).mp
      (hI.indepFun hij)
    rw [hEval i,hEval j] at hp
    apply (ae_map_iff (hi.prodMk hj).aemeasurable isClosed_diagonal.measurableSet.compl).mp
    rw [hp,ae_iff]
    simp only [not_not,setOf_mem_eq]
    rw [Measure.prod_apply isClosed_diagonal.measurableSet, ← lintegral_zero]
    exact lintegral_congr fun x => by
      change (gaussianReal (m j) v) {y | x = y} = 0
      simp only [eq_comm (a := x),setOf_eq_eq_singleton]
      exact hAtom j x
  have hAt (i : Fin n) (a : ℝ) : ∀ᵐ z ∂independentMidpointLaw m v, z i ≠ a := by
    have hi : Measurable (fun z : Fin n → ℝ => z i) := measurable_pi_apply i
    apply (ae_map_iff hi.aemeasurable (measurableSet_singleton a).compl).mp
    rw [hEval i,ae_iff]
    simpa only [mem_compl_iff,not_not,mem_singleton_iff,setOf_eq_eq_singleton] using hAtom i a
  apply Filter.Eventually.and
  · apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases he : i = j
    · exact ae_of_all _ (fun _ h => absurd he h)
    · exact (hPair i j he).mono fun _ h _ => h
  · cases l with
    | none => simp
    | some a =>
      filter_upwards [ae_all_iff.mpr (fun i => hAt i a)] with z hz
      simpa using hz

def lowerMidpointProbability {n : ℕ} {v : NNReal} (hv : v ≠ 0) (l : Option ℝ)
    (m : Fin n → ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨lowerMidpointLaw m v l,lowerMidpointLaw_isProbability m hv l⟩

/-- The one-wall midpoint law is weakly continuous in its Gaussian mean.
This holds on all means, including unordered or repeated mean coordinates. -/
theorem continuous_lowerMidpointLaw {n : ℕ} {v : NNReal} (hv : v ≠ 0) (l : Option ℝ) :
    Continuous (lowerMidpointProbability (n := n) hv l) := by
  rw [continuous_iff_continuousAt]
  intro m
  change Tendsto (lowerMidpointProbability hv l) (𝓝 m)
    (nhds (X := ProbabilityMeasure (Fin n → ℝ)) (lowerMidpointProbability hv l m))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let μ := independentMidpointLaw (fun _ : Fin n => 0) v
  let F (y z : Fin n → ℝ) (i : Fin n) := z i+y i
  let A := lowerMidpointRegion (n := n) l
  let A₀ (y : Fin n → ℝ) := F y ⁻¹' A
  have hF (y : Fin n → ℝ) : Continuous (F y) :=
    continuous_pi fun i => (continuous_apply i).add continuous_const
  have hF' (z : Fin n → ℝ) : Continuous (fun y => F y z) :=
    continuous_pi fun i => continuous_const.add (continuous_apply i)
  have hM : MeasurableSet A := measurableSet_lowerMidpointRegion _
  have hM₀ (y : Fin n → ℝ) : MeasurableSet (A₀ y) := (hF y).measurable hM
  have hAe : ∀ᵐ z ∂μ, (∀ i j : Fin n, i ≠ j → F m z i ≠ F m z j) ∧
      ∀ a ∈ l, ∀ i, F m z i ≠ a := by
    apply ae_of_ae_map (p := fun x => (∀ i j : Fin n, i ≠ j → x i ≠ x j) ∧
      ∀ a ∈ l, ∀ i, x i ≠ a) (hF m).measurable.aemeasurable
    rw [show μ.map (F m) = independentMidpointLaw m v from map_independentMidpoint_centered m v]
    exact ae_independentMidpoint_noEqual m hv l
  have hMem : ∀ᵐ z ∂μ, ∀ᶠ y : Fin n → ℝ in 𝓝 m, (z ∈ A₀ y ↔ z ∈ A₀ m) := by
    filter_upwards [hAe] with z hz
    have hEval (i : Fin n) : Continuous (fun y => F y z i) :=
      (continuous_apply i).comp (hF' z)
    have hLt (i j : Fin n) (hij : i ≠ j) :
        ∀ᶠ y : Fin n → ℝ in 𝓝 m, (F y z j < F y z i ↔ F m z j < F m z i) := by
      rcases (hz.1 i j hij).lt_or_gt with h | h
      · have hEv : ∀ᶠ y : Fin n → ℝ in 𝓝 m, F y z i < F y z j :=
          (isOpen_lt (hEval i) (hEval j)).mem_nhds h
        exact hEv.mono fun y hy => iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge h.le)
      · have hEv : ∀ᶠ y : Fin n → ℝ in 𝓝 m, F y z j < F y z i :=
          (isOpen_lt (hEval j) (hEval i)).mem_nhds h
        exact hEv.mono fun y hy => iff_of_true hy h
    have hWalls (a : ℝ) (ha : a ∈ l) (i : Fin n) :
        ∀ᶠ y : Fin n → ℝ in 𝓝 m, (a < F y z i ↔ a < F m z i) := by
      rcases (hz.2 a ha i).lt_or_gt with h | h
      · have hEv : ∀ᶠ y : Fin n → ℝ in 𝓝 m, F y z i < a :=
          (isOpen_lt (hEval i) continuous_const).mem_nhds h
        exact hEv.mono fun y hy => iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge h.le)
      · have hEv : ∀ᶠ y : Fin n → ℝ in 𝓝 m, a < F y z i :=
          (isOpen_lt continuous_const (hEval i)).mem_nhds h
        exact hEv.mono fun y hy => iff_of_true hy h
    have hStrict : ∀ᶠ y : Fin n → ℝ in 𝓝 m, StrictAnti (F y z) ↔ StrictAnti (F m z) := by
      have h := eventually_all.mpr fun i : Fin n =>
        eventually_all.mpr fun j : Fin n =>
          eventually_all.mpr fun hij : i < j => hLt i j hij.ne
      filter_upwards [h] with y hy
      exact ⟨fun h i j hij => (hy i j hij).mp (h hij),fun h i j hij => (hy i j hij).mpr (h hij)⟩
    cases l with
    | none =>
      filter_upwards [hStrict] with y hy
      simpa [A₀,A,lowerMidpointRegion] using hy
    | some a =>
      have h := eventually_all.mpr (hWalls a (by simp))
      filter_upwards [hStrict,h] with y hy hW
      simp only [A₀,Set.mem_preimage,A,lowerMidpointRegion,Set.mem_setOf_eq,Option.mem_some_iff]
      exact and_congr hy (by simpa using (forall_congr' hW))
  have hRestricted (g : BoundedContinuousFunction (Fin n → ℝ) ℝ) :
      Tendsto (fun y : Fin n → ℝ => ∫ z in A, g z ∂independentMidpointLaw y v)
        (𝓝 m) (𝓝 (∫ z in A, g z ∂independentMidpointLaw m v)) := by
    have he (y : Fin n → ℝ) :
        (∫ z in A, g z ∂independentMidpointLaw y v) =
          ∫ z, (A₀ y).indicator (g ∘ F y) z ∂μ := by
      rw [← map_independentMidpoint_centered y v,
        setIntegral_map hM g.continuous.measurable.aestronglyMeasurable (hF y).measurable.aemeasurable,
        integral_indicator (hM₀ y)]
      rfl
    simp_rw [he]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => ‖g‖)
    · exact Eventually.of_forall fun y =>
        ((g.continuous.comp (hF y)).measurable.indicator (hM₀ y)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ fun z => by
        by_cases hz : z ∈ A₀ y
        · simpa only [indicator_of_mem hz,Function.comp_apply] using g.norm_coe_le_norm (F y z)
        · rw [indicator_of_notMem hz,norm_zero]; exact norm_nonneg _
    · exact integrable_const _
    · filter_upwards [hMem] with z hz
      by_cases hm : z ∈ A₀ m
      · rw [indicator_of_mem hm]
        apply (((g.continuous.comp (hF' z)).tendsto m)).congr'
        exact hz.mono fun y hy => by
          change g (F y z) = (A₀ y).indicator (g ∘ F y) z
          rw [indicator_of_mem (hy.mpr hm)]
          rfl
      · rw [indicator_of_notMem hm]
        exact tendsto_const_nhds.congr' (hz.mono fun y hy =>
          (indicator_of_notMem (fun h => hm (hy.mp h)) _).symm)
  let one : BoundedContinuousFunction (Fin n → ℝ) ℝ := 1
  have hDen : (∫ _ in A, (1 : ℝ) ∂independentMidpointLaw m v) ≠ 0 := by
    have hP := (lowerMidpointLaw_isProbability m hv l).measure_univ
    rw [lowerMidpointLaw,ProbabilityTheory.cond,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul] at hP
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    apply ENNReal.toReal_ne_zero.mpr
    exact ⟨fun h => by simp [A,h] at hP,measure_ne_top _ _⟩
  have he (y : Fin n → ℝ) :
      (∫ z, f z ∂lowerMidpointLaw y v l) =
        (∫ z in A, f z ∂independentMidpointLaw y v) /
          (∫ _ in A, (1 : ℝ) ∂independentMidpointLaw y v) := by
    rw [lowerMidpointLaw,ProbabilityTheory.cond,integral_smul_measure,
      ENNReal.toReal_inv,smul_eq_mul,integral_const,measureReal_def,Measure.restrict_apply_univ,
      smul_eq_mul,mul_one,div_eq_inv_mul]
  change Tendsto (fun y => ∫ z, f z ∂lowerMidpointLaw y v l) (𝓝 m)
    (𝓝 (∫ z, f z ∂lowerMidpointLaw m v l))
  simp_rw [he]
  exact (hRestricted f).div (hRestricted one) hDen

end
end AggarwalHuang
