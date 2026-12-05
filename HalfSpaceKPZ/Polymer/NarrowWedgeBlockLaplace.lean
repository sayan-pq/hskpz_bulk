module

public import HalfSpaceKPZ.Polymer.FullSpaceNarrowWedgeAtomicTests
public import HalfSpaceKPZ.Polymer.CompactLaplacePrinciple
import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap

/-! # Soft and hard narrow-wedge tests on short spatial intervals -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The soft terminal test integrates over each atom's symmetric interval,
with each interval carrying its own exponential reward. -/
@[expose] def terminalBlockLogPartition {ι : Type*} [Fintype ι]
    (β δ : ℝ) (y b : ι → ℝ) (f : C(ℝ,ℝ)) : ℝ :=
  finiteTerminalLogPartition β
    (fun i ↦ compactLaplaceValue β (y i-δ) (y i+δ) f-b i)

/-- The zero-temperature interval test takes the largest of the rewarded
interval suprema. -/
@[expose] def terminalBlockMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : ℝ) (y b : ι → ℝ) (f : C(ℝ,ℝ)) : ℝ :=
  finiteTerminalMaximum (fun i ↦ sSup (f '' Icc (y i-δ) (y i+δ))-b i)

theorem measurable_compactLaplaceValue_paths (β a b : ℝ) :
    Measurable (fun f : C(ℝ,ℝ) ↦ compactLaplaceValue β a b f) := by
  have h : Continuous (fun q : C(ℝ,ℝ) × ℝ ↦ exp (β*q.1 q.2)) :=
    continuous_exp.comp (continuous_eval.const_mul _)
  have m := h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc a b))
  exact m.measurable.log.div_const β

/-- Finite soft interval tests are measurable on continuous paths. -/
theorem measurable_terminalBlockLogPartition {ι : Type*} [Fintype ι]
    (β δ : ℝ) (y b : ι → ℝ) : Measurable (terminalBlockLogPartition β δ y b) := by
  unfold terminalBlockLogPartition finiteTerminalLogPartition
  refine (Finset.measurable_sum _ (fun i _ ↦ ?_)).log.div_const _
  exact ((measurable_compactLaplaceValue_paths β _ _).sub_const (b i)).const_mul β |>.exp

/-- Hard interval tests are continuous in the compact-open topology. -/
theorem continuous_terminalBlockMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : ℝ) (y b : ι → ℝ) : Continuous (terminalBlockMaximum δ y b) := by
  apply continuous_finiteTerminalMaximum.comp
  apply continuous_pi
  intro i
  exact (isCompact_Icc.continuous_sSup (f := fun (g : C(ℝ,ℝ)) x ↦ g x) continuous_eval).sub continuous_const

theorem tendsto_compactLaplaceValue_paths {α : Type*} {l : Filter α}
    {β : α → ℝ} (hβ : Tendsto β l atTop)
    {g : α → C(ℝ,ℝ)} {f : C(ℝ,ℝ)} (hg : Tendsto g l (𝓝 f)) {a b : ℝ} (hab : a<b) :
    Tendsto (fun n ↦ compactLaplaceValue (β n) a b (g n)) l (𝓝 (sSup (f '' Icc a b))) := by
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hg (Icc a b) isCompact_Icc
  obtain ⟨z,hz,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) f.continuous.continuousOn
  have hz' : IsGreatest (f '' Icc a b) (f z) :=
    ⟨mem_image_of_mem _ hz,by rintro _ ⟨x,hx,rfl⟩; exact hMax hx⟩
  rw [hz'.csSup_eq]
  exact tendsto_compactLaplaceValue hab hβ (Eventually.of_forall fun n ↦ (g n).continuous.continuousOn)
    f.continuous.continuousOn hU hz hMax

/-- The finite soft interval test converges when the path and inverse
temperature vary jointly. -/
theorem tendsto_terminalBlockLogPartition {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : Type*} {l : Filter α} {β : α → ℝ} (hβ : Tendsto β l atTop)
    {δ : ℝ} (hδ : 0<δ) (y b : ι → ℝ)
    {g : α → C(ℝ,ℝ)} {f : C(ℝ,ℝ)} (hg : Tendsto g l (𝓝 f)) :
    Tendsto (fun n ↦ terminalBlockLogPartition (β n) δ y b (g n)) l
      (𝓝 (terminalBlockMaximum δ y b f)) := by
  let H (n : α) (i : ι) := compactLaplaceValue (β n) (y i-δ) (y i+δ) (g n)-b i
  let J (i : ι) := sSup (f '' Icc (y i-δ) (y i+δ))-b i
  have hH : Tendsto H l (𝓝 J) := tendsto_pi_nhds.mpr fun i ↦
    (tendsto_compactLaplaceValue_paths hβ hg (by linarith : y i-δ<y i+δ)).sub_const _
  have hMax := continuous_finiteTerminalMaximum.continuousAt.tendsto.comp hH
  have hE : Tendsto (fun n ↦ log (Fintype.card ι)/β n) l (𝓝 0) := hβ.const_div_atTop _
  have hP : ∀ᶠ n in l, finiteTerminalMaximum (H n) ≤ terminalBlockLogPartition (β n) δ y b (g n) ∧
      terminalBlockLogPartition (β n) δ y b (g n) ≤ finiteTerminalMaximum (H n)+log (Fintype.card ι)/β n := by
    filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with n hn
    exact finiteTerminalMaximum_le_logPartition_le hn (H n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hMax
    (show Tendsto (fun n ↦ finiteTerminalMaximum (H n)+log (Fintype.card ι)/β n) l (𝓝 (finiteTerminalMaximum J)) by
      simpa only [add_zero,Function.comp_apply] using hMax.add hE)
  exacts [hP.mono (fun _ h ↦ h.1),hP.mono (fun _ h ↦ h.2)]

/-- In the compact-open weak topology, evaluating a soft interval test at
diverging inverse temperature converges to its hard-maximum law. -/
theorem tendsto_probabilityMeasure_map_terminalBlockLogPartition
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) {δ : ℝ} (hδ : 0<δ) (y b : ι → ℝ)
    {μ : ℕ → ProbabilityMeasure C(ℝ,ℝ)} {ν : ProbabilityMeasure C(ℝ,ℝ)}
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n ↦ (μ n).map (terminalBlockLogPartition (β n) δ y b)) atTop
      (𝓝 (ν.map (terminalBlockMaximum δ y b))) := by
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous hμ
    (fun n ↦ terminalBlockLogPartition (β n) δ y b) (terminalBlockMaximum δ y b)
    (fun n ↦ measurable_terminalBlockLogPartition (β n) δ y b)
    (continuous_terminalBlockMaximum δ y b).measurable
  exact ae_of_all _ fun f ↦ tendsto_terminalBlockLogPartition (hβ.comp tendsto_fst) hδ y b tendsto_snd

private theorem tendsto_intervalSupRadius {α : Type*} {l : Filter α} {δ : α → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hpos : ∀ᶠ n in l, 0≤δ n) (x : ℝ) (f : C(ℝ,ℝ)) :
    Tendsto (fun n ↦ sSup (f '' Icc (x-δ n) (x+δ n))) l (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hfr⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
  filter_upwards [hpos,hδ.eventually_lt_const hr] with n hn hd
  have hx : x ∈ Icc (x-δ n) (x+δ n) := ⟨sub_le_self _ hn,le_add_of_nonneg_right hn⟩
  obtain ⟨z,hz,hM⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ f.continuous.continuousOn
  have hSup : sSup (f '' Icc (x-δ n) (x+δ n)) = f z := by
    apply IsGreatest.csSup_eq
    exact ⟨mem_image_of_mem f hz,by rintro _ ⟨w,hw,rfl⟩; exact hM hw⟩
  have hz' : dist z x < r := by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  rw [hSup]
  exact hfr hz'

/-- Shrinking all test intervals recovers the finite atomic maximum
on each continuous path. -/
theorem tendsto_terminalBlockMaximum_shrinking {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : Type*} {l : Filter α} {δ : α → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hpos : ∀ᶠ n in l, 0≤δ n) (y b : ι → ℝ) (f : C(ℝ,ℝ)) :
    Tendsto (fun n ↦ terminalBlockMaximum (δ n) y b f) l
      (𝓝 (finiteTerminalMaximum (fun i ↦ f (y i)-b i))) :=
  continuous_finiteTerminalMaximum.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ (tendsto_intervalSupRadius hδ hpos (y i) f).sub_const _)

end HalfSpaceKPZ.Polymer
