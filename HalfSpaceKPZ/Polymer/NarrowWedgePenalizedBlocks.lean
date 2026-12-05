module

public import HalfSpaceKPZ.Polymer.NarrowWedgeBlockLaplace
import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Continuous initial profiles approximating deterministic blocks -/

noncomputable section
public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A continuous finite logarithmic profile rewards the stated block
heights and penalizes distance from each block linearly. -/
@[expose] def penalizedBlockProfile {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ M : ℝ) (y b : ι → ℝ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ finiteTerminalMaximum (fun i ↦ -b i-M*infDist x (Icc (y i-δ) (y i+δ))),
    continuous_finiteTerminalMaximum.comp (continuous_pi fun i ↦ continuous_const.sub
      (continuous_const.mul (lipschitz_infDist_pt (s := Icc (y i-δ) (y i+δ))).continuous))⟩

theorem penalizedBlockProfile_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ M : ℝ) (y b : ι → ℝ) (x : ℝ) :
    penalizedBlockProfile δ M y b x = finiteTerminalMaximum (fun i ↦ -b i-M*infDist x (Icc (y i-δ) (y i+δ))) := rfl

theorem lipschitzWith_penalizedBlockProfile {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : ℝ) {M : ℝ} (hM : 0 ≤ M) (y b : ι → ℝ) :
    LipschitzWith M.toNNReal (penalizedBlockProfile δ M y b) := by
  let F (x : ℝ) (i : ι) := -b i-M*infDist x (Icc (y i-δ) (y i+δ))
  have hOne (x z : ℝ) : finiteTerminalMaximum (F x)-finiteTerminalMaximum (F z) ≤ M*dist x z := by
    obtain ⟨i,hi,hF⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (F x)
    have hz : F z i ≤ finiteTerminalMaximum (F z) := Finset.le_sup' (F z) hi
    have hBound := (lipschitz_infDist_pt (s := Icc (y i-δ) (y i+δ))).dist_le_mul z x
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hBound
    have hD := (le_abs_self (infDist z (Icc (y i-δ) (y i+δ))-
      infDist x (Icc (y i-δ) (y i+δ)))).trans hBound
    have hMul := mul_le_mul_of_nonneg_left hD hM
    rw [show finiteTerminalMaximum (F x) = F x i from hF,Real.dist_eq,abs_sub_comm]
    unfold F at hz ⊢
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.coe_toNNReal _ hM,Real.dist_eq (penalizedBlockProfile δ M y b x),
    penalizedBlockProfile_apply,penalizedBlockProfile_apply]
  have h := hOne z x
  rw [dist_comm z x] at h
  exact abs_le.mpr ⟨by linarith,hOne x z⟩

/-- The ordinary deterministic-profile test is taken on a single
enclosing support interval. -/
@[expose] def terminalProfileMaximum (L R : ℝ) (h f : C(ℝ,ℝ)) : ℝ :=
  sSup ((⇑(f+h)) '' Icc L R)

theorem continuous_terminalProfileMaximum (L R : ℝ) (h : C(ℝ,ℝ)) : Continuous (terminalProfileMaximum L R h) := by
  apply isCompact_Icc.continuous_sSup (f := fun (g : C(ℝ,ℝ)) (x : ℝ) ↦ g x+h x)
  exact continuous_eval.add (h.continuous.comp continuous_snd)

/-- Positive-temperature test against a continuous deterministic log
reward on a single support interval. -/
@[expose] def terminalProfileLogPartition (β L R : ℝ) (h f : C(ℝ,ℝ)) : ℝ :=
  compactLaplaceValue β L R (f+h)

theorem measurable_terminalProfileLogPartition (β L R : ℝ) (h : C(ℝ,ℝ)) :
    Measurable (terminalProfileLogPartition β L R h) :=
  (measurable_compactLaplaceValue_paths β L R).comp (continuous_id.add continuous_const).measurable

theorem tendsto_probabilityMeasure_map_terminalProfileLogPartition
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) {L R : ℝ} (hLR : L < R) (h : C(ℝ,ℝ))
    {μ : ℕ → ProbabilityMeasure C(ℝ,ℝ)} {ν : ProbabilityMeasure C(ℝ,ℝ)}
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n ↦ (μ n).map (terminalProfileLogPartition (β n) L R h)) atTop
      (𝓝 (ν.map (terminalProfileMaximum L R h))) := by
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous hμ
    (fun n ↦ terminalProfileLogPartition (β n) L R h) (terminalProfileMaximum L R h)
    (fun n ↦ measurable_terminalProfileLogPartition (β n) L R h)
    (continuous_terminalProfileMaximum L R h).measurable
  exact ae_of_all _ fun f ↦ tendsto_compactLaplaceValue_paths (hβ.comp tendsto_fst)
    (tendsto_snd.add tendsto_const_nhds) hLR

private theorem le_terminalProfileMaximum (L R : ℝ) (h f : C(ℝ,ℝ)) {x : ℝ} (hx : x ∈ Icc L R) :
    f x+h x ≤ terminalProfileMaximum L R h f :=
  le_csSup (isCompact_Icc.image (f+h).continuous).bddAbove (mem_image_of_mem (⇑(f+h)) hx)

/-- Penalizing distance to the target blocks at diverging strength
recovers the hard block test for every continuous path on the enclosing
compact interval. -/
theorem tendsto_terminalProfileMaximum_penalizedBlocks
    {ι : Type*} [Fintype ι] [Nonempty ι] {δ L R : ℝ} (hδ : 0 ≤ δ)
    (y b : ι → ℝ) (hLR : L ≤ R) (hInto : ∀ i, Icc (y i-δ) (y i+δ) ⊆ Icc L R) (f : C(ℝ,ℝ)) :
    Tendsto (fun M : ℝ ↦ terminalProfileMaximum L R (penalizedBlockProfile δ M y b) f) atTop
      (𝓝 (terminalBlockMaximum δ y b f)) := by
  let K := Icc L R
  let J (i : ι) := Icc (y i-δ) (y i+δ)
  let H := terminalBlockMaximum δ y b f
  let P (M : ℝ) := penalizedBlockProfile δ M y b
  let S (M : ℝ) := terminalProfileMaximum L R (P M) f
  have hJ (i : ι) : (J i).Nonempty := nonempty_Icc.mpr (by linarith)
  have hHi (i : ι) : sSup (f '' J i)-b i ≤ H :=
    Finset.le_sup' (fun i ↦ sSup (f '' J i)-b i) (Finset.mem_univ i)
  have hPoint (i : ι) {x : ℝ} (hx : x ∈ J i) : f x-b i ≤ H :=
    (sub_le_sub_right (le_csSup (isCompact_Icc.image f.continuous).bddAbove (mem_image_of_mem f hx)) _).trans (hHi i)
  have hLower (M : ℝ) : H ≤ S M := by
    apply Finset.sup'_le Finset.univ_nonempty _
    intro i _
    obtain ⟨x,hx,hMax⟩ := isCompact_Icc.exists_isMaxOn (hJ i) f.continuous.continuousOn
    have hSup : sSup (f '' J i) = f x := by
      apply IsGreatest.csSup_eq
      refine ⟨mem_image_of_mem f hx,?_⟩
      rintro v ⟨z,hz,hv⟩
      rw [← hv]
      exact hMax hz
    rw [hSup]
    have hI : -b i ≤ P M x := by
      rw [show P M x = _ from penalizedBlockProfile_apply δ M y b x]
      have hi := Finset.le_sup' (fun i ↦ -b i-M*infDist x (J i)) (Finset.mem_univ i)
      rw [infDist_zero_of_mem hx,mul_zero,sub_zero] at hi
      exact hi
    exact (by linarith : f x-b i ≤ f x+P M x).trans (le_terminalProfileMaximum L R (P M) f (hInto i hx))
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall fun M ↦ ha.trans_le (hLower M),?_⟩
  intro a ha
  let ε := (a-H)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨r,hr,hMod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
  obtain ⟨C,hC⟩ := (isCompact_Icc.image f.continuous).bddAbove
  let B := finiteTerminalMaximum (fun i ↦ -b i)
  have hB (i : ι) : -b i ≤ B := Finset.le_sup' (fun i ↦ -b i) (Finset.mem_univ i)
  let M₀ := max 0 ((C+B-H)/r)
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have hM₀ : 0 ≤ M := (le_max_left _ _).trans hM
  have hM₁ : C+B-H ≤ M*r := (div_le_iff₀ hr).mp ((le_max_right _ _).trans hM)
  have hAll (x : ℝ) (hx : x ∈ K) (i : ι) : f x+(-b i-M*infDist x (J i)) ≤ H+ε := by
    by_cases h : infDist x (J i) < r
    · obtain ⟨z,hz,hd⟩ := (infDist_lt_iff (hJ i)).mp h
      have hDiff := hMod x hx z (hInto i hz) hd
      rw [Real.dist_eq,abs_lt] at hDiff
      have hPos : 0 ≤ M*infDist x (J i) := mul_nonneg hM₀ infDist_nonneg
      linarith [hPoint i hz,hDiff.2]
    · have hFar := mul_le_mul_of_nonneg_left (le_of_not_gt h) hM₀
      have hCx := hC (mem_image_of_mem f hx)
      linarith [hB i]
  have hS : S M ≤ H+ε := by
    have hc : Continuous (fun x : ℝ ↦ f x+P M x) := f.continuous.add (P M).continuous
    obtain ⟨x,hx,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR) hc.continuousOn
    have hSup : S M = f x+P M x := by
      apply IsGreatest.csSup_eq
      refine ⟨mem_image_of_mem (⇑(f+P M)) hx,?_⟩
      rintro v ⟨z,hz,hv⟩
      rw [← hv]
      exact hMax hz
    rw [hSup,show P M x = _ from penalizedBlockProfile_apply δ M y b x]
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ -b i-M*infDist x (J i))
    change f x+finiteTerminalMaximum (fun i ↦ -b i-M*infDist x (J i)) ≤ _
    rw [show finiteTerminalMaximum (fun i ↦ -b i-M*infDist x (J i)) =
      -b i-M*infDist x (J i) from hi]
    exact hAll x hx i
  exact hS.trans_lt (by dsimp [ε]; linarith)

end HalfSpaceKPZ.Polymer
