import AggarwalHuang.GapObservations
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Comparing gap probabilities in Section 19

The approximation of curve values in (19.5) gives a two-sided bound on the
gap errors. To bound the actual tail from below, evaluate the comparison
tail at the original threshold plus the error. To bound it from above,
evaluate the comparison tail at the threshold minus the error.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- An error at most `e` in each curve value gives error at most `2 * scale * e`
in its scaled adjacent gaps. -/
theorem blockGapObservation_abs_sub_le {m k : ℕ} (hk : k ≤ m)
    {scale e : ℝ} (hscale : 0 ≤ scale) (u : SixVertexJams.Brownian.UnitTime)
    {Z W : SixVertexJams.LineEnsemble.Block m}
    (herr : ∀ i, |Z i u - W i u| ≤ e) (j : Fin k) :
    |blockGapObservation scale u hk Z j - blockGapObservation scale u hk W j| ≤
      2 * scale * e := by
  let i := Fin.castLE hk j
  have hsub := abs_sub_le (Z i.castSucc u - W i.castSucc u) 0
    (Z i.succ u - W i.succ u)
  rw [sub_zero, zero_sub, abs_neg] at hsub
  change |scale * (Z i.castSucc u - Z i.succ u) -
    scale * (W i.castSucc u - W i.succ u)| ≤ 2 * scale * e
  rw [← mul_sub, abs_mul, abs_of_nonneg hscale]
  have heq : Z i.castSucc u - Z i.succ u - (W i.castSucc u - W i.succ u) =
      Z i.castSucc u - W i.castSucc u - (Z i.succ u - W i.succ u) := by ring
  rw [heq, show 2 * scale * e = scale * (e + e) by ring]
  exact mul_le_mul_of_nonneg_left
    (hsub.trans (add_le_add (herr i.castSucc) (herr i.succ))) hscale

/-- A coordinatewise comparison on an event gives an upper-tail
bound with the failure probability added. -/
theorem upperOrthant_le_of_coupling {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} {ξ : Measure ((ι → ℝ) × (ι → ℝ))}
    (hμ : ξ.map Prod.fst = μ) (hν : ξ.map Prod.snd = ν)
    {G : Set ((ι → ℝ) × (ι → ℝ))}
    {e : ℝ} (hOrder : ∀ p ∈ G, ∀ j, p.1 j ≤ p.2 j + e) (r : ι → ℝ) :
    μ (Ici r) ≤ ν (Ici (fun j => r j - e)) + ξ Gᶜ := by
  rw [← hμ, ← hν, Measure.map_apply measurable_fst measurableSet_Ici,
    Measure.map_apply measurable_snd measurableSet_Ici]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro p hp
  by_cases h : p ∈ G
  · left
    intro j
    exact sub_le_iff_le_add.mpr ((hp : r ≤ p.1) j |>.trans (hOrder p h j))
  · exact Or.inr h

/-- The lower comparison has the threshold shifted up by the approximation
error. -/
theorem upperOrthant_add_le_of_coupling {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} {ξ : Measure ((ι → ℝ) × (ι → ℝ))}
    (hμ : ξ.map Prod.fst = μ) (hν : ξ.map Prod.snd = ν)
    {G : Set ((ι → ℝ) × (ι → ℝ))}
    {e : ℝ} (hOrder : ∀ p ∈ G, ∀ j, p.1 j ≤ p.2 j + e) (r : ι → ℝ) :
    μ (Ici (fun j => r j + e)) ≤ ν (Ici r) + ξ Gᶜ := by
  simpa only [add_sub_cancel_right] using
    upperOrthant_le_of_coupling hμ hν hOrder (fun j => r j + e)

/-- Each boundary point of an upper orthant has at least one coordinate
at its threshold. -/
theorem frontier_upperOrthant_subset {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    frontier (Ici r) ⊆ ⋃ j, {x | x j = r j} := by
  classical
  intro x hx
  rw [frontier, isClosed_Ici.closure_eq] at hx
  by_contra h
  have hOpen : IsOpen (⋂ j : ι, {y : ι → ℝ | r j < y j}) :=
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  apply hx.2
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hOpen.mem_nhds ?_) ?_)
  · refine mem_iInter.mpr fun j => lt_of_le_of_ne (hx.1 j) (Ne.symm ?_)
    exact fun heq => h (mem_iUnion.mpr ⟨j, heq⟩)
  · intro y hy j
    exact le_of_lt ((mem_iInter.mp hy) j)

theorem measure_frontier_upperOrthant_eq_zero {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} {r : ι → ℝ}
    (h : ∀ j, μ {x | x j = r j} = 0) : μ (frontier (Ici r)) = 0 :=
  measure_mono_null (frontier_upperOrthant_subset r) (measure_iUnion_null h)

private def translateVector {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) (j : ι) : ℝ :=
  p.1 j - p.2 j

private theorem continuous_translateVector {ι : Type*} :
    Continuous (translateVector (ι := ι)) := by
  exact continuous_pi fun j =>
    ((continuous_apply j).comp continuous_fst).sub ((continuous_apply j).comp continuous_snd)

/-- Weak convergence gives tail convergence at thresholds differing by a
vanishing coordinatewise error, when the limiting coordinates have no
atom at the given thresholds. -/
theorem tendsto_upperOrthants_add_vector {ι κ : Type*} [Fintype ι] {l : Filter κ}
    {μ : ProbabilityMeasure (ι → ℝ)} {μs : κ → ProbabilityMeasure (ι → ℝ)}
    (hμs : Tendsto μs l (𝓝 μ)) {e : κ → ι → ℝ} (he : Tendsto e l (𝓝 0))
    {r : ι → ℝ} (hnull : ∀ j, (μ : Measure (ι → ℝ)) {x | x j = r j} = 0) :
    Tendsto (fun n => (μs n : Measure (ι → ℝ)) (Ici (r + e n)))
      l (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
  let translated (ρ : ProbabilityMeasure (ι → ℝ)) (s : ι → ℝ) : ProbabilityMeasure (ι → ℝ) :=
    (ρ.prod (diracProba s)).map translateVector
  have hTendsto : Tendsto (fun n => translated (μs n) (e n)) l
      (𝓝 (translated μ 0)) := by
    have hprod : Tendsto (fun n => (μs n).prod (diracProba (e n))) l
        (𝓝 (μ.prod (diracProba 0))) :=
      (ProbabilityMeasure.continuous_prod.tendsto _).comp
        (hμs.prodMk_nhds ((continuous_diracProba.tendsto 0).comp he))
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
      continuous_translateVector
  have hMeasure (ρ : ProbabilityMeasure (ι → ℝ)) (s : ι → ℝ) :
      (translated ρ s : Measure (ι → ℝ)) =
        (ρ : Measure (ι → ℝ)).map (fun x j => x j - s j) := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change (((ρ : Measure (ι → ℝ)).prod (Measure.dirac s)).map translateVector) = _
    have hPair : Measurable (fun x : ι → ℝ => (x, s)) :=
      measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac, Measure.map_map continuous_translateVector.measurable hPair]
    rfl
  have hzero : translated μ 0 = μ := by
    apply Subtype.ext
    change (translated μ 0 : Measure (ι → ℝ)) = (μ : Measure (ι → ℝ))
    rw [hMeasure μ 0]
    simp
  rw [hzero] at hTendsto
  refine (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hTendsto (measure_frontier_upperOrthant_eq_zero hnull)).congr fun n => ?_
  rw [hMeasure, Measure.map_apply
    (Measurable.of_eval fun j => (measurable_pi_apply j).sub_const _) measurableSet_Ici]
  congr 1
  ext x
  exact forall_congr' fun j => le_sub_iff_add_le

theorem tendsto_upperOrthants_add {ι κ : Type*} [Fintype ι] {l : Filter κ}
    {μ : ProbabilityMeasure (ι → ℝ)} {μs : κ → ProbabilityMeasure (ι → ℝ)}
    (hμs : Tendsto μs l (𝓝 μ)) {e : κ → ℝ} (he : Tendsto e l (𝓝 0))
    {r : ι → ℝ} (hnull : ∀ j, (μ : Measure (ι → ℝ)) {x | x j = r j} = 0) :
    Tendsto (fun n => (μs n : Measure (ι → ℝ)) (Ici (fun j => r j + e n)))
      l (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
  have he' : Tendsto (fun n (_ : ι) => e n) l (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ => he
  exact tendsto_upperOrthants_add_vector hμs he' hnull

/-- The exact change in threshold for the comparison in (19.11), when
the original and comparison gaps use different positive scales. -/
theorem rescaled_threshold_le_of_gap_le {a b e x y r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hCompare : x ≤ y + e) (hThreshold : r ≤ b * x) :
    (a / b) * r - a * e ≤ a * y := by
  have hr : r / b ≤ x := (div_le_iff₀ hb).mpr (by simpa [mul_comm] using hThreshold)
  have h := mul_le_mul_of_nonneg_left (hr.trans hCompare) ha.le
  simpa only [mul_div_assoc, div_mul_eq_mul_div, mul_add, sub_le_iff_le_add, add_comm] using h

/-- From a coupled, one-time comparison of bridge gaps, bound the
original upper tail by the appropriately rescaled comparison tail. -/
theorem blockGapTail_le_of_rescaled_gap_coupling {m k : ℕ} (hk : k ≤ m)
    {original comparison : Measure (SixVertexJams.LineEnsemble.Block m)}
    {ξ : Measure (SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m)}
    (hOriginal : ξ.fst = original) (hComparison : ξ.snd = comparison)
    (u v : SixVertexJams.Brownian.UnitTime) {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    {G : Set (SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m)}
    (hCompare : ∀ p ∈ G, ∀ j,
      blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 v hk p.2 j + e)
    (r : Fin k → ℝ) :
    original (blockGapObservation b u hk ⁻¹' Ici r) ≤
      comparison (blockGapObservation a v hk ⁻¹' Ici (fun j => (a / b) * r j - a * e)) +
      ξ Gᶜ := by
  rw [← hOriginal, ← hComparison, Measure.fst, Measure.snd,
    Measure.map_apply measurable_fst (measurable_blockGapObservation b u hk measurableSet_Ici),
    Measure.map_apply measurable_snd (measurable_blockGapObservation a v hk measurableSet_Ici)]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro p hp
  by_cases hG : p ∈ G
  · left
    intro j
    have hThresh : r j ≤ b * blockGapObservation 1 u hk p.1 j := by
      simpa [blockGapObservation] using (hp : r ≤ blockGapObservation b u hk p.1) j
    simpa [blockGapObservation] using
      rescaled_threshold_le_of_gap_le ha hb (hCompare p hG j) hThresh
  · exact Or.inr hG

/-- The lower tail comparison from (19.5)–(19.6), once smoothing and
gap-monotonicity couplings are available. Here `e` bounds the change in
each unscaled path ordinate before taking gaps. -/
theorem lower_blockGapTail_le_of_smoothing {m k : ℕ} (hk : k ≤ m)
    {original smoothed comparison : Measure (SixVertexJams.LineEnsemble.Block m)}
    {ξ ζ : Measure (SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m)}
    (hOrig : ξ.snd = original) (hSmooth : ξ.fst = smoothed)
    (hComp : ζ.fst = comparison) (hSmooth' : ζ.snd = smoothed)
    (u : SixVertexJams.Brownian.UnitTime) {scale e : ℝ} (hScale : 0 < scale)
    (hNear : ∀ᵐ p ∂ξ, ∀ i, |p.1 i u - p.2 i u| ≤ e)
    (hOrder : ∀ᵐ p ∂ζ, ∀ j,
      blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j)
    (r : Fin k → ℝ) :
    comparison (blockGapObservation scale u hk ⁻¹' Ici (fun j => r j + 2 * scale * e)) ≤
      original (blockGapObservation scale u hk ⁻¹' Ici r) := by
  let G := {p : SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m |
      ∀ i, |p.1 i u - p.2 i u| ≤ e}
  let H := {p : SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m |
      ∀ j, blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j}
  have hGzero : ξ Gᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hNear.mono fun _ hp => not_not.mpr hp)
  have hHzero : ζ Hᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hOrder.mono fun _ hp => not_not.mpr hp)
  let threshold : Fin k → ℝ := fun j => r j + 2 * scale * e
  have h₁ := blockGapTail_le_of_rescaled_gap_coupling hk hComp hSmooth' u u
    hScale hScale (G := H) (e := 0) (fun p hp j => (hp j).trans_eq (add_zero _).symm) threshold
  simp [hHzero, hScale.ne'] at h₁
  have h₂ := blockGapTail_le_of_rescaled_gap_coupling hk hSmooth hOrig u u
    hScale hScale (G := G) (e := 2 * e) (fun p hp j => by
      have h := (abs_le.mp (blockGapObservation_abs_sub_le hk
        (scale := 1) (by norm_num) u hp j)).2
      linarith only [h]) threshold
  have hThreshold : (fun j => (scale / scale) * threshold j - scale * (2 * e)) = r := by
    funext j
    simp [threshold, hScale.ne']
    ring
  rw [hThreshold, hGzero, add_zero] at h₂
  exact h₁.trans h₂

/-- A lower comparison uses only the ranks that enter the requested gaps.
A failure bound for those curve ordinates suffices. -/
theorem lower_blockGapTail_le_of_smoothing_with_error {m k : ℕ} (hk : k ≤ m)
    {original smoothed comparison : Measure (SixVertexJams.LineEnsemble.Block m)}
    {ξ ζ : Measure (SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m)}
    (hOrig : ξ.snd = original) (hSmooth : ξ.fst = smoothed)
    (hComp : ζ.fst = comparison) (hSmooth' : ζ.snd = smoothed)
    (u : SixVertexJams.Brownian.UnitTime) {scale e : ℝ} (hScale : 0 < scale)
    {error : ℝ≥0∞}
    (hNear : ξ {p | ¬ ∀ i : Fin (k+1),
      |p.1 (Fin.castLE (Nat.succ_le_succ hk) i) u -
        p.2 (Fin.castLE (Nat.succ_le_succ hk) i) u| ≤ e} ≤ error)
    (hOrder : ∀ᵐ p ∂ζ, ∀ j,
      blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j)
    (r : Fin k → ℝ) :
    comparison (blockGapObservation scale u hk ⁻¹' Ici (fun j => r j + 2 * scale * e)) ≤
      original (blockGapObservation scale u hk ⁻¹' Ici r)+error := by
  let G := {p : SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m |
      ∀ i : Fin (k+1), |p.1 (Fin.castLE (Nat.succ_le_succ hk) i) u -
        p.2 (Fin.castLE (Nat.succ_le_succ hk) i) u| ≤ e}
  let H := {p : SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m |
      ∀ j, blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j}
  have hHzero : ζ Hᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hOrder.mono fun _ hp => not_not.mpr hp)
  let threshold : Fin k → ℝ := fun j => r j + 2 * scale * e
  have h₁ := blockGapTail_le_of_rescaled_gap_coupling hk hComp hSmooth' u u
    hScale hScale (G := H) (e := 0) (fun p hp j => (hp j).trans_eq (add_zero _).symm) threshold
  simp [hHzero,hScale.ne'] at h₁
  have h₂ := blockGapTail_le_of_rescaled_gap_coupling hk hSmooth hOrig u u
    hScale hScale (G := G) (e := 2*e) (fun p hp j => by
      let i := Fin.castLE hk j
      have hFirst : Fin.castLE (Nat.succ_le_succ hk) j.castSucc = i.castSucc := Fin.ext rfl
      have hSecond : Fin.castLE (Nat.succ_le_succ hk) j.succ = i.succ := Fin.ext rfl
      have hf := hp j.castSucc
      have hs := hp j.succ
      rw [hFirst] at hf
      rw [hSecond] at hs
      have hf' := (abs_le.mp hf).2
      have hs' := (abs_le.mp hs).1
      simp only [blockGapObservation,one_mul]
      change p.1 i.castSucc u-p.1 i.succ u ≤ p.2 i.castSucc u-p.2 i.succ u+2*e
      linarith only [hf',hs']) threshold
  have hThreshold : (fun j => (scale/scale)*threshold j-scale*(2*e)) = r := by
    funext j
    simp [threshold,hScale.ne']
    ring
  rw [hThreshold] at h₂
  exact h₁.trans (h₂.trans (add_le_add_right hNear _))

/-- The two couplings in (19.10)–(19.11) give the upper comparison
at the physical observation time, with a bound on the smoothing failure. -/
theorem upper_blockGapTail_le_of_smoothing_with_error {m k : ℕ} (hk : k ≤ m)
    {original smoothed comparison : Measure (SixVertexJams.LineEnsemble.Block m)}
    {ξ ζ : Measure (SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m)}
    (hOrig : ξ.fst = original) (hSmooth : ξ.snd = smoothed)
    (hSmooth' : ζ.fst = smoothed) (hComp : ζ.snd = comparison)
    (u : SixVertexJams.Brownian.UnitTime) {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hOrder : ∀ᵐ p ∂ξ, ∀ j,
      blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j)
    {error : ℝ≥0∞}
    (hNear : ζ {p | ¬ ∀ i, |p.1 i u - p.2 i u| ≤ e} ≤ error)
    (r : Fin k → ℝ) :
    original (blockGapObservation b u hk ⁻¹' Ici r) ≤
      comparison (blockGapObservation a u hk ⁻¹' Ici (fun j => (a/b)*r j-a*(2*e))) + error := by
  let G := {p : SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m |
      ∀ j, blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j}
  let H := {p : SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m |
      ∀ i, |p.1 i u - p.2 i u| ≤ e}
  have hGzero : ξ Gᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hOrder.mono fun _ hp => not_not.mpr hp)
  have h₁ := blockGapTail_le_of_rescaled_gap_coupling hk hOrig hSmooth u u hb hb
    (G := G) (e := 0) (fun p hp j => (hp j).trans_eq (add_zero _).symm) r
  simp [hGzero, hb.ne'] at h₁
  have h₂ := blockGapTail_le_of_rescaled_gap_coupling hk hSmooth' hComp u u ha hb
    (G := H) (e := 2*e) (fun p hp j => by
      have h := (abs_le.mp (blockGapObservation_abs_sub_le hk
        (scale := 1) (by norm_num) u hp j)).2
      linarith only [h]) r
  exact h₁.trans (h₂.trans (add_le_add_right hNear _))

/-- The two couplings in (19.10)–(19.11) give the upper comparison
at the physical observation time. -/
theorem upper_blockGapTail_le_of_smoothing {m k : ℕ} (hk : k ≤ m)
    {original smoothed comparison : Measure (SixVertexJams.LineEnsemble.Block m)}
    {ξ ζ : Measure (SixVertexJams.LineEnsemble.Block m × SixVertexJams.LineEnsemble.Block m)}
    (hOrig : ξ.fst = original) (hSmooth : ξ.snd = smoothed)
    (hSmooth' : ζ.fst = smoothed) (hComp : ζ.snd = comparison)
    (u : SixVertexJams.Brownian.UnitTime) {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hOrder : ∀ᵐ p ∂ξ, ∀ j,
      blockGapObservation 1 u hk p.1 j ≤ blockGapObservation 1 u hk p.2 j)
    (hNear : ∀ᵐ p ∂ζ, ∀ i, |p.1 i u - p.2 i u| ≤ e)
    (r : Fin k → ℝ) :
    original (blockGapObservation b u hk ⁻¹' Ici r) ≤
      comparison (blockGapObservation a u hk ⁻¹' Ici (fun j => (a/b)*r j-a*(2*e))) := by
  have h := upper_blockGapTail_le_of_smoothing_with_error hk hOrig hSmooth hSmooth' hComp
    u ha hb hOrder (error := 0)
    ((measure_eq_zero_iff_ae_notMem.mpr
      (hNear.mono fun _ hp => not_not.mpr hp)).le) r
  simpa only [add_zero] using h

/-- The comparison of the two perturbed tails proves the desired
convergence once both measures in the sandwich converge. -/
theorem tendsto_upperOrthant_of_sandwich {ι κ : Type*} [Fintype ι] {l : Filter κ}
    {μ : ProbabilityMeasure (ι → ℝ)} {lower upper : κ → ProbabilityMeasure (ι → ℝ)}
    (hLower : Tendsto lower l (𝓝 μ)) (hUpper : Tendsto upper l (𝓝 μ))
    {eLower eUpper : κ → ℝ} (heLower : Tendsto eLower l (𝓝 0))
    (heUpper : Tendsto eUpper l (𝓝 0))
    {badLower badUpper p : κ → ℝ≥0∞} (hbLower : Tendsto badLower l (𝓝 0))
    (hbUpper : Tendsto badUpper l (𝓝 0)) {r : ι → ℝ}
    (hnull : ∀ j, (μ : Measure (ι → ℝ)) {x | x j = r j} = 0)
    (hlo : ∀ᶠ n in l, (lower n : Measure (ι → ℝ)) (Ici (fun j => r j + eLower n)) ≤
      p n + badLower n)
    (hhi : ∀ᶠ n in l, p n ≤
      (upper n : Measure (ι → ℝ)) (Ici (fun j => r j - eUpper n)) + badUpper n) :
    Tendsto p l (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
  have hLowerTail := tendsto_upperOrthants_add hLower heLower hnull
  have hUpperTail := tendsto_upperOrthants_add hUpper (by simpa using heUpper.neg) hnull
  have hsub : Tendsto (fun n =>
      (lower n : Measure (ι → ℝ)) (Ici (fun j => r j + eLower n)) - badLower n)
      l (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
    simpa using ENNReal.Tendsto.sub hLowerTail hbLower (by simp)
  have hadd : Tendsto (fun n =>
      (upper n : Measure (ι → ℝ)) (Ici (fun j => r j - eUpper n)) + badUpper n)
      l (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
    simpa [sub_eq_add_neg] using hUpperTail.add hbUpper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hadd
    (hlo.mono fun n hn => tsub_le_iff_right.mpr hn) hhi

/-- The limiting lower bound in Proposition 19.2, given the comparison
law and the positively shifted probability inequality. -/
theorem le_liminf_upperOrthant_of_lower_comparison {ι N : Type*} [Fintype ι]
    {l : Filter N} [NeBot l] {μ : ProbabilityMeasure (ι → ℝ)}
    {lower : N → ProbabilityMeasure (ι → ℝ)} (hLower : Tendsto lower l (𝓝 μ))
    {e : N → ℝ} (he : Tendsto e l (𝓝 0)) {r : ι → ℝ}
    (hnull : ∀ j, (μ : Measure (ι → ℝ)) {x | x j = r j} = 0)
    {p bad : N → ℝ≥0∞} (hbad : Tendsto bad l (𝓝 0))
    (hlo : ∀ᶠ n in l, (lower n : Measure (ι → ℝ)) (Ici (fun j => r j + e n)) ≤
      p n + bad n) :
    (μ : Measure (ι → ℝ)) (Ici r) ≤ liminf p l := by
  have hLowerTail := tendsto_upperOrthants_add hLower he hnull
  have hsub : Tendsto (fun n =>
      (lower n : Measure (ι → ℝ)) (Ici (fun j => r j + e n)) - bad n)
      l (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
    simpa using ENNReal.Tendsto.sub hLowerTail hbad (by simp)
  rw [← hsub.liminf_eq]
  exact liminf_le_liminf (hlo.mono fun n hn => tsub_le_iff_right.mpr hn)

/-- The upper comparison in Proposition 19.3 uses two limits. First take
the sample-size limit at a fixed comparison parameter. Then send the
comparison scale to the original scale and the failure bound to zero. -/
theorem limsup_upperOrthant_le_of_rescaled_comparison {ι E N : Type*} [Fintype ι]
    {l : Filter N} [NeBot l] {lε : Filter E} [NeBot lε]
    {μ : ProbabilityMeasure (ι → ℝ)}
    {upper : E → N → ProbabilityMeasure (ι → ℝ)}
    (hUpper : ∀ᶠ ε in lε, Tendsto (upper ε) l (𝓝 μ))
    {a : E → ℝ} {b : ℝ} (hb : 0 < b) (hScale : Tendsto a lε (𝓝 b))
    {e : N → ℝ} (he : Tendsto e l (𝓝 0))
    {bad : E → ℝ≥0∞} (hBad : Tendsto bad lε (𝓝 0))
    {r : ι → ℝ} (hnull : ∀ j z, (μ : Measure (ι → ℝ)) {x | x j = z} = 0)
    {p : N → ℝ≥0∞}
    (hhi : ∀ᶠ ε in lε, ∀ᶠ n in l, p n ≤
      (upper ε n : Measure (ι → ℝ)) (Ici (fun j => (a ε / b) * r j - a ε * e n)) +
        bad ε) :
    limsup p l ≤ (μ : Measure (ι → ℝ)) (Ici r) := by
  let rε (ε : E) (j : ι) := (a ε / b) * r j
  have hOuter : Tendsto (fun ε => (μ : Measure (ι → ℝ)) (Ici (rε ε)) + bad ε)
      lε (𝓝 ((μ : Measure (ι → ℝ)) (Ici r))) := by
    have hShift : Tendsto (fun ε => rε ε - r) lε (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro j
      simpa [rε, hb.ne'] using
        (((hScale.div_const b).mul_const (r j)).sub_const (r j))
    have hTail := tendsto_upperOrthants_add_vector
      (μs := fun _ : E => μ) tendsto_const_nhds hShift (fun j => hnull j (r j))
    simpa using hTail.add hBad
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hOuter
  filter_upwards [hUpper, hhi] with ε hWeak hInclusion
  have hShift : Tendsto (fun n => -(a ε * e n)) l (𝓝 0) := by
    simpa using (he.const_mul (a ε)).neg
  have hTail := tendsto_upperOrthants_add hWeak hShift (r := rε ε) (fun j => hnull j (rε ε j))
  have hBound : Tendsto (fun n =>
      (upper ε n : Measure (ι → ℝ)) (Ici (fun j => (a ε / b) * r j - a ε * e n)) +
        bad ε) l (𝓝 ((μ : Measure (ι → ℝ)) (Ici (rε ε)) + bad ε)) := by
    simpa [rε, sub_eq_add_neg] using hTail.add tendsto_const_nhds
  rw [← hBound.limsup_eq]
  exact limsup_le_limsup hInclusion

end AggarwalHuang
