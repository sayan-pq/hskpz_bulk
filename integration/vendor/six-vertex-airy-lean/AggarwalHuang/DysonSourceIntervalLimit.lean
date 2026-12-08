import AggarwalHuang.CompactSourceMixtureLimit

/-!
# Exact interval support in a weak limit of approximate source laws

Closed interval constraints with any fixed positive tolerance pass by
Portmanteau.  Intersecting the countable sequence of tolerances tending
to zero recovers the exact interval for every source coordinate.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

theorem ae_mem_Icc_of_weak_shrinking_intervals {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : ℕ → ProbabilityMeasure X) (S : ProbabilityMeasure X)
    (hWeak : Tendsto R atTop (𝓝 S)) (f : X → ℝ) (hf : Continuous f)
    (a b : ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hSupport : ∀ j, ∀ᵐ x ∂(R j : Measure X), f x∈Icc (a-r j) (b+r j)) :
    ∀ᵐ x ∂(S : Measure X), f x∈Icc a b := by
  have hTolerance (k : ℕ) : ∀ᵐ x ∂(S : Measure X),
      f x∈Icc (a-1/((k:ℝ)+1)) (b+1/((k:ℝ)+1)) := by
    let C := f ⁻¹' Icc (a-1/((k:ℝ)+1)) (b+1/((k:ℝ)+1))
    have hC : IsClosed C := isClosed_Icc.preimage hf
    have hRadius : ∀ᶠ j in atTop,r j<1/((k:ℝ)+1) :=
      hr.eventually (gt_mem_nhds (by positivity : 0<1/((k:ℝ)+1)))
    have hEv : ∀ᶠ j in atTop,(R j : Measure X) Cᶜ=0 := by
      filter_upwards [hRadius] with j hj
      apply ae_iff.mp
      filter_upwards [hSupport j] with x hx
      exact ⟨by linarith only [hx.1,hj],by linarith only [hx.2,hj]⟩
    have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hC.isOpen_compl
    rw [liminf_congr hEv,liminf_const] at hLim
    exact ae_iff.mpr (nonpos_iff_eq_zero.mp hLim)
  filter_upwards [ae_all_iff.mpr hTolerance] with x hx
  have hZero : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLower := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hZero) tendsto_const_nhds
    (Eventually.of_forall fun k => (hx k).1)
  have hUpper := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.add hZero)
    (Eventually.of_forall fun k => (hx k).2)
  exact ⟨by simpa only [sub_zero] using hLower,by simpa only [add_zero] using hUpper⟩

theorem ae_closedChamber_mem_Icc_of_weak_shrinking_intervals {n : ℕ}
    (R : ℕ → ProbabilityMeasure (closedChamber n)) (S : ProbabilityMeasure (closedChamber n))
    (hWeak : Tendsto R atTop (𝓝 S)) (a b : ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hSupport : ∀ j, ∀ᵐ x ∂(R j : Measure (closedChamber n)), ∀ i, x.val i∈Icc (a-r j) (b+r j)) :
    ∀ᵐ x ∂(S : Measure (closedChamber n)), ∀ i, x.val i∈Icc a b := by
  letI : PolishSpace (closedChamber n) := (isClosed_monotone : IsClosed (closedChamber n)).polishSpace
  apply ae_all_iff.mpr
  intro i
  exact ae_mem_Icc_of_weak_shrinking_intervals R S hWeak (fun x => x.val i)
    ((continuous_apply i).comp continuous_subtype_val) a b r hr
    (fun j => (hSupport j).mono fun x hx => hx i)

/-- The weak limit is an actual Dyson mixture whose source lies in the
exact endpoint interval, even if the approximating sources only lie in
intervals enlarged by a radius tending to zero. -/
theorem exists_compact_dysonSourceMixture_limit_with_interval {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ℕ → ProbabilityMeasure (closedChamber n))
    {C : Set (closedChamber n)} (hC : IsCompact C)
    (hCompact : ∀ j, ∀ᵐ x ∂(R j : Measure (closedChamber n)), x∈C)
    (a b : ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hInterval : ∀ j, ∀ᵐ x ∂(R j : Measure (closedChamber n)), ∀ i, x.val i∈Icc (a-r j) (b+r j))
    {Q : ProbabilityMeasure (Fin n → ℝ)}
    (hMix : Tendsto (fun j => dysonSourceMixture ht (R j)) atTop (𝓝 Q)) :
    ∃ S : ProbabilityMeasure (closedChamber n),
      (∀ᵐ x ∂(S : Measure (closedChamber n)), x∈C) ∧
      (∀ᵐ x ∂(S : Measure (closedChamber n)), ∀ i, x.val i∈Icc a b) ∧
      dysonSourceMixture ht S=Q := by
  letI : PolishSpace (closedChamber n) := (isClosed_monotone : IsClosed (closedChamber n)).polishSpace
  obtain ⟨S,φ,hφ,hS,hCompactS,hLaw⟩ := exists_compact_source_mixture_limit_with_subsequence
    (dysonMotionLaw ht) (continuous_dysonMotionLaw ht) R hC hCompact hMix
  have hIntervalS := ae_closedChamber_mem_Icc_of_weak_shrinking_intervals (R ∘ φ) S hS a b
    (r ∘ φ) (hr.comp hφ.tendsto_atTop) (fun j => hInterval (φ j))
  exact ⟨S,hCompactS,hIntervalS,hLaw⟩

end
end AggarwalHuang
