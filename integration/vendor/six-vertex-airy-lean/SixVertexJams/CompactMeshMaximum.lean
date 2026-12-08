import SixVertexJams.ContinuumProbeWindow

/-!
# Maxima over dense meshes on a compact interval
-/

namespace SixVertexJams

open Set Filter
open scoped Topology

noncomputable section

theorem tendsto_sup'_dense_mesh {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (F : ℕ → Finset X) (hF : ∀ n, (F n).Nonempty) (hMono : Monotone F)
    (hD : Dense (⋃ n, (F n : Set X))) (g : C(X, ℝ)) :
    Tendsto (fun n => (F n).sup' (hF n) g) atTop (𝓝 (⨆ x, g x)) := by
  let M (n : ℕ) := (F n).sup' (hF n) g
  have hG : BddAbove (range g) := (isCompact_range g.continuous).bddAbove
  have hB : BddAbove (range M) := by
    refine ⟨⨆ x, g x, forall_mem_range.mpr fun n => ?_⟩
    exact Finset.sup'_le _ _ fun x _ => le_ciSup hG x
  have hM : Monotone M := fun n m hn =>
    Finset.sup'_le _ _ fun x hx => Finset.le_sup' _ (hMono hn hx)
  have he : (⨆ n, M n) = ⨆ x, g x := by
    apply le_antisymm
    · exact ciSup_le fun n => Finset.sup'_le _ _ fun x _ => le_ciSup hG x
    · apply ciSup_le
      intro x
      have hs : (⋃ n, (F n : Set X)) ⊆ {x | g x ≤ ⨆ n, M n} := by
        intro y hy
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy
        exact (Finset.le_sup' (f := g) hn).trans (le_ciSup hB n)
      exact closure_minimal hs (isClosed_le g.continuous continuous_const) (hD x)
  rw [← he]
  exact tendsto_atTop_ciSup hM hB

theorem dist_sup'_continuousMaps_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : Finset X) (hF : F.Nonempty) (f g : C(X, ℝ)) :
    dist (F.sup' hF f) (F.sup' hF g) ≤ dist f g := by
  have hfg (x : X) : dist (f x) (g x) ≤ dist f g :=
    (ContinuousMap.dist_le dist_nonneg).mp le_rfl x
  rw [Real.dist_eq, abs_le]
  constructor
  · have h : F.sup' hF g ≤ F.sup' hF f + dist f g := by
      apply Finset.sup'_le
      intro x hx
      have h₁ := Finset.le_sup' f hx
      have h₂ := (abs_le.mp (Real.dist_eq (f x) (g x) ▸ hfg x)).1
      linarith only [h₁, h₂]
    linarith
  · have h : F.sup' hF f ≤ F.sup' hF g + dist f g := by
      apply Finset.sup'_le
      intro x hx
      have h₁ := Finset.le_sup' g hx
      have h₂ := (abs_le.mp (Real.dist_eq (f x) (g x) ▸ hfg x)).2
      linarith only [h₁, h₂]
    linarith

theorem tendsto_sup'_dense_mesh_of_uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (F : ℕ → Finset X) (hF : ∀ n, (F n).Nonempty) (hMono : Monotone F)
    (hD : Dense (⋃ n, (F n : Set X))) {gs : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hG : Tendsto gs atTop (𝓝 g)) :
    Tendsto (fun n => (F n).sup' (hF n) (gs n)) atTop (𝓝 (⨆ x, g x)) := by
  have hMesh := tendsto_sup'_dense_mesh F hF hMono hD g
  have hD₁ : Tendsto (fun n => dist (gs n) g) atTop (𝓝 0) := by
    simpa only [dist_self] using hG.dist (tendsto_const_nhds (x := g))
  have hD₂ : Tendsto (fun n => dist ((F n).sup' (hF n) (gs n)) ((F n).sup' (hF n) g))
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun n => dist_sup'_continuousMaps_le (F n) (hF n) (gs n) g) hD₁
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (eventually_atTop.mp
    (hD₂.eventually_lt_const (half_pos hε)))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hMesh (ε/2) (half_pos hε)
  refine ⟨max M N, fun n hn => ?_⟩
  exact (dist_triangle _ ((F n).sup' (hF n) g) _).trans_lt (by
    linarith only [hN n ((le_max_right M N).trans hn), hM n ((le_max_left M N).trans hn)])

end

end SixVertexJams
