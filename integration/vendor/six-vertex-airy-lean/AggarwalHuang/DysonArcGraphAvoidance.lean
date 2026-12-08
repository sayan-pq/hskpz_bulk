import AggarwalHuang.DysonCovarianceGraphResidueSubstitution

/-! # From exceptional crossing sets to native AE substitution -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem DysonContourArc.ae_off_graph_of_countable_crossings {a b : ℝ}
    (γ : DysonContourArc a b) (G : VerticalGraph)
    (hCount : {r : ℝ | r ∈ Ioc a b ∧
      (G.path (γ.path r).im).re = (γ.path r).re}.Countable) :
    ∀ᵐ r ∂volume.restrict (Ioc a b), (G.path (γ.path r).im).re ≠ (γ.path r).re := by
  filter_upwards [ae_restrict_of_ae (hCount.ae_notMem volume),
    ae_restrict_mem measurableSet_Ioc] with r hr hrMem
  exact fun he => hr ⟨hrMem,he⟩

theorem DysonContourArc.ae_pair_ne_of_countable_crossings {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (hCount : {p : ℝ × ℝ | p ∈ Ioc a b ×ˢ Ioc c d ∧ γ.path p.1 = δ.path p.2}.Countable) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      γ.path p.1 ≠ δ.path p.2 := by
  have hMem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      p ∈ Ioc a b ×ˢ Ioc c d := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hr,hs⟩
  filter_upwards [hCount.ae_notMem ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
    hMem] with p hp hpMem
  exact fun he => hp ⟨hpMem,he⟩

/-- Countable fibers of one native path already suffice; the set of
crossing pairs itself may be an entire one-dimensional diagonal. -/
theorem DysonContourArc.ae_pair_ne_of_countable_fibers {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (hFiber : ∀ z : ℂ, {s : ℝ | s ∈ Icc c d ∧ δ.path s = z}.Countable) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      γ.path p.1 ≠ δ.path p.2 := by
  let S := {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc c d ∧ γ.path p.1 = δ.path p.2}
  have hγ : ContinuousOn (fun p : ℝ × ℝ => γ.path p.1) (Icc a b ×ˢ Icc c d) :=
    γ.continuousOn_path.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hδ : ContinuousOn (fun p : ℝ × ℝ => δ.path p.2) (Icc a b ×ˢ Icc c d) :=
    δ.continuousOn_path.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hS : MeasurableSet S := ((isClosed_Icc.prod isClosed_Icc).isClosed_eq hγ hδ).measurableSet
  have hNull : ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) S = 0 := by
    apply (Measure.measure_prod_null hS).mpr
    apply ae_of_all
    intro r
    have hSub : (Prod.mk r) ⁻¹' S ⊆ {s : ℝ | s ∈ Icc c d ∧ δ.path s = γ.path r} :=
      fun s hs => ⟨hs.1.2,hs.2.symm⟩
    exact measure_mono_null hSub
      ((hFiber (γ.path r)).measure_zero (volume.restrict (Ioc c d)))
  have hMem₁ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      p.1 ∈ Ioc a b := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hMem₂ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      p.2 ∈ Ioc c d := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull,hMem₁,hMem₂] with p hp hp₁ hp₂
  exact fun he => hp ⟨⟨⟨hp₁.1.le,hp₁.2⟩,⟨hp₂.1.le,hp₂.2⟩⟩,he⟩

theorem DysonContourArc.ae_pair_ne_of_injectiveOn {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (hδ : InjOn δ.path (Icc c d)) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      γ.path p.1 ≠ δ.path p.2 := by
  apply γ.ae_pair_ne_of_countable_fibers δ
  intro z
  apply Set.Subsingleton.countable
  intro s hs r hr
  exact hδ hs.1 hr.1 (hs.2.trans hr.2.symm)

theorem DysonContourArc.AEAvoidsTwoGraphs.of_ae {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (GA GB : VerticalGraph)
    (hDiag : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      γ.path p.1 ≠ δ.path p.2)
    (hγA : ∀ᵐ r ∂volume.restrict (Ioc a b), (GA.path (γ.path r).im).re ≠ (γ.path r).re)
    (hδA : ∀ᵐ r ∂volume.restrict (Ioc c d), (GA.path (δ.path r).im).re ≠ (δ.path r).re)
    (hγB : ∀ᵐ r ∂volume.restrict (Ioc a b), (GB.path (γ.path r).im).re ≠ (γ.path r).re)
    (hδB : ∀ᵐ r ∂volume.restrict (Ioc c d), (GB.path (δ.path r).im).re ≠ (δ.path r).re) :
    γ.AEAvoidsTwoGraphs δ GA GB := by
  have h₁ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      (GA.path (γ.path p.1).im).re ≠ (γ.path p.1).re := Measure.quasiMeasurePreserving_fst.ae hγA
  have h₂ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      (GA.path (δ.path p.2).im).re ≠ (δ.path p.2).re := Measure.quasiMeasurePreserving_snd.ae hδA
  have h₃ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      (GB.path (γ.path p.1).im).re ≠ (γ.path p.1).re := Measure.quasiMeasurePreserving_fst.ae hγB
  have h₄ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      (GB.path (δ.path p.2).im).re ≠ (δ.path p.2).re := Measure.quasiMeasurePreserving_snd.ae hδB
  filter_upwards [hDiag,h₁,h₂,h₃,h₄] with p hD hA₁ hA₂ hB₁ hB₂
  exact ⟨hD,hA₁,hA₂,hB₁,hB₂⟩

/-- Finite crossing theorems can be passed through `.countable` to
discharge every exceptional-set input of the exact native substitution. -/
theorem DysonContourArc.AEAvoidsTwoGraphs.of_countable_crossings {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (GA GB : VerticalGraph)
    (hDiag : {p : ℝ × ℝ | p ∈ Ioc a b ×ˢ Ioc c d ∧ γ.path p.1 = δ.path p.2}.Countable)
    (hγA : {r : ℝ | r ∈ Ioc a b ∧ (GA.path (γ.path r).im).re = (γ.path r).re}.Countable)
    (hδA : {r : ℝ | r ∈ Ioc c d ∧ (GA.path (δ.path r).im).re = (δ.path r).re}.Countable)
    (hγB : {r : ℝ | r ∈ Ioc a b ∧ (GB.path (γ.path r).im).re = (γ.path r).re}.Countable)
    (hδB : {r : ℝ | r ∈ Ioc c d ∧ (GB.path (δ.path r).im).re = (δ.path r).re}.Countable) :
    γ.AEAvoidsTwoGraphs δ GA GB :=
  .of_ae γ δ GA GB (γ.ae_pair_ne_of_countable_crossings δ hDiag)
    (γ.ae_off_graph_of_countable_crossings GA hγA) (δ.ae_off_graph_of_countable_crossings GA hδA)
    (γ.ae_off_graph_of_countable_crossings GB hγB) (δ.ae_off_graph_of_countable_crossings GB hδB)

end
end AggarwalHuang
