import SixVertexJams.PathModulusTightness
import SixVertexJams.BrownianGibbs
import SixVertexJams.TightProbabilityLaws

/-!
# Uniform tightness from block height and modulus bounds
-/

namespace SixVertexJams.LineEnsemble

open Brownian MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

def blockGoodAtScale {m : ℕ} (R δ ρ : ℝ) : Set (Block m) :=
  {Z | ∀ i, ‖Z i‖ ≤ R ∧ Z i ∉ modulusBad δ ρ}

/-- A compact set of blocks has uniformly bounded heights and a common
modulus at each positive oscillation scale. -/
theorem exists_blockGoodAtScale_of_isCompact {m : ℕ} {K : Set (Block m)}
    (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R ≥ 0, ∃ δ > 0, K ⊆ blockGoodAtScale R δ ρ := by
  let P : Set UnitPath := ⋃ i : Fin (m+1), (fun Z : Block m => Z i) '' K
  have hP : IsCompact P := isCompact_iUnion (fun i => hK.image (continuous_apply i))
  obtain ⟨B,hB⟩ := hP.bddAbove_image continuous_norm.continuousOn
  let g : UnitPath × UnitTime → ℝ := fun p => p.1 p.2
  have hg : Continuous g := continuous_eval
  have hU : UniformContinuousOn g (P ×ˢ Set.univ) :=
    (hP.prod isCompact_univ).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hM⟩ := Metric.uniformContinuousOn_iff.mp hU ρ hρ
  refine ⟨max 0 B,le_max_left _ _,δ,hδ,?_⟩
  intro Z hZ i
  have hF : Z i ∈ P := mem_iUnion.mpr ⟨i,mem_image_of_mem _ hZ⟩
  refine ⟨(hB (mem_image_of_mem _ hF)).trans (le_max_right _ _),?_⟩
  rintro ⟨x,y,hxy,hbad⟩
  have hv := hM (Z i,x) (show (Z i,x) ∈ P ×ˢ Set.univ from ⟨hF,mem_univ _⟩)
    (Z i,y) (show (Z i,y) ∈ P ×ˢ Set.univ from ⟨hF,mem_univ _⟩)
    (by simpa [Prod.dist_eq, dist_nonneg] using hxy)
  exact (not_lt_of_ge hv.le) hbad

private theorem blockGoodAtScale_mono {m : ℕ} {R R' δ δ' ρ : ℝ}
    (hR : R ≤ R') (hδ : δ' ≤ δ) :
    (blockGoodAtScale R δ ρ : Set (Block m)) ⊆ blockGoodAtScale R' δ' ρ := by
  intro Z hZ i
  refine ⟨(hZ i).1.trans hR,?_⟩
  rintro ⟨x,y,hxy,hbad⟩
  exact (hZ i).2 ⟨x,y,hxy.trans_le hδ,hbad⟩

/-- Eventual high probability of common block height and modulus bounds
at each positive scale implies tightness of the sequence of block laws. -/
theorem isTightMeasureSet_of_eventual_block_good {m : ℕ}
    {μs : ℕ → ProbabilityMeasure (Block m)}
    (hGood : ∀ (η : ℝ≥0∞), 0 < η → ∀ (ρ : ℝ), 0 < ρ →
      ∃ R ≥ 0, ∃ δ > 0, ∀ᶠ j : ℕ in atTop,
        (μs j : Measure (Block m)) (blockGoodAtScale R δ ρ)ᶜ ≤ η) :
    IsTightMeasureSet (range fun j => (μs j : Measure (Block m))) := by
  classical
  have hUniform (η : ℝ≥0∞) (hη : 0 < η) (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ R ≥ 0, ∃ δ > 0, ∀ j : ℕ,
        (μs j : Measure (Block m)) (blockGoodAtScale R δ ρ)ᶜ ≤ η := by
    obtain ⟨R,hR,δ,hδ,hE⟩ := hGood η hη ρ hρ
    obtain ⟨N,hN⟩ := eventually_atTop.mp hE
    have hEarly (i : Fin N) : ∃ K : Set (Block m),
        IsCompact K ∧ (μs i.val : Measure (Block m)) Kᶜ ≤ η := by
      have hT : IsTightMeasureSet {(μs i.val : Measure (Block m))} := isTightMeasureSet_singleton
      obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT η hη
      exact ⟨K,hK,hμ _ (mem_singleton _)⟩
    choose K hK hKμ using hEarly
    obtain ⟨B,hB,d,hd,hS⟩ := exists_blockGoodAtScale_of_isCompact (isCompact_iUnion hK) hρ
    refine ⟨max R B,hR.trans (le_max_left _ _),min δ d,lt_min hδ hd,?_⟩
    intro j
    by_cases hj : N ≤ j
    · exact (measure_mono (compl_subset_compl.mpr
        (blockGoodAtScale_mono (le_max_left _ _) (min_le_left _ _)))).trans (hN j hj)
    · let i : Fin N := ⟨j,lt_of_not_ge hj⟩
      have hSub : K i ⊆ blockGoodAtScale (max R B) (min δ d) ρ :=
        (subset_iUnion K i).trans (hS.trans (blockGoodAtScale_mono (le_max_right _ _) (min_le_right _ _)))
      exact (measure_mono (compl_subset_compl.mpr hSub)).trans (hKμ i)
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun η hη => ?_
  obtain ⟨e,he,hSum⟩ := exists_positive_tsum_le hη
  let ρ (j : ℕ) := 1/(j+1 : ℝ)
  have hρ (j : ℕ) : 0 < ρ j := by unfold ρ; positivity
  choose R hR δ hδ hProb using fun j : ℕ => hUniform (e j) (he j) (ρ j) (hρ j)
  let P : Set UnitPath := {f | ‖f‖ ≤ R 0 ∧ ∀ j, f ∉ modulusBad (δ j) (ρ j)}
  let K : Set (Block m) := Set.univ.pi (fun _ : Fin (m+1) => P)
  have hP : IsCompact P := isCompact_pathConstraints (hR 0) δ ρ hδ tendsto_one_div_add_atTop_nhds_zero_nat
  have hK : IsCompact K := by
    convert isCompact_pi_infinite (fun _ : Fin (m+1) => hP) using 1
    ext Z
    simp [K,Set.mem_pi]
  refine ⟨K,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  have hComp : Kᶜ ⊆ ⋃ j : ℕ, (blockGoodAtScale (R j) (δ j) (ρ j) : Set (Block m))ᶜ := by
    intro Z hZ
    by_contra h
    have hAll (j : ℕ) : Z ∈ blockGoodAtScale (R j) (δ j) (ρ j) := by
      by_contra hBad
      exact h (mem_iUnion.mpr ⟨j,hBad⟩)
    apply hZ
    exact fun i _ => ⟨(hAll 0 i).1,fun j => (hAll j i).2⟩
  exact (measure_mono hComp).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun j => hProb j n).trans hSum))

end

end SixVertexJams.LineEnsemble
