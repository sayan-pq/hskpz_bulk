import AggarwalHuang.FreeBridgeBottomChord

/-!
# The initial rough lower-floor comparison of Section 13.1
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem chord_distance_le_of_endpoints {p : UnitPath} {u v M : ℝ}
    (hRight : p unitTimeOne=v)
    (hM : ∀ t : UnitTime, |p t-u| ≤ M) (t : UnitTime) :
    |p t-unitChord u v t| ≤ 2*M := by
  have hv : |v-u| ≤ M := hRight ▸ hM unitTimeOne
  have hChord : |unitChord u v t-u| ≤ M := by
    rw [unitChord_apply,add_sub_cancel_left,abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_right hv t.property.1).trans
      (mul_le_of_le_one_right (le_trans (abs_nonneg _) (hM t)) t.property.2)
  have h := abs_sub_le (p t) u (unitChord u v t)
  rw [abs_sub_comm u] at h
  linarith only [h,hM t,hChord]

/-- A rough coupling of the original and free bottom curves has a
uniform error, using only the original curve's modulus and the sharp
free bottom chord tail. -/
theorem exists_freeBridge_bottom_rough_coupling :
    ∃ C > 0, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ∀ {x y : Fin (m+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ (μ : ProbabilityMeasure (Block m)) (M : ℝ) (G : Set (Block m)), MeasurableSet G →
      (∀ p ∈ G, p (Fin.last m) unitTimeZero=x (Fin.last m) ∧
        p (Fin.last m) unitTimeOne=y (Fin.last m) ∧
        ∀ t : UnitTime, |p (Fin.last m) t-x (Fin.last m)| ≤ M) →
      ∃ π : ProbabilityMeasure (Block m × Block m),
        π.toMeasure.fst=μ.toMeasure ∧ π.toMeasure.snd=freeOrderedBridgeMeasure x y ∧
        π.toMeasure {p | ∃ t : UnitTime,
          2*M+6*Real.sqrt ((m+1:ℕ):ℝ) < |p.1 (Fin.last m) t-p.2 (Fin.last m) t|} ≤
          μ.toMeasure Gᶜ+ENNReal.ofReal (C*Real.exp (-(1/5)*((m+1:ℕ):ℝ))) := by
  obtain ⟨C,hC,M₀,hTail⟩ := exists_freeOrderedBridgeMeasure_bottom_chordTail
  refine ⟨C,hC,M₀,fun m hm x y hx hy μ M G hG hGood => ?_⟩
  let ν := freeOrderedBridgeMeasure x y
  haveI : IsProbabilityMeasure ν := freeOrderedBridgeMeasure_isProbability hx hy
  haveI : IsFiniteMeasure ν := inferInstance
  haveI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  haveI : SFinite ν := inferInstance
  let π : ProbabilityMeasure (Block m × Block m) := ⟨μ.toMeasure.prod ν,inferInstance⟩
  let F : Set (Block m) := {p | ∃ t : UnitTime,
    6*Real.sqrt ((m+1:ℕ):ℝ) < |p (Fin.last m) t-unitChord (x (Fin.last m)) (y (Fin.last m)) t|}
  have hF : MeasurableSet F := by
    have hE : F = ⋃ t : UnitTime, {p : Block m |
        6*Real.sqrt ((m+1:ℕ):ℝ) < |p (Fin.last m) t-unitChord (x (Fin.last m)) (y (Fin.last m)) t|} :=
      by ext p; simp [F]
    rw [hE]
    exact (isOpen_iUnion fun t => isOpen_lt continuous_const
      (((continuous_eval_const t).comp (continuous_apply (Fin.last m))).sub continuous_const).abs).measurableSet
  have hSub : {p : Block m × Block m | ∃ t : UnitTime,
      2*M+6*Real.sqrt ((m+1:ℕ):ℝ) < |p.1 (Fin.last m) t-p.2 (Fin.last m) t|} ⊆
      Prod.fst ⁻¹' Gᶜ ∪ Prod.snd ⁻¹' F := by
    rintro p ⟨t,ht⟩
    by_cases hPG : p.1 ∈ G
    · apply Or.inr
      by_contra hPF
      have hPF' : |p.2 (Fin.last m) t-unitChord (x (Fin.last m)) (y (Fin.last m)) t| ≤
          6*Real.sqrt ((m+1:ℕ):ℝ) := le_of_not_gt (fun h => hPF ⟨t,h⟩)
      obtain ⟨_,hRight,hM⟩ := hGood p.1 hPG
      have hOrig := chord_distance_le_of_endpoints hRight hM t
      have hTri := abs_sub_le (p.1 (Fin.last m) t)
        (unitChord (x (Fin.last m)) (y (Fin.last m)) t) (p.2 (Fin.last m) t)
      rw [abs_sub_comm (unitChord _ _ t)] at hTri
      linarith only [ht,hOrig,hPF',hTri]
    · exact Or.inl hPG
  refine ⟨π,Measure.fst_prod,Measure.snd_prod,?_⟩
  calc
    _ ≤ π.toMeasure (Prod.fst ⁻¹' Gᶜ ∪ Prod.snd ⁻¹' F) := measure_mono hSub
    _ ≤ π.toMeasure (Prod.fst ⁻¹' Gᶜ)+π.toMeasure (Prod.snd ⁻¹' F) := measure_union_le _ _
    _ = μ.toMeasure Gᶜ+ν F := by
      rw [← Measure.fst_apply hG.compl,← Measure.snd_apply hF]
      rw [show π.toMeasure.fst=μ.toMeasure from Measure.fst_prod,
        show π.toMeasure.snd=ν from Measure.snd_prod]
    _ ≤ _ := add_le_add_right (hTail m hm hx hy) _

end
end AggarwalHuang
