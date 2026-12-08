import SixVertexJams.UnitPathMeasureExt

/-!
# Finite families of continuous paths from joint evaluation laws
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory
open scoped BigOperators

noncomputable section

universe u

/-- Joint linear tests of finite evaluations determine the law of a finite family of paths. -/
theorem unitPathFamilyMeasure_ext_of_linear_evaluations {κ : Type u} [Fintype κ]
    {μ ν : Measure (κ → UnitPath)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (ι : Type u) [Fintype ι] (t : ι → κ → UnitTime) (a : ι → κ → ℝ),
      μ.map (fun f => ∑ i, ∑ k, a i k * f k (t i k)) =
      ν.map (fun f => ∑ i, ∑ k, a i k * f k (t i k))) : μ = ν := by
  classical
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense UnitTime
  letI : Countable D := hD.to_subtype
  let E : (κ → UnitPath) → (κ × D → ℝ) := fun f x => f x.1 x.2
  have hE : Continuous E := continuous_pi fun x =>
    (continuous_eval_const (x := (x.2 : UnitTime))).comp (continuous_apply x.1)
  have hinj : Function.Injective E := by
    intro f g hfg
    funext k
    apply DFunLike.ext
    intro x
    have hclosed : IsClosed {t : UnitTime | f k t = g k t} :=
      isClosed_eq (f k).continuous (g k).continuous
    have he : closure D ⊆ {t : UnitTime | f k t = g k t} :=
      closure_minimal (fun t ht => congrFun hfg (k, ⟨t, ht⟩)) hclosed
    rw [hdense.closure_eq] at he
    exact he (mem_univ _)
  have hEmb : MeasurableEmbedding E := hE.measurableEmbedding hinj
  let P (I : Finset (κ × D)) : Measure (I → ℝ) := (μ.map E).map I.restrict
  haveI (I : Finset (κ × D)) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  have hμ : IsProjectiveLimit (μ.map E) P := fun _ => rfl
  have hν : IsProjectiveLimit (ν.map E) P := by
    intro I
    have hI : Measurable (I.restrict : (κ × D → ℝ) → (I → ℝ)) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    unfold P
    rw [Measure.map_map hI hEmb.measurable, Measure.map_map hI hEmb.measurable]
    apply finiteRealMeasure_ext_of_linear_combinations
    intro a
    have hm : Measurable (fun z : I → ℝ => ∑ i, a i * z i) :=
      Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _))
    rw [Measure.map_map hm (hI.comp hEmb.measurable), Measure.map_map hm (hI.comp hEmb.measurable)]
    let b (i : I) (k : κ) := if k = i.val.1 then a i else 0
    have he : (fun f => ∑ (i : I), ∑ (k : κ), b i k * f k (i.val.2 : UnitTime)) =
        (fun z : I → ℝ => ∑ i, a i * z i) ∘ I.restrict ∘ E := by
      funext f
      apply Finset.sum_congr rfl
      intro i _
      change (∑ k, b i k * f k (i.val.2 : UnitTime)) = a i * f i.val.1 (i.val.2 : UnitTime)
      simp [b]
    have h' := h I (fun i _ => (i.val.2 : UnitTime)) b
    rw [he] at h'
    exact h'.symm
  have hm := hμ.unique hν
  ext1 s _
  have he : (μ.map E) (E '' s) = (ν.map E) (E '' s) :=
    congrArg (fun m : Measure (κ × D → ℝ) => m (E '' s)) hm
  rw [hEmb.map_apply μ, hEmb.map_apply ν, hinj.preimage_image] at he
  exact he

end

end SixVertexJams.Brownian
