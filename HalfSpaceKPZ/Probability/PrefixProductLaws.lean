module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Data.Finset.Lattice.Fold

/-! # Finite prefixes determine a countable product with a fixed extra coordinate -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ

universe u

/-- Keep the first `n` indexed coordinates and the complete final coordinate. -/
@[expose] def prefixProductProjection {A B : Type*} (n : ℕ) (p : (ℕ → A) × B) : (Fin n → A) × B :=
  (fun i ↦ p.1 i.val,p.2)

theorem measurable_prefixProductProjection {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (n : ℕ) : Measurable (prefixProductProjection (A := A) (B := B) n) :=
  (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_fst).prodMk measurable_snd

/-- Joint finite-prefix laws determine the full law, including all dependence
on the additional coordinate. -/
theorem measure_eq_of_map_prefixProductProjection {A B : Type u} [MeasurableSpace A] [MeasurableSpace B]
    {P Q : Measure ((ℕ → A) × B)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n, P.map (prefixProductProjection n) = Q.map (prefixProductProjection n)) : P = Q := by
  let α : Option ℕ → Type u
    | none => B
    | some _ => A
  let _ : ∀ i, MeasurableSpace (α i) := fun i ↦ by cases i <;> exact inferInstance
  let e : (∀ i, α i) ≃ᵐ (ℕ → A) × B := MeasurableEquiv.piOptionEquivProd α
  apply e.symm.map_measurableEquiv_injective
  let P' := P.map e.symm
  let Q' := Q.map e.symm
  have hProj (S : Finset (Option ℕ)) : P'.map S.restrict = Q'.map S.restrict := by
    let n := S.sup (fun o ↦ o.elim 0 (·+1))
    have hn (i : ℕ) (hi : some i ∈ S) : i < n :=
      Finset.le_sup (f := fun o ↦ o.elim 0 (·+1)) hi
    let F (p : (Fin n → A) × B) (i : S) : α i.val :=
      match i with
      | ⟨none,_⟩ => p.2
      | ⟨some j,hj⟩ => p.1 ⟨j,hn j hj⟩
    have mF : Measurable F := Measurable.of_eval fun i ↦ by
      obtain ⟨i,hi⟩ := i
      cases i with
      | none => exact measurable_snd
      | some j => exact (measurable_pi_apply (⟨j,hn j hi⟩ : Fin n)).comp measurable_fst
    have hF : S.restrict ∘ e.symm = F ∘ prefixProductProjection n := by
      funext p i
      obtain ⟨i,hi⟩ := i
      cases i <;> rfl
    change (P.map e.symm).map S.restrict = (Q.map e.symm).map S.restrict
    rw [Measure.map_map S.measurable_restrict e.symm.measurable,
      Measure.map_map S.measurable_restrict e.symm.measurable,hF,
      ← Measure.map_map mF (measurable_prefixProductProjection n),
      ← Measure.map_map mF (measurable_prefixProductProjection n),h n]
  exact IsProjectiveLimit.unique (P := fun S ↦ Q'.map S.restrict) hProj (fun _ ↦ rfl)

/-- An exterior projection retaining all kernel parameters commutes with
adjoining an interior sample by the kernel. -/
theorem map_compProd_keep_interior_of_factor {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (μ : Measure A) [IsFiniteMeasure μ] {f : A → B} (mf : Measurable f)
    (κ : Kernel A Y) (η : Kernel B Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ x, κ x = η (f x)) :
    (μ.compProd κ).map (fun p ↦ (f p.1,p.2)) = (μ.map f).compProd η := by
  apply Measure.ext_prod
  intro S T mS mT
  have mF : Measurable (fun p : A × Y ↦ (f p.1,p.2)) :=
    (mf.comp measurable_fst).prodMk measurable_snd
  have hSet : (fun p : A × Y ↦ (f p.1,p.2)) ⁻¹' (S ×ˢ T) = (f ⁻¹' S) ×ˢ T := rfl
  rw [Measure.map_apply mF (mS.prod mT),hSet,
    Measure.compProd_apply_prod (mf mS) mT,Measure.compProd_apply_prod mS mT]
  simp only [h]
  exact (setLIntegral_map mS (η.measurable_coe mT) mf).symm

end HalfSpaceKPZ
