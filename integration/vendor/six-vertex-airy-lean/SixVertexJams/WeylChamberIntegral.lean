import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Integration of symmetric functions over the Weyl chamber
-/

namespace SixVertexJams.Dyson

open Set Finset MeasureTheory Equiv
open scoped BigOperators

noncomputable section

def strictChamber (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

theorem isOpen_strictChamber (n : ℕ) : IsOpen (strictChamber n) := by
  have he : strictChamber n = ⋂ (i : Fin n), ⋂ (j : Fin n), ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp [strictChamber, StrictMono]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

private theorem exists_unique_ordering {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) := by
  classical
  let s := Finset.univ.image x
  have hs : s.card = n := by
    unfold s
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let q := s.orderEmbOfFin hs
  have hQ (i : Fin n) : ∃ j, x j = q i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j, hj⟩
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro i j hj
    apply q.injective
    rw [← hg i, ← hg j, hj]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hσ : x ∘ σ = q := funext hg
  refine ⟨σ, by change StrictMono (x ∘ σ); rw [hσ]; exact q.strictMono, ?_⟩
  intro τ hτ
  have hEq : x ∘ τ = q := Finset.orderEmbOfFin_unique hs (fun i => Finset.mem_image.mpr
    ⟨τ i, Finset.mem_univ _, rfl⟩) hτ
  apply Equiv.ext
  intro i
  exact hx ((congrFun hEq i).trans (congrFun hσ i).symm)

/-- A symmetric integrable function vanishing at coordinate collisions
integrates to the same value on each ordering chamber. -/
theorem integral_eq_factorial_mul_integral_strictChamber {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hF : Integrable f volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x)
    (hEq : ∀ x, ¬ Function.Injective x → f x = 0) :
    (∫ x, f x) = (n.factorial : ℝ) * ∫ x in strictChamber n, f x := by
  classical
  let C (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) := {x | StrictMono (x ∘ σ)}
  let J (σ : Equiv.Perm (Fin n)) := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).symm
  have hJ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : J σ x = x ∘ σ := rfl
  have hC (σ : Equiv.Perm (Fin n)) : MeasurableSet (C σ) := by
    change MeasurableSet (J σ ⁻¹' strictChamber n)
    exact (isOpen_strictChamber n).measurableSet.preimage (J σ).measurable
  have hSplit (x : Fin n → ℝ) : f x = ∑ σ : Equiv.Perm (Fin n), (C σ).indicator f x := by
    by_cases hx : Function.Injective x
    · obtain ⟨τ, hτ, hUnique⟩ := exists_unique_ordering x hx
      rw [Finset.sum_eq_single τ]
      · rw [indicator_of_mem (show x ∈ C τ from hτ)]
      · intro σ _ hστ
        exact indicator_of_notMem (fun h => hστ (hUnique σ h)) _
      · simp
    · rw [hEq x hx]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      exact indicator_of_notMem (fun h => hx (by
        intro i j hij
        exact σ.symm.injective ((show StrictMono (x ∘ σ) from h).injective (by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij)))) _
  have hInt (σ : Equiv.Perm (Fin n)) :
      (∫ x, (C σ).indicator f x) = ∫ x in strictChamber n, f x := by
    let g := (strictChamber n).indicator f
    have hMp := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).symm
    have he : (C σ).indicator f = g ∘ J σ := by
      funext x
      change (C σ).indicator f x = (strictChamber n).indicator f (J σ x)
      by_cases hx : x ∈ C σ
      · have h' : J σ x ∈ strictChamber n := hx
        rw [indicator_of_mem hx, indicator_of_mem h', hJ, hSym]
      · have h' : J σ x ∉ strictChamber n := hx
        rw [indicator_of_notMem hx, indicator_of_notMem h']
    rw [he]
    change (∫ x, g ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).symm x)) = _
    rw [hMp.integral_comp']
    exact integral_indicator (isOpen_strictChamber n).measurableSet
  calc
    _ = ∫ x, ∑ σ : Equiv.Perm (Fin n), (C σ).indicator f x :=
      integral_congr_ae (ae_of_all _ hSplit)
    _ = ∑ σ : Equiv.Perm (Fin n), (∫ x, (C σ).indicator f x) :=
      integral_finsetSum _ (fun σ _ => hF.indicator (hC σ))
    _ = _ := by simp [hInt, Fintype.card_perm, nsmul_eq_mul]

end

end SixVertexJams.Dyson
