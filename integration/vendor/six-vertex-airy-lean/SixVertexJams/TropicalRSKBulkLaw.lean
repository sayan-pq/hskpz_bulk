import SixVertexJams.TropicalRSKCells
import SixVertexJams.GeometricRectangleProduct
import SixVertexJams.ProbeCoarseBlocks

/-!
# The independent geometric field supplies the weights of a growth plan
-/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

theorem BoundaryGrowth.count_true_eq {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) : finish.count true = start.count true := by
  induction plan with
  | empty => rfl
  | addCell _ ih => simpa [List.count_append] using ih

theorem BoundaryContainsCell.right_lt {word : List Bool} {p c : ℕ × ℕ}
    (h : BoundaryContainsCell word p c) : c.1 < p.1 + word.count true := by
  induction word generalizing p with
  | nil => exact h.elim
  | cons b word ih =>
    cases b
    · simpa [boundaryStep] using ih (p := boundaryStep false p) h
    · rcases h with h | h
      · simp only [List.count_cons, beq_self_eq_true, if_true]
        omega
      · have hb := ih (p := boundaryStep true p) h
        change c.1 < p.1 + 1 + word.count true at hb
        simp only [List.count_cons, beq_self_eq_true, if_true]
        omega

theorem BoundaryContainsCell.top_lt {word : List Bool} {p c : ℕ × ℕ}
    (h : BoundaryContainsCell word p c) : c.2 < p.2 := by
  induction word generalizing p with
  | nil => exact h.elim
  | cons b word ih =>
    cases b
    · exact (ih (p := boundaryStep false p) h).trans_le (Nat.sub_le _ _)
    · rcases h with h | h
      · exact h.2
      · exact ih (p := boundaryStep true p) h

def boundaryBulkIndex {m n k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k) :
    Fin k ↪ (Σ _ : Fin n, Fin m) where
  toFun i :=
    let c := boundaryGrowthCells plan (0,n) i
    have h₀ : (List.replicate n false ++ List.replicate m true).count false ≤ n := by
      simp [List.count_replicate]
    have h := (boundaryGrowthCells_injective plan (p := (0,n)) h₀).2 i
    have hm : word.count true = m := by
      rw [plan.count_true_eq]
      simp [List.count_replicate]
    ⟨⟨c.2,h.top_lt⟩,⟨c.1,by simpa [hm] using h.right_lt⟩⟩
  inj' := by
    intro i j hij
    have h₀ : (List.replicate n false ++ List.replicate m true).count false ≤ n := by
      simp [List.count_replicate]
    apply (boundaryGrowthCells_injective plan (p := (0,n)) h₀).1
    exact Prod.ext
      (congrArg (fun q : Σ _ : Fin n, Fin m => q.2.val) hij)
      (congrArg (fun q : Σ _ : Fin n, Fin m => q.1.val) hij)

private theorem bulkLaw_uncurry (m n : ℕ) {p : ℝ≥0∞} (hp : p < 1) :
    (geometricBulkLaw m n p).map (fun w (i : Σ _ : Fin n, Fin m) => w i.1 i.2) =
      Measure.pi (fun _ : Σ _ : Fin n, Fin m => geometricLaw p) := by
  haveI := isProbabilityMeasure_geometricLaw hp
  let e := (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin m) => ℕ)).symm
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => geometricLaw p))).map e = _
  symm
  apply Measure.pi_eq
  intro s hs
  have h : e ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h i => h i.1 i.2⟩
  rw [e.map_apply, h, Measure.pi_pi, Fintype.prod_sigma]
  simp_rw [Measure.pi_pi]

theorem geometricBulkLaw_map_boundaryCells {m n k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {p : ℝ≥0∞} (hp : p < 1) :
    (geometricBulkLaw m n p).map (fun w (j : Fin k) =>
      gridWeight w (boundaryGrowthCells plan (0,n) j).1 (boundaryGrowthCells plan (0,n) j).2) =
      geometricVectorLaw k p := by
  haveI := isProbabilityMeasure_geometricLaw hp
  let E := boundaryBulkIndex plan
  let F (w : Fin n → Fin m → ℕ) (i : Σ _ : Fin n, Fin m) := w i.1 i.2
  let R (x : (Σ _ : Fin n, Fin m) → ℕ) (i : Fin k) := x (E i)
  have hFun : (fun w (j : Fin k) =>
      gridWeight w (boundaryGrowthCells plan (0,n) j).1 (boundaryGrowthCells plan (0,n) j).2) = R ∘ F := by
    funext w i
    exact gridWeight_apply w (E i).2 (E i).1
  rw [hFun, ← Measure.map_map (measurable_of_countable R) (measurable_of_countable F), bulkLaw_uncurry m n hp]
  let ν := Measure.pi (fun _ : Σ _ : Fin n, Fin m => geometricLaw p)
  have hI : iIndepFun (fun i (x : (Σ _ : Fin n, Fin m) → ℕ) => x i) ν :=
    iIndepFun_pi (X := fun _ : (Σ _ : Fin n, Fin m) => (id : ℕ → ℕ))
      (fun _ => measurable_id.aemeasurable)
  have hM : ∀ i : Fin k, Measurable (fun x : (Σ _ : Fin n, Fin m) → ℕ => x (E i)) :=
    fun i => measurable_pi_apply (E i)
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hM i).aemeasurable)).mp
    (hI.precomp E.injective)
  change ν.map R = geometricVectorLaw k p
  rw [show ν.map R = _ from h]
  change _ = Measure.pi (fun _ : Fin k => geometricLaw p)
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Σ _ : Fin n, Fin m => geometricLaw p) (E i)).map_eq

end

end SixVertexJams.GeometricLPP
