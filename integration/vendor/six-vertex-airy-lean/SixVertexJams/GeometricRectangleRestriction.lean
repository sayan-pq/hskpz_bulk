import SixVertexJams.GeometricRectangleProduct
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Restricting geometric bulk weights to a translated rectangle -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem measurePreserving_pi_embedding {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (e : κ ↪ ι)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : ι → α => fun i => x (e i))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ) := by
  classical
  let p := fun i : ι => i ∈ Set.range e
  letI : Fintype (Subtype p) := Subtype.fintype p
  letI : Fintype {i : ι // ¬p i} := Subtype.fintype (fun i => ¬p i)
  let v : κ ≃ Subtype p := Equiv.ofInjective e e.injective
  let u := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p
  have hu : MeasurePreserving u (Measure.pi fun _ : ι => μ)
      ((Measure.pi fun _ : Subtype p => μ).prod (Measure.pi fun _ : {i : ι // ¬p i} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  have hf : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Subtype p => μ).prod (Measure.pi fun _ : {i : ι // ¬p i} => μ))
      (Measure.pi fun _ : Subtype p => μ) := measurePreserving_fst
  have hrestrict : MeasurePreserving (fun x : ι → α => fun i : Subtype p => x i.val)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : Subtype p => μ) := hf.comp hu
  have hv : MeasurePreserving (fun x : Subtype p → α => fun i : κ => x (v i))
      (Measure.pi fun _ : Subtype p => μ) (Measure.pi fun _ : κ => μ) :=
    (measurePreserving_piCongrLeft (fun _ : Subtype p => μ) v).symm
  exact hv.comp hrestrict

def restrictGeometricBulk {m n M N : ℕ} (eX : Fin m ↪ Fin M) (eY : Fin n ↪ Fin N)
    (w : Fin N → Fin M → ℕ) : Fin n → Fin m → ℕ :=
  fun j i => w (eY j) (eX i)

theorem measurePreserving_restrictGeometricBulk {m n M N : ℕ} (eX : Fin m ↪ Fin M)
    (eY : Fin n ↪ Fin N) {d : ℝ≥0∞} (hd : d < 1) :
    MeasurePreserving (restrictGeometricBulk eX eY) (geometricBulkLaw M N d) (geometricBulkLaw m n d) := by
  letI := isProbabilityMeasure_geometricLaw hd
  letI := isProbabilityMeasure_geometricVectorLaw M hd
  letI := isProbabilityMeasure_geometricVectorLaw m hd
  have hy := measurePreserving_pi_embedding eY (geometricVectorLaw M d)
  have hx := measurePreserving_pi_embedding eX (geometricLaw d)
  have hrows := measurePreserving_pi (fun _ : Fin n => geometricVectorLaw M d)
    (fun _ : Fin n => geometricVectorLaw m d) (fun _ => hx)
  exact hrows.comp hy

/-- Split independent rows into their initial and terminal parts. -/
theorem measurePreserving_geometricBulk_splitRows (m n r : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    MeasurePreserving (fun w : Fin (n + r) → Fin m → ℕ =>
      ((fun j : Fin n => w (Fin.castAdd r j)), fun j : Fin r => w (Fin.natAdd n j)))
      (geometricBulkLaw m (n + r) d) ((geometricBulkLaw m n d).prod (geometricBulkLaw m r d)) := by
  letI := isProbabilityMeasure_geometricVectorLaw m hd
  let μ := geometricVectorLaw m d
  let e := finSumFinEquiv (m := n) (n := r)
  have hChange := (measurePreserving_piCongrLeft (fun _ : Fin (n + r) => μ) e).symm
  have hSplit := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin n ⊕ Fin r => μ)
  exact hSplit.comp hChange

end

end SixVertexJams.GeometricLPP
