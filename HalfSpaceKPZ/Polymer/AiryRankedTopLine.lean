module

public import HalfSpaceKPZ.Polymer.AiryRankedProcess
public import HalfSpaceKPZ.Polymer.AiryTopLineProcess
public import HalfSpaceKPZ.Polymer.OUConfigurationOrderedIncrement

/-! # Identity of the first ranked law and the canonical Airy top line -/

noncomputable section

public section

open Filter MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Sorting in descending order places the configuration maximum first. -/
theorem orderedConfiguration_zero_eq_configurationMaximum {n : ℕ} (x : Fin (n+1) → ℝ) :
    orderedConfiguration x 0 = configurationMaximum x := by
  let i := Tuple.sortDesc x
  apply le_antisymm ((configurationMaximum_le_iff x _).mp le_rfl (i 0))
  apply (configurationMaximum_le_iff x _).mpr
  intro j
  have hj := antitone_orderedConfiguration x (Fin.zero_le (i.symm j))
  change x (i (i.symm j)) ≤ orderedConfiguration x 0 at hj
  change x j ≤ orderedConfiguration x 0
  simpa only [Equiv.apply_symm_apply] using hj

/-- The rank-zero observation of the finite Hermite process is its
maximum with the same edge scaling and centering. -/
theorem hermiteSoftEdgeRankedLaw_zero_eq_maximaLaw {k : ℕ} (n : ℕ)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    (hermiteSoftEdgeRankedLaw n t ht id (fun _ : Fin (k+1) ↦ 0) : Measure _) =
      hermiteSoftEdgeMaximaLaw n t ht := by
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  change μ.map (hermiteSoftEdgeRankedObservation n id (fun _ : Fin (k+1) ↦ 0)) =
    μ.map (fun ω j ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ *
      (configurationMaximum (ω j.val)-2*Real.sqrt ((n+1:ℕ):ℝ)))
  congr 1
  funext ω j
  simp only [hermiteSoftEdgeRankedObservation, Nat.zero_lt_succ, dite_true,id_eq]
  have hpos : 0 < (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ := by
    unfold hermiteSoftEdgeSpatialMesh
    positivity
  rw [show hermiteSoftEdgeConfiguration n ω j = fun i ↦
    (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ * (ω j.val i - 2*Real.sqrt ((n+1:ℕ):ℝ)) from rfl]
  rw [orderedConfiguration_affine (ω j.val) hpos]
  exact congrArg (fun x ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ * (x - 2*Real.sqrt ((n+1:ℕ):ℝ)))
    (orderedConfiguration_zero_eq_configurationMaximum (ω j.val))

/-- The top component of the ranked Airy finite laws is the canonical
Airy top-line law on every strictly increasing finite time grid. -/
theorem airyRankedFiniteLaw_zero_eq_topLineFiniteLaw {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) :
    airyRankedFiniteLaw t ht id (fun _ : Fin (k+1) ↦ 0) = airyTopLineFiniteLaw t ht.injective := by
  apply tendsto_nhds_unique (tendsto_hermiteSoftEdgeRankedLaw t ht id (fun _ : Fin (k+1) ↦ 0))
  apply (tendsto_hermiteSoftEdgeMaximaLaw_airyTopLineFiniteLaw t ht).congr
  intro n
  exact ProbabilityMeasure.toMeasure_injective (hermiteSoftEdgeRankedLaw_zero_eq_maximaLaw n t ht).symm

/-- The first row of the ranked process has the canonical stationary
Airy top-line process law. -/
theorem airyRankedProcessLaw_map_topLine :
    airyRankedProcessLaw.map (fun x : ℕ × ℝ → ℝ ↦ fun t ↦ x (0,t)) = airyTopLineProcessLaw := by
  classical
  let R (x : ℕ × ℝ → ℝ) (t : ℝ) := x (0,t)
  let μ := airyRankedProcessLaw.map R
  have mR : Measurable R := Measurable.of_eval fun t ↦ measurable_pi_apply (0,t)
  have hP : IsProjectiveLimit μ (fun s ↦ (airyTopLineFinsetLaw s : Measure (s → ℝ))) := by
    intro s
    let S := insert 0 s
    let k := S.card-1
    have hN : 0 < S.card := Finset.card_pos.mpr ⟨0,Finset.mem_insert_self _ _⟩
    let e : Fin (k+1) ≃o S := S.orderIsoOfFin (by unfold k; omega)
    let t (j : Fin (k+1)) := (e j).val
    have ht : StrictMono t := e.strictMono
    let eS (v : s) : Fin (k+1) := e.symm ⟨v.val,Finset.mem_insert_of_mem v.property⟩
    let F (x : ℝ → ℝ) : Fin (k+1) → ℝ := x ∘ t
    let G (x : Fin (k+1) → ℝ) : s → ℝ := x ∘ eS
    have mF : Measurable F := Measurable.of_eval fun j ↦ measurable_pi_apply (t j)
    have mG : Measurable G := Measurable.of_eval fun j ↦ measurable_pi_apply (eS j)
    have hRest : G ∘ F = s.restrict := by
      funext x j
      change x ((e (e.symm ⟨j.val,Finset.mem_insert_of_mem j.property⟩)).val) = x j.val
      rw [OrderIso.apply_symm_apply]
    have hTop : μ.map F = airyTopLineProcessLaw.map F := by
      rw [show μ = airyRankedProcessLaw.map R from rfl,Measure.map_map mF mR]
      change airyRankedProcessLaw.map (fun x j ↦ x (0,t j)) = airyTopLineProcessLaw.map (fun x ↦ x ∘ t)
      rw [show (fun (x : ℕ × ℝ → ℝ) (j : Fin (k+1)) ↦ x (0,t j)) =
        (fun x j ↦ x ((fun _ : Fin (k+1) ↦ (0:ℕ)) j,t (id j))) from rfl,
        airyRankedProcessLaw_map_eval t ht id (fun _ : Fin (k+1) ↦ 0),
        airyRankedFiniteLaw_zero_eq_topLineFiniteLaw t ht,airyTopLineProcessLaw_map_eval t ht.injective]
    rw [← hRest,← Measure.map_map mG mF,hTop,Measure.map_map mG mF,hRest]
    exact airyTopLineProcessLaw_map_finset s
  exact hP.unique airyTopLineProcessLaw_map_finset

end HalfSpaceKPZ.Polymer
