module

public import HalfSpaceKPZ.Polymer.AiryRankedFiniteLaws
public import HalfSpaceKPZ.Polymer.AiryTopLineMomentScaling
public import HalfSpaceKPZ.Polymer.OUConfigurationOrderedIncrement

/-! # Fourth moments for the actual Hermite and Airy ranked pairs -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The physical short-time even moment is transferred to the two
ordered Hermite observations using the exact OU edge normalization. -/
theorem hermiteSoftEdgeRankedLaw_pair_evenMoment {n : ℕ} (t : Fin 2 → ℝ)
    (ht : StrictMono t) (i : Fin (n+1)) (p : ℕ) (C : ℝ)
    (h : Integrable (fun ω ↦ (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p))
        (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)) ∧
      (∫ ω, (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p)
        ∂noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)) ≤
        C*(hermiteSoftEdgeTimeMesh (n+1)*dist (t 0) (t 1))^p) :
    Integrable (fun x : Fin 2 → ℝ ↦ (x 0-x 1)^(2*p))
      (hermiteSoftEdgeRankedLaw n t ht id (fun _ : Fin 2 ↦ i.val)) ∧
    (∫ x : Fin 2 → ℝ, (x 0-x 1)^(2*p)
      ∂(hermiteSoftEdgeRankedLaw n t ht id (fun _ : Fin 2 ↦ i.val) : Measure _)) ≤
      C*dist (t 0) (t 1)^p := by
  let a := hermiteSoftEdgeSpatialMesh (n+1)
  let m := 2*Real.sqrt ((n+1:ℕ):ℝ)
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  let g := hermiteSoftEdgeRankedObservation n (id : Fin 2 → Fin 2) (fun _ : Fin 2 ↦ i.val)
  let F (x : Fin 2 → ℝ) := (x 0-x 1)^(2*p)
  let H (ω : ℕ → Fin (n+1) → ℝ) :=
    (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p)
  have ha : 0 < a := by dsimp [a,hermiteSoftEdgeSpatialMesh]; positivity
  have hg : Measurable g := measurable_hermiteSoftEdgeRankedObservation n _ _
  have hF : Continuous F := ((continuous_apply 0).sub (continuous_apply 1)).pow (2*p)
  have e (ω : ℕ → Fin (n+1) → ℝ) (j : Fin 2) :
      g ω j = a⁻¹*(orderedConfiguration (ω j.val) i-m) := by
    simp only [g,hermiteSoftEdgeRankedObservation,i.isLt,dite_true,id]
    exact orderedConfiguration_affine (ω j.val) (inv_pos.mpr ha) m i
  have hComp : F ∘ g = fun ω ↦ a⁻¹^(2*p)*H ω := by
    funext ω
    change (g ω 0-g ω 1)^(2*p) = _
    rw [e,e]
    simp only [Fin.val_zero,Fin.val_one]
    unfold H
    rw [show a⁻¹*(orderedConfiguration (ω 0) i-m) - a⁻¹*(orderedConfiguration (ω 1) i-m) =
      a⁻¹*(orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i) by ring,mul_pow]
  change Integrable F (μ.map g) ∧ (∫ x, F x ∂μ.map g) ≤ _
  rw [integrable_map_measure hF.aestronglyMeasurable hg.aemeasurable,
    integral_map hg.aemeasurable hF.aestronglyMeasurable]
  change Integrable (F ∘ g) μ ∧ (∫ ω, (F ∘ g) ω ∂μ) ≤ _
  rw [hComp,integral_const_mul]
  refine ⟨h.1.const_mul _,(mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq ?_⟩
  rw [hermiteSoftEdgeTimeMesh_eq_sq_spatialMesh]
  change a⁻¹^(2*p)*(C*(a^2*dist (t 0) (t 1))^p) = C*dist (t 0) (t 1)^p
  rw [mul_pow,← pow_mul,inv_pow]
  field_simp [pow_ne_zero (2*p) ha.ne']

/-- Even moments for every fixed rank pass from the stationary
noncolliding OU paths to the actual ranked Airy pair law. -/
theorem airyRankedFiniteLaw_pair_evenMoment_of_shortOUChain (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (i : Fin (n+1)) (r : ℕ → Ioo (0:ℝ) 1), -Real.log (r 0 : ℝ) ≤ 1 →
      Integrable (fun ω ↦ (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p))
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p)
        ∂noncollidingOUChain (n+1) r) ≤ C*(-Real.log (r 0 : ℝ))^p)
    (t : Fin 2 → ℝ) (ht : StrictMono t) (rank : ℕ) :
    Integrable (fun x : Fin 2 → ℝ ↦ (x 0-x 1)^(2*p))
      (airyRankedFiniteLaw t ht id (fun _ : Fin 2 ↦ rank)) ∧
    (∫ x : Fin 2 → ℝ, (x 0-x 1)^(2*p) ∂(airyRankedFiniteLaw t ht id (fun _ : Fin 2 ↦ rank) : Measure _)) ≤
      C*dist (t 0) (t 1)^p := by
  let F (x : Fin 2 → ℝ) := (x 0-x 1)^(2*p)
  have hF : Continuous F := ((continuous_apply 0).sub (continuous_apply 1)).pow (2*p)
  have hf : 0 ≤ F := fun _ ↦ by unfold F; rw [pow_mul]; positivity
  apply integral_nonneg_le_of_probabilityWeakLimit
    (tendsto_hermiteSoftEdgeRankedLaw t ht id (fun _ : Fin 2 ↦ rank)) hF hf
    (mul_nonneg hC (pow_nonneg dist_nonneg p))
  filter_upwards [eventually_ge_atTop rank,
      (tendsto_hermiteSoftEdgeTimeMesh_mul (dist (t 0) (t 1))).eventually_lt_const zero_lt_one] with n hn hr
  let i : Fin (n+1) := ⟨rank,Nat.lt_succ_of_le hn⟩
  let r := hermiteSoftEdgeCorrelations n t ht
  have hTime : -Real.log (r 0 : ℝ) = hermiteSoftEdgeTimeMesh (n+1)*dist (t 0) (t 1) := by
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (ht (by decide : (0 : Fin 2) < 1)).le)]
    change -Real.log (Real.exp (-(hermiteSoftEdgeTimeMesh (n+1)*(t 1-t 0)))) = _
    rw [Real.log_exp,neg_neg]
  refine hermiteSoftEdgeRankedLaw_pair_evenMoment t ht i p C ?_
  simpa only [← hTime] using h n i r (hTime ▸ hr.le)

end HalfSpaceKPZ.Polymer
