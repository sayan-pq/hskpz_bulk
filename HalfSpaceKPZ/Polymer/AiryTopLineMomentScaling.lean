module

public import HalfSpaceKPZ.Polymer.AiryTopLineMomentLimit

/-! # Physical OU fourth moments in Airy edge coordinates -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The exact OU edge time mesh is the square of the spatial mesh. -/
theorem hermiteSoftEdgeTimeMesh_eq_sq_spatialMesh (N : ℕ) :
    hermiteSoftEdgeTimeMesh N = hermiteSoftEdgeSpatialMesh N ^ 2 := by
  rw [hermiteSoftEdgeTimeMesh,hermiteSoftEdgeSpatialMesh,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num

/-- The physical time gap of a fixed pair of edge observations tends to zero. -/
theorem tendsto_hermiteSoftEdgeTimeMesh_mul (d : ℝ) :
    Tendsto (fun n : ℕ ↦ hermiteSoftEdgeTimeMesh (n+1)*d) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ ((n+1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ ↦ hermiteSoftEdgeTimeMesh (n+1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp hN
  simpa only [zero_mul] using h.mul_const d

/-- For the same finite OU chain, edge rescaling multiplies a top-particle
fourth moment by the inverse fourth power of the spatial mesh. -/
theorem hermiteSoftEdgeMaximaLaw_integrable_fourthMoments {n : ℕ} (t : Fin 2 → ℝ)
    (ht : StrictMono t) (C : ℝ)
    (hI : Integrable (fun x ↦ (x 0-x 1)^4)
      (noncollidingOUMaximaLaw n (hermiteSoftEdgeCorrelations n t ht) (Fin.val : Fin 2 → ℕ) 0 1))
    (hM : (∫ x, (x 0-x 1)^4
      ∂noncollidingOUMaximaLaw n (hermiteSoftEdgeCorrelations n t ht) (Fin.val : Fin 2 → ℕ) 0 1) ≤
        C * (hermiteSoftEdgeTimeMesh (n+1) * dist (t 0) (t 1))^2) :
    Integrable (fun x ↦ (x 0-x 1)^4) (hermiteSoftEdgeMaximaLaw n t ht) ∧
    (∫ x, (x 0-x 1)^4 ∂hermiteSoftEdgeMaximaLaw n t ht) ≤ C * dist (t 0) (t 1)^2 := by
  let a := hermiteSoftEdgeSpatialMesh (n+1)
  let m := 2*√((n+1:ℕ):ℝ)
  let r := hermiteSoftEdgeCorrelations n t ht
  let f (x : Fin 2 → ℝ) (i : Fin 2) := a⁻¹*(x i-m)
  let μ := noncollidingOUMaximaLaw n r (Fin.val : Fin 2 → ℕ) 0 1
  let g (x : ℕ → Fin (n+1) → ℝ) (i : Fin 2) := configurationMaximum (x i.val)
  have mf : Measurable f := Measurable.of_eval fun i ↦ by
    change Measurable (fun x : Fin 2 → ℝ ↦ a⁻¹*(x i-m))
    exact ((measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) i).sub_const m).const_mul (a⁻¹)
  have mg : Measurable g := Measurable.of_eval fun i ↦
    (measurable_configurationMaximum n).comp (measurable_pi_apply i.val)
  have hBase : μ = (noncollidingOUChain (n+1) r).map g := by
    simp [μ,noncollidingOUMaximaLaw,g]
  have hLaw : hermiteSoftEdgeMaximaLaw n t ht = μ.map f := by
    rw [hBase,Measure.map_map mf mg]
    rfl
  let F (x : Fin 2 → ℝ) := (x 0-x 1)^4
  have hF : Continuous F := ((continuous_apply 0).sub (continuous_apply 1)).pow 4
  have he : F ∘ f = fun x ↦ a⁻¹^4*F x := by
    funext x
    dsimp [F,f]
    ring
  change Integrable F _ ∧ (∫ x, F x ∂_) ≤ _
  rw [hLaw,integrable_map_measure hF.aestronglyMeasurable mf.aemeasurable,
    integral_map mf.aemeasurable hF.aestronglyMeasurable]
  change Integrable (F ∘ f) μ ∧ (∫ x, (F ∘ f) x ∂μ) ≤ C * dist (t 0) (t 1)^2
  rw [he,integral_const_mul]
  refine ⟨hI.const_mul _,?_⟩
  have ha : 0 < a := by dsimp [a,hermiteSoftEdgeSpatialMesh]; positivity
  calc
    _ ≤ a⁻¹^4 * (C * (hermiteSoftEdgeTimeMesh (n+1) * dist (t 0) (t 1))^2) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by
      rw [hermiteSoftEdgeTimeMesh_eq_sq_spatialMesh]
      change a⁻¹^4*(C*(a^2*dist (t 0) (t 1))^2) = C*dist (t 0) (t 1)^2
      field_simp

/-- Uniform fourth moments in physical OU coordinates give a continuous
Airy top-line law through the exact Hermite edge normalization. -/
theorem airyTopLineFourthMomentBound_of_unscaled_hermite (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (t : Fin 2 → ℝ) (ht : StrictMono t), ∀ᶠ n in atTop,
      Integrable (fun x ↦ (x 0-x 1)^4)
        (noncollidingOUMaximaLaw n (hermiteSoftEdgeCorrelations n t ht) (Fin.val : Fin 2 → ℕ) 0 1) ∧
      (∫ x, (x 0-x 1)^4 ∂noncollidingOUMaximaLaw n (hermiteSoftEdgeCorrelations n t ht) (Fin.val : Fin 2 → ℕ) 0 1) ≤
        C * (hermiteSoftEdgeTimeMesh (n+1) * dist (t 0) (t 1))^2) :
    AiryTopLineFourthMomentBound :=
  airyTopLineFourthMomentBound_of_hermite C hC (fun t ht ↦
    (h t ht).mono fun _ hn ↦ hermiteSoftEdgeMaximaLaw_integrable_fourthMoments t ht C hn.1 hn.2)

/-- A rank-uniform fourth moment bound for short physical OU gaps
suffices for the Airy top-line fourth moment bound at all fixed times. -/
theorem airyTopLineFourthMomentBound_of_shortOUChain (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1), -Real.log (r 0 : ℝ) ≤ 1 →
      Integrable (fun x ↦ (configurationMaximum (x 0)-configurationMaximum (x 1))^4)
        (noncollidingOUChain (n+1) r) ∧
      (∫ x, (configurationMaximum (x 0)-configurationMaximum (x 1))^4 ∂noncollidingOUChain (n+1) r)
        ≤ C * (-Real.log (r 0 : ℝ))^2) :
    AiryTopLineFourthMomentBound := by
  apply airyTopLineFourthMomentBound_of_unscaled_hermite C hC
  intro t ht
  filter_upwards [(tendsto_hermiteSoftEdgeTimeMesh_mul (dist (t 0) (t 1))).eventually_lt_const
    zero_lt_one] with n hn
  let r := hermiteSoftEdgeCorrelations n t ht
  have hd : dist (t 0) (t 1) = t 1-t 0 := by
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (ht (by decide : (0 : Fin 2) < 1)).le)]
  have hTime : -Real.log (r 0 : ℝ) = hermiteSoftEdgeTimeMesh (n+1) * dist (t 0) (t 1) := by
    rw [hd]
    change -Real.log (Real.exp (-(hermiteSoftEdgeTimeMesh (n+1) * (t 1-t 0)))) = _
    rw [Real.log_exp,neg_neg]
  obtain ⟨hi,hm⟩ := h n r (hTime ▸ hn.le)
  rw [hTime] at hm
  let g (x : ℕ → Fin (n+1) → ℝ) (i : Fin 2) := configurationMaximum (x i.val)
  have mg : Measurable g := Measurable.of_eval fun i ↦
    (measurable_configurationMaximum n).comp (measurable_pi_apply i.val)
  have hLaw : noncollidingOUMaximaLaw n r (Fin.val : Fin 2 → ℕ) 0 1 =
      (noncollidingOUChain (n+1) r).map g := by
    simp [noncollidingOUMaximaLaw,g]
  change Integrable _ (noncollidingOUMaximaLaw n r (Fin.val : Fin 2 → ℕ) 0 1) ∧
    (∫ x, (x 0-x 1)^4 ∂noncollidingOUMaximaLaw n r (Fin.val : Fin 2 → ℕ) 0 1) ≤ _
  rw [hLaw]
  have hF : Continuous (fun x : Fin 2 → ℝ ↦ (x 0-x 1)^4) :=
    ((continuous_apply 0).sub (continuous_apply 1)).pow 4
  rw [integrable_map_measure hF.aestronglyMeasurable mg.aemeasurable,
    integral_map mg.aemeasurable hF.aestronglyMeasurable]
  exact ⟨hi,hm⟩

end HalfSpaceKPZ.Polymer
