module

public import HalfSpaceKPZ.Polymer.HermiteOUPathDensity

import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # The finite path law of the labelled noncolliding OU chain -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem measurable_snoc {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (fun z : (Fin (k+1) → X) × X ↦ Fin.snoc (α := fun _ ↦ X) z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : (Fin (k+1) → X) × X → X))
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem lintegral_pi_snoc {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Fin (k+2) → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : (Fin (k+2) → X) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (Fin.snoc (α := fun _ ↦ X) x y) ∂μ (Fin.last (k+1))
      ∂Measure.pi (fun i : Fin (k+1) ↦ μ i.castSucc)) = ∫⁻ z, f z ∂Measure.pi μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ X) (Fin.last (k+1))
  have hMP : MeasurePreserving e (Measure.pi μ)
      ((μ (Fin.last (k+1))).prod (Measure.pi fun i : Fin (k+1) ↦ μ i.castSucc)) := by
    simpa [e] using measurePreserving_piFinSuccAbove μ (Fin.last (k+1))
  have he (x : Fin (k+1) → X) (y : X) : e.symm (y,x) = Fin.snoc (α := fun _ ↦ X) x y := by
    change (Fin.insertNth (α := fun _ ↦ X) (Fin.last (k+1)) y x) = Fin.snoc x y
    rw [Fin.insertNth_last]
    rfl
  rw [← (hMP.symm e).lintegral_comp_emb e.symm.measurableEmbedding f,
    lintegral_prod_symm (fun a ↦ f (e.symm a)) (hf.comp e.symm.measurable).aemeasurable]
  simp_rw [he]

private def ouHistoryKernel (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    Kernel (↥(Finset.Iic j) → Fin n → ℝ) (Fin n → ℝ) :=
  (noncollidingOUKernel n (r j)).comap (fun x ↦ x ⟨j, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

private instance (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    IsMarkovKernel (ouHistoryKernel n r j) := by
  have := isMarkovKernel_noncollidingOUKernel n (r j).property.1 (r j).property.2
  unfold ouHistoryKernel
  infer_instance

private theorem noncollidingOUChain_eq_trajMeasure (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    noncollidingOUChain n r =
      Kernel.trajMeasure (noncollidingOUStationaryLaw n) (ouHistoryKernel n r) := rfl

private theorem noncollidingOUChain_map_zero (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    (noncollidingOUChain n r).map (fun x ↦ x 0) = noncollidingOUStationaryLaw n := by
  let X := Fin n → ℝ
  let e := MeasurableEquiv.funUnique (↥(Finset.Iic (0:ℕ))) X
  have hEq : (fun x : ℕ → X ↦ x 0) = e ∘ frestrictLe 0 := by
    funext x
    change x 0 = x (default : ↥(Finset.Iic (0:ℕ))).val
    have hh : (default : ↥(Finset.Iic (0:ℕ))).val ≤ 0 :=
      Finset.mem_Iic.mp (default : ↥(Finset.Iic (0:ℕ))).property
    rw [Nat.le_zero.mp hh]
  rw [hEq, ← Measure.map_map e.measurable (measurable_frestrictLe 0)]
  rw [noncollidingOUChain_eq_trajMeasure]
  unfold Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]
  change ((noncollidingOUStationaryLaw n).map e.symm).map e = _
  rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

private theorem noncollidingOUChain_lintegral_snoc (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1)
    (f : (Fin (k+2) → Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (fun i : Fin (k+2) ↦ x i.val) ∂noncollidingOUChain n r) =
      ∫⁻ x, ∫⁻ y, f (Fin.snoc (fun i : Fin (k+1) ↦ x i.val) y)
        ∂noncollidingOUKernel n (r k) (x k) ∂noncollidingOUChain n r := by
  let X := Fin n → ℝ
  let κ := ouHistoryKernel n r
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ ↦ X)
    (μ₀ := noncollidingOUStationaryLaw n) (κ := κ) (a := k)
  let P (u : ↥(Finset.Iic k) → X) (i : Fin (k+1)) : X :=
    u ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  have hP : Measurable P := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let F (u : (↥(Finset.Iic k) → X) × X) : ℝ≥0∞ := f (Fin.snoc (P u.1) u.2)
  have hF : Measurable F := hf.comp ((measurable_snoc k).comp ((hP.comp measurable_fst).prodMk measurable_snd))
  have hS (x : ℕ → X) :
      F (frestrictLe k x,x (k+1)) = f (fun i : Fin (k+2) ↦ x i.val) := by
    unfold F
    apply congrArg f
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [P]
  rw [← noncollidingOUChain_eq_trajMeasure] at h
  have hI := congrArg (fun μ ↦ ∫⁻ u, F u ∂μ) h
  rw [Measure.lintegral_compProd hF,
    lintegral_map (f := fun u ↦ ∫⁻ y, F (u,y) ∂κ k u)
      (hF.lintegral_kernel_prod_right') (measurable_frestrictLe k),
    lintegral_map hF (by fun_prop)] at hI
  simp_rw [hS] at hI
  exact hI.symm

/-- The actual finite OU trajectory has the product density on its labelled configurations. -/
theorem lintegral_noncollidingOUChain_prefix (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1)
    (f : (Fin (k+1) → Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (fun i : Fin (k+1) ↦ x i.val) ∂noncollidingOUChain n r) =
      ∫⁻ x, ENNReal.ofReal (noncollidingOUPathDensity r x) * f x
        ∂Measure.pi (fun _ ↦ Measure.pi fun _ ↦ volume) := by
  induction k with
  | zero =>
    let X := Fin n → ℝ
    let _ : Unique (Fin (0+1)) := (inferInstance : Unique (Fin 1))
    let e := MeasurableEquiv.funUnique (Fin (0+1)) X
    have hEq (x : ℕ → X) : (fun i : Fin (0+1) ↦ x i.val) = e.symm (x 0) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have hMP : MeasurePreserving e (Measure.pi (fun _ : Fin (0+1) ↦ Measure.pi fun _ ↦ volume))
        (Measure.pi fun _ ↦ volume) := measurePreserving_piUnique _
    have hD : Measurable (fun x : X ↦ hermiteDet x ^ 2 / (n.factorial : ℝ)) :=
      continuous_hermiteDet.measurable.pow_const _ |>.div_const _
    have hG : Measurable (fun z : X ↦ f (e.symm z)) := hf.comp e.symm.measurable
    have hForm (x : X) : noncollidingOUPathDensity r (e.symm x) = hermiteDet x ^ 2 / (n.factorial : ℝ) := by
      simp [noncollidingOUPathDensity, e]
    simp_rw [hEq]
    rw [← lintegral_map (f := fun z : X ↦ f (e.symm z))
      (hf.comp e.symm.measurable) (measurable_pi_apply 0),
      noncollidingOUChain_map_zero, noncollidingOUStationaryLaw]
    simp_rw [noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq]
    rw [lintegral_withDensity_eq_lintegral_mul _ hD.ennreal_ofReal hG,
      ← (hMP.symm e).lintegral_comp_emb e.symm.measurableEmbedding
        (fun x ↦ ENNReal.ofReal (noncollidingOUPathDensity r x) * f x)]
    simp_rw [hForm]
    rfl
  | succ k ih =>
    let X := Fin n → ℝ
    let ρ : Measure X := Measure.pi fun _ ↦ volume
    let K : Kernel (Fin (k+1) → X) X := (noncollidingOUKernel n (r k)).comap
      (fun x ↦ x (Fin.last k)) (measurable_pi_apply _)
    let _ : IsMarkovKernel K :=
      haveI := isMarkovKernel_noncollidingOUKernel n (r k).property.1 (r k).property.2
      inferInstance
    let F (z : (Fin (k+1) → X) × X) : ℝ≥0∞ := f (Fin.snoc z.1 z.2)
    have hF : Measurable F := hf.comp (measurable_snoc k)
    let g (x : Fin (k+1) → X) : ℝ≥0∞ := ∫⁻ y, F (x,y) ∂K x
    have hg : Measurable g := hF.lintegral_kernel_prod_right'
    rw [noncollidingOUChain_lintegral_snoc n k r f hf]
    change (∫⁻ x, g (fun i : Fin (k+1) ↦ x i.val) ∂noncollidingOUChain n r) = _
    rw [ih g hg]
    have hFull : Measurable fun z : Fin (k+2) → X ↦
        ENNReal.ofReal (noncollidingOUPathDensity r z) * f z :=
      (measurable_noncollidingOUPathDensity r).ennreal_ofReal.mul hf
    rw [← lintegral_pi_snoc (fun _ ↦ ρ) _ hFull]
    apply lintegral_congr
    intro x
    simp_rw [noncollidingOUPathDensity_snoc, ENNReal.ofReal_mul (noncollidingOUPathDensity_nonneg r x),
      mul_assoc]
    by_cases hx : Function.Injective (x (Fin.last k))
    · have hK : K x = noncollidingOUTransition (r k) (x (Fin.last k)) :=
        noncollidingOUKernel_apply_of_injective _ _ hx
      have hM : Measurable (fun y ↦ ENNReal.ofReal
          (noncollidingOUTransitionDensity (r k) (x (Fin.last k)) y)) :=
        ((measurable_noncollidingOUTransitionDensity n (r k)).comp measurable_prodMk_left).ennreal_ofReal
      have mf : Measurable (fun y ↦ F (x,y)) := hF.comp measurable_prodMk_left
      unfold g
      rw [hK, noncollidingOUTransition, lintegral_withDensity_eq_lintegral_mul _ hM mf]
      exact (lintegral_const_mul (ENNReal.ofReal (noncollidingOUPathDensity r x)) (hM.mul mf)).symm
    · simp [noncollidingOUPathDensity_eq_zero_of_collision r x hx]

end HalfSpaceKPZ.Polymer
