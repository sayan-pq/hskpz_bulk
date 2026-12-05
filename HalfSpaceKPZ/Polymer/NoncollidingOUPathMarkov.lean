module

public import HalfSpaceKPZ.Polymer.HermiteOUFinitePathLaw

import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Stationarity and the prefix Markov property of the labelled OU chain -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The next OU configuration is sampled from the last point of the prefix. -/
@[expose] def noncollidingOUPrefixKernel (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    Kernel (↥(Finset.Iic j) → Fin n → ℝ) (Fin n → ℝ) :=
  (noncollidingOUKernel n (r j)).comap (fun x ↦ x ⟨j, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) : IsMarkovKernel (noncollidingOUPrefixKernel n r j) := by
  have := isMarkovKernel_noncollidingOUKernel n (r j).property.1 (r j).property.2
  unfold noncollidingOUPrefixKernel
  infer_instance

private theorem noncollidingOUChain_eq_traj (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    noncollidingOUChain n r = Kernel.trajMeasure (noncollidingOUStationaryLaw n) (noncollidingOUPrefixKernel n r) := rfl

/-- The stationary OU configuration almost surely has pairwise distinct entries. -/
theorem ae_injective_noncollidingOUStationaryLaw (n : ℕ) :
    ∀ᵐ x ∂noncollidingOUStationaryLaw n, Function.Injective x := by
  let Z := ∫ y, noncollidingOUStationaryWeight (n := n) y ∂(Measure.pi fun _ ↦ volume)
  let q (x : Fin n → ℝ) := ENNReal.ofReal (noncollidingOUStationaryWeight x/Z)
  have mq : Measurable q :=
    ((continuous_noncollidingOUStationaryWeight n).measurable.div_const _).ennreal_ofReal
  change ∀ᵐ x ∂(Measure.pi fun _ ↦ volume).withDensity q, Function.Injective x
  apply (ae_withDensity_iff mq).2
  exact ae_of_all _ fun x hx ↦ by
    by_contra hn
    have hV : (Matrix.vandermonde x).det = 0 :=
      not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hn)
    simp [q,noncollidingOUStationaryWeight,hV] at hx

private theorem lintegral_noncollidingOUStationary_pair {n : ℕ} {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1)
    {f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z, f z ∂(noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n r)) =
      ∫⁻ x : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal ((noncollidingOUStationaryWeight x *
          noncollidingOUTransitionDensity r x y) /
          (∫ a, noncollidingOUStationaryWeight (n := n) a ∂(Measure.pi fun _ ↦ volume))) * f (x,y)
        ∂(Measure.pi fun _ ↦ volume) ∂(Measure.pi fun _ ↦ volume) := by
  let X := Fin n → ℝ
  let ν : Measure X := Measure.pi fun _ ↦ volume
  let μ := noncollidingOUStationaryLaw n
  let K := noncollidingOUKernel n r
  let Z := ∫ y, noncollidingOUStationaryWeight (n := n) y ∂ν
  let q (x : X) := ENNReal.ofReal (noncollidingOUStationaryWeight x/Z)
  let T (p : X × X) := ENNReal.ofReal (noncollidingOUTransitionDensity r p.1 p.2)
  have mT : Measurable T := (measurable_noncollidingOUTransitionDensity n r).ennreal_ofReal
  have mq : Measurable q :=
    ((continuous_noncollidingOUStationaryWeight n).measurable.div_const _).ennreal_ofReal
  have hK : IsMarkovKernel K := isMarkovKernel_noncollidingOUKernel n hr hr₁
  change (∫⁻ z, f z ∂(μ ⊗ₘ K)) = _
  rw [Measure.lintegral_compProd mf]
  have hInner : (fun x ↦ ∫⁻ y, f (x,y) ∂K x) =ᵐ[μ]
      fun x ↦ ∫⁻ y, T (x,y)*f (x,y) ∂ν := by
    filter_upwards [ae_injective_noncollidingOUStationaryLaw n] with x hx
    rw [show K x = ν.withDensity (fun y ↦ T (x,y)) from
      noncollidingOUKernel_apply_of_injective r x hx]
    exact lintegral_withDensity_eq_lintegral_mul ν
      (mT.comp measurable_prodMk_left) (mf.comp measurable_prodMk_left)
  rw [lintegral_congr_ae hInner]
  change (∫⁻ x, (∫⁻ y, T (x,y)*f (x,y) ∂ν) ∂ν.withDensity q) = _
  have mIn : Measurable (fun x : X ↦ ∫⁻ y, T (x,y)*f (x,y) ∂ν) :=
    (mT.mul mf).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul ν mq mIn]
  refine lintegral_congr fun x ↦ ?_
  change q x*(∫⁻ y, T (x,y)*f (x,y) ∂ν) = _
  have mEntry : Measurable (fun y : X ↦ T (x,y)*f (x,y)) :=
    (mT.mul mf).comp measurable_prodMk_left
  rw [← lintegral_const_mul _ mEntry]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc,show (noncollidingOUStationaryWeight x *
      noncollidingOUTransitionDensity r x y) / Z =
        (noncollidingOUStationaryWeight x/Z)*noncollidingOUTransitionDensity r x y by ring]
  rw [ENNReal.ofReal_mul (div_nonneg (noncollidingOUStationaryWeight_nonneg x)
    (integral_noncollidingOUStationaryWeight_pos n).le)]

/-- The stationary one-step law is invariant under swapping its configurations. -/
theorem noncollidingOUStationary_pair_reversible {n : ℕ} {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    (noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n r).map Prod.swap =
      noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n r := by
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf measurable_swap]
  change (∫⁻ p, (f ∘ Prod.swap) p ∂(noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n r)) = _
  rw [lintegral_noncollidingOUStationary_pair hr hr₁ (mf.comp measurable_swap),
    lintegral_noncollidingOUStationary_pair hr hr₁ mf]
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ volume
  let Z := ∫ x, noncollidingOUStationaryWeight (n := n) x ∂ν
  let D (p : (Fin n → ℝ) × (Fin n → ℝ)) :=
    ENNReal.ofReal ((noncollidingOUStationaryWeight p.1 *
      noncollidingOUTransitionDensity r p.1 p.2)/Z)
  have mD : Measurable D := by
    exact (((continuous_noncollidingOUStationaryWeight n).measurable.comp measurable_fst).mul
      (measurable_noncollidingOUTransitionDensity n r) |>.div_const Z).ennreal_ofReal
  change (∫⁻ x, ∫⁻ y, D (x,y)*f (y,x) ∂ν ∂ν) = ∫⁻ x, ∫⁻ y, D (x,y)*f (x,y) ∂ν ∂ν
  have hD (x y : Fin n → ℝ) : D (x,y) = D (y,x) := by
    unfold D
    rw [noncollidingOUTransitionDensity_detailedBalance hr hr₁ x y]
  calc
    _ = ∫⁻ x, ∫⁻ y, D (y,x)*f (y,x) ∂ν ∂ν := by
      apply lintegral_congr
      intro x
      exact lintegral_congr fun y ↦ congrArg (fun a ↦ a*f (y,x)) (hD x y)
    _ = _ := lintegral_lintegral_swap ((mD.mul mf).comp measurable_swap).aemeasurable

/-- The Gaussian unitary law is invariant under the noncolliding OU kernel. -/
theorem noncollidingOUKernel_comp_stationary {n : ℕ} {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    noncollidingOUKernel n r ∘ₘ noncollidingOUStationaryLaw n = noncollidingOUStationaryLaw n := by
  have := isMarkovKernel_noncollidingOUKernel n hr hr₁
  rw [← Measure.snd_compProd]
  change (noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n r).map Prod.snd = _
  rw [show (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) =
      Prod.fst ∘ Prod.swap from rfl,← Measure.map_map measurable_fst measurable_swap,
      noncollidingOUStationary_pair_reversible hr hr₁]
  exact Measure.fst_compProd _ _

/-- The joint law of a prefix and its next configuration is the
composition-product of the prefix law and its transition kernel. -/
theorem noncollidingOUChain_map_prefix_step (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    (noncollidingOUChain n r).map (fun x ↦ (frestrictLe j x,x (j+1))) =
      ((noncollidingOUChain n r).map (frestrictLe j)) ⊗ₘ noncollidingOUPrefixKernel n r j :=
  (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ Fin n → ℝ) (μ₀ := noncollidingOUStationaryLaw n)
    (κ := noncollidingOUPrefixKernel n r) (a := j)).symm

/-- An evaluation within a prefix is measurable for its prefix sigma algebra. -/
theorem measurable_eval_noncollidingOUPast {n i j : ℕ} (hij : i ≤ j) :
    Measurable[MeasurableSpace.comap
      (frestrictLe (π := fun _ : ℕ ↦ Fin n → ℝ) j) inferInstance]
      (fun x : ℕ → Fin n → ℝ ↦ x i) := by
  let P := frestrictLe (π := fun _ : ℕ ↦ Fin n → ℝ) j
  have hP : Measurable[MeasurableSpace.comap P inferInstance] P := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply ⟨i,Finset.mem_Iic.mpr hij⟩).comp hP

/-- A test on an OU prefix and its next configuration can be integrated
by sampling the one-step kernel from the last configuration of the prefix. -/
theorem lintegral_noncollidingOUChain_prefix_step {n : ℕ} (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ)
    {f : (↥(Finset.Iic j) → Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f (frestrictLe j x,x (j+1)) ∂noncollidingOUChain n r) =
      ∫⁻ x, ∫⁻ y, f (frestrictLe j x,y) ∂noncollidingOUKernel n (r j) (x j)
        ∂noncollidingOUChain n r := by
  let X := Fin n → ℝ
  let κ := noncollidingOUPrefixKernel n r
  have h := (noncollidingOUChain_map_prefix_step n r j).symm
  have hI := congrArg (fun μ ↦ ∫⁻ p, f p ∂μ) h
  rw [Measure.lintegral_compProd mf,
    lintegral_map (f := fun u ↦ ∫⁻ y, f (u,y) ∂κ j u)
      mf.lintegral_kernel_prod_right' (measurable_frestrictLe j),
    lintegral_map mf ((measurable_frestrictLe j).prodMk (measurable_pi_apply (j+1)))] at hI
  exact hI.symm

private theorem noncollidingOUChain_map_eval_zero (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    (noncollidingOUChain n r).map (fun x ↦ x 0) = noncollidingOUStationaryLaw n := by
  let X := Fin n → ℝ
  let e := MeasurableEquiv.funUnique (↥(Finset.Iic (0:ℕ))) X
  have hEq : (fun x : ℕ → X ↦ x 0) = e ∘ frestrictLe 0 := by
    funext x
    change x 0 = x (default : ↥(Finset.Iic (0:ℕ))).val
    exact congrArg x ((Nat.le_zero.mp (Finset.mem_Iic.mp
      (default : ↥(Finset.Iic (0:ℕ))).property)).symm)
  rw [hEq,← Measure.map_map e.measurable (measurable_frestrictLe 0),noncollidingOUChain_eq_traj]
  unfold Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0),Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self,Measure.id_comp]
  change ((noncollidingOUStationaryLaw n).map e.symm).map e = _
  rw [Measure.map_map e.measurable e.symm.measurable,e.self_comp_symm,Measure.map_id]

/-- The actual OU chain has the stationary Gaussian unitary law at every
integer time, even with changing correlations between steps. -/
theorem noncollidingOUChain_map_eval (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    (noncollidingOUChain n r).map (fun x ↦ x j) = noncollidingOUStationaryLaw n := by
  induction j with
  | zero => exact noncollidingOUChain_map_eval_zero n r
  | succ j ih =>
    apply Measure.ext_of_lintegral
    intro f mf
    rw [lintegral_map mf (measurable_pi_apply (j+1))]
    let G (p : (↥(Finset.Iic j) → Fin n → ℝ) × (Fin n → ℝ)) := f p.2
    have h := lintegral_noncollidingOUChain_prefix_step r j (f := G) (mf.comp measurable_snd)
    change (∫⁻ x, f (x (j+1)) ∂noncollidingOUChain n r) = _ at h
    rw [h]
    let H (x : Fin n → ℝ) := ∫⁻ y, f y ∂noncollidingOUKernel n (r j) x
    have mH : Measurable H := mf.lintegral_kernel
    change (∫⁻ x, H (x j) ∂noncollidingOUChain n r) = _
    rw [← lintegral_map mH (measurable_pi_apply j),ih]
    have := isMarkovKernel_noncollidingOUKernel n (r j).property.1 (r j).property.2
    have hB := Measure.lintegral_bind (μ := noncollidingOUKernel n (r j))
      (m := noncollidingOUStationaryLaw n) (noncollidingOUKernel n (r j)).aemeasurable mf.aemeasurable
    change (∫⁻ y, f y ∂(noncollidingOUKernel n (r j) ∘ₘ noncollidingOUStationaryLaw n)) =
        ∫⁻ x, H x ∂noncollidingOUStationaryLaw n at hB
    symm
    rwa [noncollidingOUKernel_comp_stationary (r j).property.1 (r j).property.2] at hB

/-- Each adjacent pair of the actual stationary OU chain has the one-step
law determined by that step's correlation. -/
theorem noncollidingOUChain_map_adjacent_pair (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    (noncollidingOUChain n r).map (fun x ↦ (x j,x (j+1))) =
      noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n (r j) := by
  have := isMarkovKernel_noncollidingOUKernel n (r j).property.1 (r j).property.2
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf ((measurable_pi_apply j).prodMk (measurable_pi_apply (j+1))),
    Measure.lintegral_compProd mf]
  let G (p : (↥(Finset.Iic j) → Fin n → ℝ) × (Fin n → ℝ)) :=
    f (p.1 ⟨j,Finset.mem_Iic.mpr le_rfl⟩,p.2)
  have mG : Measurable G := mf.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  rw [show (∫⁻ x, f (x j,x (j+1)) ∂noncollidingOUChain n r) =
      ∫⁻ x, ∫⁻ y, f (x j,y) ∂noncollidingOUKernel n (r j) (x j) ∂noncollidingOUChain n r from
    lintegral_noncollidingOUChain_prefix_step r j mG]
  let H (x : Fin n → ℝ) := ∫⁻ y, f (x,y) ∂noncollidingOUKernel n (r j) x
  have mH : Measurable H := mf.lintegral_kernel_prod_right'
  change (∫⁻ x, H (x j) ∂noncollidingOUChain n r) = ∫⁻ x, H x ∂noncollidingOUStationaryLaw n
  rw [← lintegral_map mH (measurable_pi_apply j),noncollidingOUChain_map_eval]

/-- Conditional expectation of the next configuration given a finite OU
prefix is computed by the kernel at the last configuration. -/
theorem condExp_noncollidingOUChain_succ {n : ℕ} (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ)
    {f : (Fin n → ℝ) → ℝ} (mf : Measurable f)
    (hf : Integrable (fun x ↦ f (x (j+1))) (noncollidingOUChain n r)) :
    (noncollidingOUChain n r)[fun x ↦ f (x (j+1)) |
        MeasurableSpace.comap (frestrictLe j) inferInstance] =ᵐ[noncollidingOUChain n r]
      fun x ↦ ∫ y, f y ∂noncollidingOUKernel n (r j) (x j) := by
  let μ := noncollidingOUChain n r
  let X := Fin n → ℝ
  let κ := noncollidingOUPrefixKernel n r
  let P : (ℕ → X) → ↥(Finset.Iic j) → X := frestrictLe j
  let Y (x : ℕ → X) := x (j+1)
  have mP : Measurable P := measurable_frestrictLe j
  have mY : Measurable Y := measurable_pi_apply (j+1)
  have h := condExp_ae_eq_integral_condDistrib mP mY.aemeasurable mf.stronglyMeasurable hf
  have hδ := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ ↦ X) (μ₀ := noncollidingOUStationaryLaw n)
    (κ := κ) (a := j)
  change condDistrib Y P μ =ᵐ[μ.map P] κ j at hδ
  have hδ' : (fun x ↦ condDistrib Y P μ (P x)) =ᵐ[μ] fun x ↦ κ j (P x) :=
    hδ.comp_tendsto (Measure.tendsto_ae_map mP.aemeasurable)
  exact h.trans (hδ'.mono fun x hx ↦ congrArg (fun ν : Measure X ↦ ∫ y, f y ∂ν) hx)

end HalfSpaceKPZ.Polymer
