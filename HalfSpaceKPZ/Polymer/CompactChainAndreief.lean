module

public import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Iterated Andréief integration on compact cuts -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The labelled paths whose whole configuration at time `j` lies in the cut `S j`. -/
@[expose] def configurationPathCut {n k : ℕ} (S : ℕ → Set ℝ) : Set (Fin (k+1) → Fin n → ℝ) :=
  Set.pi univ (fun j ↦ Set.pi univ (fun _ ↦ S j.val))

theorem isCompact_configurationPathCut {n k : ℕ} {S : ℕ → Set ℝ} (hS : ∀ j, IsCompact (S j)) :
    IsCompact (configurationPathCut (n := n) (k := k) S) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hS _

theorem volume_restrict_configurationPathCut {n k : ℕ} (S : ℕ → Set ℝ) :
    (volume : Measure (Fin (k+1) → Fin n → ℝ)).restrict (configurationPathCut S) =
      Measure.pi (fun j : Fin (k+1) ↦ Measure.pi (fun _ : Fin n ↦ volume.restrict (S j.val))) := by
  rw [configurationPathCut, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  congr 1
  funext j
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]

/-- Product of the endpoint determinants and the propagators between successive labelled configurations. -/
@[expose] def chainDeterminantProduct {n k : ℕ}
    (F G : Fin n → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ) (x : Fin (k+1) → Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j ↦ F i (x 0 j)).det *
    (∏ l : Fin k, (Matrix.of fun i j ↦ K l.val (x l.castSucc i) (x l.succ j)).det) *
      (Matrix.of fun i j ↦ G i (x (Fin.last k) j)).det

theorem continuous_chainDeterminantProduct {n k : ℕ}
    (F G : Fin n → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hK : ∀ j, Continuous (Function.uncurry (K j))) :
    Continuous (chainDeterminantProduct (k := k) F G K) := by
  have hFirst : Continuous (fun x : Fin (k+1) → Fin n → ℝ ↦
      (Matrix.of fun i j ↦ F i (x 0 j)).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hF i).comp ((continuous_apply j).comp (continuous_apply 0))
  have hLast : Continuous (fun x : Fin (k+1) → Fin n → ℝ ↦
      (Matrix.of fun i j ↦ G i (x (Fin.last k) j)).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hG i).comp ((continuous_apply j).comp (continuous_apply _))
  have hMiddle (l : Fin k) : Continuous (fun x : Fin (k+1) → Fin n → ℝ ↦
      (Matrix.of fun i j ↦ K l.val (x l.castSucc i) (x l.succ j)).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hargs : Continuous (fun x : Fin (k+1) → Fin n → ℝ ↦ (x l.castSucc i, x l.succ j)) := by
      fun_prop
    exact (hK l.val).comp hargs
  exact (hFirst.mul (continuous_finsetProd _ fun i _ ↦ hMiddle i)).mul hLast

/-- The scalar integral is propagated backwards through the compact cuts
before the last pairing with the initial modes. -/
@[expose] def compactChainPairing {n : ℕ} (S : ℕ → Set ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (F : Fin n → ℝ → ℝ) : ℕ → (Fin n → ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, G => Matrix.of fun i j ↦ ∫ z in S 0, G i z * F j z
  | k+1, G => compactChainPairing S K F k
      (fun i x ↦ ∫ y in S (k+1), G i y * K k x y)

private theorem continuous_integral_compact {S : Set ℝ} (hS : IsCompact S)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ ∫ y in S, f x y) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (x := x) (r := (1:ℝ))).prod hS).exists_bound_of_continuousOn hf.continuousOn
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hS.measure_lt_top⟩
  have hy (x : ℝ) : Continuous (f x) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hx (y : ℝ) : Continuous (fun z ↦ f z y) :=
    hf.comp (continuous_id.prodMk continuous_const)
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun z ↦ (hy z).aestronglyMeasurable) ?_ (integrable_const C)
    (Eventually.of_forall fun y ↦ (hx y).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x one_pos] with z hz
  exact (ae_restrict_mem hS.measurableSet).mono fun y hy' ↦ hC (z,y) ⟨Metric.ball_subset_closedBall hz,hy'⟩

private theorem integral_pi_snoc {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Fin (k+2) → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : (Fin (k+2) → X) → ℝ) (hf : Integrable f (Measure.pi μ)) :
    (∫ x, ∫ y, f (Fin.snoc (α := fun _ ↦ X) x y) ∂μ (Fin.last (k+1))
      ∂Measure.pi (fun i : Fin (k+1) ↦ μ i.castSucc)) = ∫ z, f z ∂Measure.pi μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ X) (Fin.last (k+1))
  have hMP : MeasurePreserving e (Measure.pi μ)
      ((μ (Fin.last (k+1))).prod (Measure.pi fun i : Fin (k+1) ↦ μ i.castSucc)) := by
    simpa [e] using measurePreserving_piFinSuccAbove μ (Fin.last (k+1))
  have he (x : Fin (k+1) → X) (y : X) : e.symm (y,x) = Fin.snoc (α := fun _ ↦ X) x y := by
    change (Fin.insertNth (α := fun _ ↦ X) (Fin.last (k+1)) y x) = _
    rw [Fin.insertNth_last]
    rfl
  have hi : Integrable (fun a ↦ f (e.symm a))
      ((μ (Fin.last (k+1))).prod (Measure.pi fun i : Fin (k+1) ↦ μ i.castSucc)) :=
    ((hMP.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  rw [← (hMP.symm e).integral_comp e.symm.measurableEmbedding f, integral_prod_symm _ hi]
  simp_rw [he]

private theorem chainDeterminantProduct_snoc {n k : ℕ}
    (F G : Fin n → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (x : Fin (k+1) → Fin n → ℝ) (y : Fin n → ℝ) :
    chainDeterminantProduct F G K (Fin.snoc x y) =
      ((Matrix.of fun i j ↦ F i (x 0 j)).det *
        (∏ l : Fin k, (Matrix.of fun i j ↦ K l.val (x l.castSucc i) (x l.succ j)).det)) *
      ((Matrix.of fun i j ↦ K k (x (Fin.last k) i) (y j)).det *
        (Matrix.of fun i j ↦ G i (y j)).det) := by
  unfold chainDeterminantProduct
  rw [Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_zero (n := k+1), Fin.snoc_castSucc, Fin.val_castSucc,
    ← Fin.castSucc_succ, Fin.val_last, Fin.succ_last, Fin.snoc_last, mul_assoc]

/-- Iterated Andréief reduces the compact-cut integral of the determinant
chain to one determinant of scalar propagator integrals. -/
theorem integral_chainDeterminantProduct_compact {n : ℕ} (k : ℕ)
    (S : ℕ → Set ℝ) (hS : ∀ j, IsCompact (S j))
    (F G : Fin n → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hK : ∀ j, Continuous (Function.uncurry (K j))) :
    (∫ x in configurationPathCut (n := n) (k := k) S, chainDeterminantProduct F G K x) =
      (n.factorial : ℝ)^(k+1) * (compactChainPairing S K F k G).det := by
  simp_rw [volume_restrict_configurationPathCut]
  induction k generalizing G with
  | zero =>
    let X := Fin n → ℝ
    let ρ : Measure X := Measure.pi fun _ ↦ volume.restrict (S 0)
    let _ : Unique (Fin (0+1)) := (inferInstance : Unique (Fin 1))
    let e := MeasurableEquiv.funUnique (Fin (0+1)) X
    have hp : MeasurePreserving e (Measure.pi (fun _ : Fin (0+1) ↦ ρ)) ρ :=
      measurePreserving_piUnique _
    have hIdx (i : Fin (0+1)) : i.val = 0 := by omega
    simp only [hIdx]
    change (∫ x, chainDeterminantProduct F G K x ∂Measure.pi (fun _ : Fin (0+1) ↦ ρ)) = _
    rw [← (hp.symm e).integral_comp e.symm.measurableEmbedding]
    simpa [chainDeterminantProduct, compactChainPairing, Fintype.card_fin, e, ρ] using
      integral_det_mul_det_pi (volume.restrict (S 0)) F G fun i j ↦
        ((hF i).mul (hG j)).continuousOn.integrableOn_compact (hS 0)
  | succ k ih =>
    have hI : Integrable (chainDeterminantProduct (k := k+1) F G K)
        (Measure.pi (fun j : Fin (k+2) ↦ Measure.pi (fun _ : Fin n ↦ volume.restrict (S j.val)))) := by
      rw [← volume_restrict_configurationPathCut]
      exact (continuous_chainDeterminantProduct F G K hF hG hK).continuousOn.integrableOn_compact
        (isCompact_configurationPathCut hS)
    rw [← integral_pi_snoc (fun j ↦ Measure.pi (fun _ : Fin n ↦ volume.restrict (S j.val))) _ hI]
    let G' (i : Fin n) (x : ℝ) := ∫ y in S (k+1), G i y * K k x y
    have hG' (i : Fin n) : Continuous (G' i) := by
      exact continuous_integral_compact (hS _) ((hG i).comp continuous_snd |>.mul (hK k))
    have hStep (x : Fin (k+1) → Fin n → ℝ) :
        (∫ y, chainDeterminantProduct F G K (Fin.snoc x y)
          ∂Measure.pi (fun _ : Fin n ↦ volume.restrict (S (k+1)))) =
          (n.factorial : ℝ) * chainDeterminantProduct F G' K x := by
      simp_rw [chainDeterminantProduct_snoc, integral_const_mul]
      have hp (i j : Fin n) : Integrable (fun y ↦ K k (x (Fin.last k) i) y * G j y)
          (volume.restrict (S (k+1))) :=
        (((hK k).comp (continuous_const.prodMk continuous_id)).mul (hG j)).continuousOn.integrableOn_compact (hS _)
      rw [integral_det_mul_det_pi _ _ _ hp]
      simp only [chainDeterminantProduct, G', Fintype.card_fin]
      ring
    simp_rw [Fin.val_castSucc, Fin.val_last, hStep, integral_const_mul, ih G' hG', compactChainPairing]
    ring

end HalfSpaceKPZ.Polymer
