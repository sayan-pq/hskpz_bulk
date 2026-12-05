module

public import HalfSpaceKPZ.Polymer.CompactChainLabelled

/-! # Andréief on compactly supported finite observation measures -/

noncomputable section
public section

open Finset Filter MeasureTheory Set Matrix
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The compact-chain pairing with arbitrary finite spatial observation
measures, allowing measurable retention weights at each time. -/
@[expose] def finiteMeasureChainPairing {n : ℕ} (μ : ℕ → Measure ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (F : Fin n → ℝ → ℝ) : ℕ → (Fin n → ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, G => Matrix.of fun i j ↦ ∫ z, G i z*F j z ∂μ 0
  | k+1, G => finiteMeasureChainPairing μ K F k (fun i x ↦ ∫ y, G i y*K k x y ∂μ (k+1))

/-- A continuous observable is integrable for a finite measure supported on a compact set. -/
theorem integrable_of_continuous_ae_compact {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {C : Set X} (hC : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C)
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const M).mono' hf.aestronglyMeasurable (hμ.mono hM)

private theorem continuous_integral_of_ae_compact {C : Set ℝ} (hC : IsCompact C)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ C)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ ∫ y, f x y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (x := x) (r := (1:ℝ))).prod hC).exists_bound_of_continuousOn
    hf.continuousOn
  have hy (x : ℝ) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hx (y : ℝ) : Continuous (fun z ↦ f z y) := hf.comp (continuous_id.prodMk continuous_const)
  refine continuousAt_of_dominated (bound := fun _ ↦ M)
    (Filter.Eventually.of_forall fun z ↦ (hy z).aestronglyMeasurable) ?_ (integrable_const M)
    (Filter.Eventually.of_forall fun y ↦ (hx y).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x one_pos] with z hz
  exact hμ.mono fun y hy' ↦ hM (z,y) ⟨Metric.ball_subset_closedBall hz,hy'⟩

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

/-- Product observation measures are concentrated on the corresponding compact path window. -/
theorem ae_mem_configurationPathCut_of_ae_compact {n k : ℕ}
    (μ : ℕ → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    {C : Set ℝ} (hμ : ∀ j, ∀ᵐ x ∂μ j, x ∈ C) :
    ∀ᵐ x ∂(Measure.pi (fun j : Fin (k+1) ↦ Measure.pi (fun _ : Fin n ↦ μ j.val))),
      x ∈ configurationPathCut (n := n) (k := k) (fun _ ↦ C) := by
  let ζ (j : Fin (k+1)) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μ j.val)
  have hInner (j : Fin (k+1)) : ∀ᵐ xs ∂ζ j, ∀ i : Fin n, xs i ∈ C := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ j.val) (i := i)).eventually (hμ j.val)
  have hOuter : ∀ᵐ x ∂Measure.pi ζ, ∀ j i, x j i ∈ C :=
    ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (μ := ζ) (i := j)).eventually (hInner j)
  exact hOuter.mono fun x hx ↦ by simpa [configurationPathCut] using hx

/-- Iterated Andréief applies to arbitrary finite spatial measures on
a common compact window. In particular each spatial measure can be
the base volume multiplied by a measurable retention weight. -/
theorem integral_chainDeterminantProduct_compact_measures {n : ℕ} (k : ℕ)
    (μ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {C : Set ℝ} (hC : IsCompact C) (hμ : ∀ j, ∀ᵐ x ∂μ j, x ∈ C)
    (F G : Fin n → ℝ → ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hK : ∀ j, Continuous (Function.uncurry (K j))) :
    (∫ x, chainDeterminantProduct (n := n) (k := k) F G K x
      ∂Measure.pi (fun j : Fin (k+1) ↦ Measure.pi (fun _ : Fin n ↦ μ j.val))) =
      (n.factorial : ℝ)^(k+1)*(finiteMeasureChainPairing μ K F k G).det := by
  induction k generalizing G with
  | zero =>
    let X := Fin n → ℝ
    let ρ : Measure X := Measure.pi fun _ ↦ μ 0
    let _ : Unique (Fin (0+1)) := (inferInstance : Unique (Fin 1))
    let e := MeasurableEquiv.funUnique (Fin (0+1)) X
    have hp : MeasurePreserving e (Measure.pi (fun _ : Fin (0+1) ↦ ρ)) ρ :=
      measurePreserving_piUnique _
    have hIdx (i : Fin (0+1)) : i.val = 0 := by omega
    simp only [hIdx]
    change (∫ x, chainDeterminantProduct F G K x ∂Measure.pi (fun _ : Fin (0+1) ↦ ρ)) = _
    rw [← (hp.symm e).integral_comp e.symm.measurableEmbedding]
    simpa [chainDeterminantProduct,finiteMeasureChainPairing,Fintype.card_fin,e,ρ] using
      integral_det_mul_det_pi (μ 0) F G fun i j ↦
        integrable_of_continuous_ae_compact hC (hμ 0) ((hF i).mul (hG j))
  | succ k ih =>
    let ρ : Measure (Fin (k+2) → Fin n → ℝ) :=
      Measure.pi (fun j : Fin (k+2) ↦ Measure.pi (fun _ : Fin n ↦ μ j.val))
    have hρ' : ∀ᵐ x ∂ρ, x ∈ configurationPathCut (n := n) (k := k+1) (fun _ ↦ C) :=
      ae_mem_configurationPathCut_of_ae_compact μ hμ
    have hI : Integrable (chainDeterminantProduct (k := k+1) F G K) ρ :=
      integrable_of_continuous_ae_compact (isCompact_configurationPathCut (fun _ ↦ hC)) hρ'
        (continuous_chainDeterminantProduct F G K hF hG hK)
    rw [← integral_pi_snoc (fun j ↦ Measure.pi (fun _ : Fin n ↦ μ j.val)) _ hI]
    let G' (i : Fin n) (x : ℝ) := ∫ y, G i y*K k x y ∂μ (k+1)
    have hG' (i : Fin n) : Continuous (G' i) :=
      continuous_integral_of_ae_compact hC (hμ _) (((hG i).comp continuous_snd).mul (hK k))
    have hStep (x : Fin (k+1) → Fin n → ℝ) :
        (∫ y, chainDeterminantProduct F G K (Fin.snoc x y)
          ∂Measure.pi (fun _ : Fin n ↦ μ (k+1))) =
          (n.factorial : ℝ)*chainDeterminantProduct F G' K x := by
      simp_rw [chainDeterminantProduct_snoc,integral_const_mul]
      have hp (i j : Fin n) : Integrable (fun y ↦ K k (x (Fin.last k) i) y*G j y) (μ (k+1)) :=
        integrable_of_continuous_ae_compact hC (hμ _)
          (((hK k).comp (continuous_const.prodMk continuous_id)).mul (hG j))
      rw [integral_det_mul_det_pi _ _ _ hp]
      simp only [chainDeterminantProduct,G',Fintype.card_fin]
      ring
    simp_rw [Fin.val_castSucc,Fin.val_last,hStep,integral_const_mul,ih G' hG',finiteMeasureChainPairing]
    ring

end HalfSpaceKPZ.Polymer
