module

public import HalfSpaceKPZ.Polymer.BrownianGridCenteredBridges

/-! # Pinned Brownian knot values and centered interval laws -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

variable {m n : ℕ}

/-- A pinned full-interval bridge is exactly a centered grid segment plus
the affine interpolation of its two sampled knot values. -/
theorem brownianBridgePath_eq_gridCenteredBrownianSegment_add_affine
    (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) (j : Fin m) (T : ℝ≥0)
    (x y : ℝ) (p : C(ℝ≥0,ℝ)) {u : ℝ≥0} (hu : u ≤ τ j.succ-τ j.castSucc) :
    brownianBridgePath T x y p (τ j.castSucc+u) = gridCenteredBrownianSegment τ j p u +
      brownianBridgePath T x y p (τ j.castSucc) + (u:ℝ)/((τ j.succ-τ j.castSucc : ℝ≥0):ℝ) *
        (brownianBridgePath T x y p (τ j.succ)-brownianBridgePath T x y p (τ j.castSucc)) := by
  have hab : τ j.castSucc < τ j.succ := hτ Fin.castSucc_lt_succ
  have hden : (τ j.succ : ℝ)-(τ j.castSucc : ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hab)).ne'
  simp only [brownianBridgePath,gridCenteredBrownianSegment,continuousCenteredBrownianBridge,
    shiftedBrownianPath,ContinuousMap.coe_mk,bridge,centeredBridge,min_eq_left hu,
    add_tsub_cancel_of_le hab.le,NNReal.coe_add,NNReal.coe_sub hab.le]
  field_simp
  ring

/-- Affinely pinning a Brownian path changes its knot vector, while the
same independent centered bridges still describe the intervals. -/
theorem map_brownianBridgeGrid_knots_and_centeredSegments
    (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) {T : ℝ≥0} (hLast : τ (Fin.last m) = T) (x y : ℝ) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦
      ((fun i ↦ brownianBridgePath T x y p (τ i)),(fun j ↦ gridCenteredBrownianSegment τ j p))) =
      (brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ fun i ↦ brownianBridgePath T x y p (τ i))).prod
        (Measure.pi fun j ↦ brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc))) := by
  let K (p : C(ℝ≥0,ℝ)) (i : Fin (m+1)) := p (τ i)
  let C (p : C(ℝ≥0,ℝ)) (j : Fin m) := gridCenteredBrownianSegment τ j p
  let B (v : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
    v i - (τ i:ℝ)/(T:ℝ)*v (Fin.last m) + (x+(τ i:ℝ)/(T:ℝ)*(y-x))
  have mK : Measurable K := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mC : Measurable C := Measurable.of_eval fun _ ↦ measurable_gridCenteredBrownianSegment _ _
  have mB : Measurable B := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).sub ((measurable_pi_apply (Fin.last m)).const_mul _)).add_const _
  have hB : B ∘ K = fun p i ↦ brownianBridgePath T x y p (τ i) := by
    funext p i
    simp [B,K,hLast,brownianBridgePath,bridge,centeredBridge]
  have he : (fun p : C(ℝ≥0,ℝ) ↦
      ((fun i ↦ brownianBridgePath T x y p (τ i)),(fun j ↦ gridCenteredBrownianSegment τ j p))) =
      Prod.map B id ∘ (fun p ↦ (K p,C p)) := by
    funext p
    exact Prod.ext (congrFun hB p).symm rfl
  rw [he]
  rw [← Measure.map_map (mB.prodMap measurable_id) (mK.prodMk mC)]
  rw [show brownianPathLaw.map (fun p ↦ (K p,C p)) = _ from map_brownianGrid_knots_and_centeredSegments τ hτ,
    ← Measure.map_prod_map _ _ mB measurable_id,Measure.map_id,Measure.map_map mB mK,hB]

theorem map_finPi_transpose {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : ι → κ → Measure X) [∀ i j, SigmaFinite (μ i j)] :
    (Measure.pi fun i ↦ Measure.pi (μ i)).map (fun w : ι → κ → X ↦ fun j i ↦ w i j) =
      Measure.pi fun j ↦ Measure.pi fun i ↦ μ i j := by
  let f (w : ι → κ → X) (a : ι × κ) := w a.1 a.2
  let g (w : κ → ι → X) (a : ι × κ) := w a.2 a.1
  let R (v : ι × κ → X) (j : κ) (i : ι) := v (i,j)
  have mf : Measurable f := Measurable.of_eval fun a ↦ (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
  have mg : Measurable g := Measurable.of_eval fun a ↦ (measurable_pi_apply a.1).comp (measurable_pi_apply a.2)
  have mR : Measurable R := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hf : (Measure.pi fun i ↦ Measure.pi (μ i)).map f = Measure.pi fun a : ι × κ ↦ μ a.1 a.2 := by
    symm
    apply Measure.pi_eq
    intro S mS
    rw [Measure.map_apply mf (MeasurableSet.univ_pi mS)]
    have he : f ⁻¹' (univ.pi S) = univ.pi (fun i ↦ univ.pi (fun j ↦ S (i,j))) := by
      ext w
      simp only [mem_preimage,mem_univ_pi,f]
      exact ⟨fun h i j ↦ h (i,j),fun h a ↦ h a.1 a.2⟩
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi,← Finset.prod_product',Finset.univ_product_univ]
  have hg : (Measure.pi fun j ↦ Measure.pi fun i ↦ μ i j).map g = Measure.pi fun a : ι × κ ↦ μ a.1 a.2 := by
    symm
    apply Measure.pi_eq
    intro S mS
    rw [Measure.map_apply mg (MeasurableSet.univ_pi mS)]
    have he : g ⁻¹' (univ.pi S) = univ.pi (fun j ↦ univ.pi (fun i ↦ S (i,j))) := by
      ext w
      simp only [mem_preimage,mem_univ_pi,g]
      exact ⟨fun h j i ↦ h (i,j),fun h a ↦ h a.2 a.1⟩
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Finset.prod_comm,← Finset.prod_product',Finset.univ_product_univ]
  change (Measure.pi fun i ↦ Measure.pi (μ i)).map (R ∘ f) = _
  rw [← Measure.map_map mR mf,hf,← hg,Measure.map_map mR mg]
  exact Measure.map_id

/-- The full vector of pinned knot observations is independent of the centered
interval families. Each interval contains an independent centered bridge per line. -/
theorem map_brownianBridgeFamilyGrid_knots_and_centeredSegments
    (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) {T : ℝ≥0} (hLast : τ (Fin.last m) = T)
    (x y : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦
        ((fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j)),
          (fun j i ↦ gridCenteredBrownianSegment τ j (p i)))) =
      ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
        (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i j ↦ brownianBridgePath T (x i) (y i) (p i) (τ j))).prod
        (Measure.pi fun j ↦ Measure.pi fun _ : Fin n ↦
          brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc))) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let L (i : Fin n) (p : C(ℝ≥0,ℝ)) (j : Fin (m+1)) := brownianBridgePath T (x i) (y i) p (τ j)
  let C (p : C(ℝ≥0,ℝ)) (j : Fin m) := gridCenteredBrownianSegment τ j p
  let ν (j : Fin m) := brownianPathLaw.map (continuousCenteredBrownianBridge (τ j.succ-τ j.castSucc))
  have mL (i : Fin n) : Measurable (L i) := Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).comp (measurable_brownianBridgePath _ _ _)
  have mC : Measurable C := Measurable.of_eval fun _ ↦ measurable_gridCenteredBrownianSegment _ _
  have hν (j : Fin m) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_continuousCenteredBrownianBridge _).aemeasurable).2 inferInstance
  let f (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) := (L i (p i),C (p i))
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Fin (m+1) → ℝ) (Fin m → C(ℝ≥0,ℝ)) (Fin n)
  let trans (w : Fin n → Fin m → C(ℝ≥0,ℝ)) (j : Fin m) (i : Fin n) := w i j
  have mt : Measurable trans := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have mf : Measurable f := Measurable.of_eval fun i ↦ ((mL i).prodMk mC).comp (measurable_pi_apply _)
  have hp (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (L i)) :=
    (Measure.isProbabilityMeasure_map_iff (mL i).aemeasurable).2 inferInstance
  have hf (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (fun p ↦ (L i p,C p))) :=
    (Measure.isProbabilityMeasure_map_iff ((mL i).prodMk mC).aemeasurable).2 inferInstance
  have he := measurePreserving_arrowProdEquivProdArrow (Fin (m+1) → ℝ) (Fin m → C(ℝ≥0,ℝ)) (Fin n)
    (fun i ↦ brownianPathLaw.map (L i)) (fun _ ↦ Measure.pi ν)
  change μ.map (Prod.map id trans ∘ e ∘ f) = _
  rw [← Measure.map_map (measurable_id.prodMap mt) (e.measurable.comp mf),← Measure.map_map e.measurable mf,
    Measure.pi_map_pi (fun i ↦ ((mL i).prodMk mC).aemeasurable)]
  simp_rw [show ∀ i, brownianPathLaw.map (fun p ↦ (L i p,C p)) = _ from
    fun i ↦ map_brownianBridgeGrid_knots_and_centeredSegments τ hτ hLast (x i) (y i)]
  change (Measure.map (Prod.map id trans) ((Measure.pi fun i ↦ (brownianPathLaw.map (L i)).prod
    (Measure.pi ν)).map e)) = _
  rw [he.map_eq,← Measure.map_prod_map _ _ measurable_id mt,Measure.map_id,
    map_finPi_transpose (fun (_ : Fin n) j ↦ ν j),← Measure.pi_map_pi (fun i ↦ (mL i).aemeasurable)]

end HalfSpaceKPZ.Polymer
