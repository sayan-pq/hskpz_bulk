import AggarwalHuang.OrderedMidpointKernel
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Joint Gaussian midpoint densities

The independent midpoint law has the product of the scalar Gaussian
densities. Constant translations act exactly on the Gaussian means and
both hard walls.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

/-- The density of the vector of independent Gaussian midpoints. -/
def midpointDensity {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    (x : Fin n → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (means i) variance (x i)

theorem measurable_midpointDensity {n : ℕ} (means : Fin n → ℝ) (variance : NNReal) :
    Measurable (midpointDensity means variance) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

theorem midpointDensity_nonneg {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    (x : Fin n → ℝ) : 0 ≤ midpointDensity means variance x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) (e : X ≃ᵐ Y) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  congr 1
  funext x
  simp

theorem independentMidpointLaw_eq_withDensity {n : ℕ} (means : Fin n → ℝ)
    {variance : NNReal} (hVar : variance ≠ 0) :
    independentMidpointLaw means variance =
      volume.withDensity (fun x => ENNReal.ofReal (midpointDensity means variance x)) := by
  induction n with
  | zero =>
      have hOne : (fun x => ENNReal.ofReal (midpointDensity means variance x)) =
          (fun _ : Fin 0 → ℝ => 1) := by
        funext x
        simp [midpointDensity]
      rw [hOne, withDensity_const, one_smul]
      change Measure.pi _ = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
      exact congrArg Measure.pi (funext fun i => Fin.elim0 i)
  | succ n ih =>
      let e := bottomMidpointSplit n
      let p (x : Fin (n+1) → ℝ) := ENNReal.ofReal (midpointDensity means variance x)
      let q (x : Fin n → ℝ) := ENNReal.ofReal (midpointDensity (fun i => means i.castSucc) variance x)
      have hp : Measurable p := (measurable_midpointDensity _ _).ennreal_ofReal
      have hq : Measurable q := (measurable_midpointDensity _ _).ennreal_ofReal
      have hVol : (volume : Measure (Fin (n+1) → ℝ)).map e =
          (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) := by
        simpa [e, bottomMidpointSplit, Fin.succAbove_last, Measure.volume_eq_prod] using
          (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).map_eq
      have hFactor : p ∘ e.symm = fun z : ℝ × (Fin n → ℝ) =>
          gaussianPDF (means (Fin.last n)) variance z.1 * q z.2 := by
        funext z
        have hLast : (e.symm z) (Fin.last n) = z.1 :=
          (bottomMidpointSplit_fst (e.symm z)).symm.trans
            (congrArg Prod.fst (e.apply_symm_apply z))
        have hCast (i : Fin n) : (e.symm z) i.castSucc = z.2 i :=
          (bottomMidpointSplit_snd (e.symm z) i).symm.trans
            (congrFun (congrArg Prod.snd (e.apply_symm_apply z)) i)
        simp only [Function.comp_apply, p, q, midpointDensity]
        rw [Fin.prod_univ_castSucc, hLast, ENNReal.ofReal_mul (Finset.prod_nonneg
          fun i _ => gaussianPDFReal_nonneg _ _ _), mul_comm]
        simp only [hCast, gaussianPDF_def]
      have hEq : (independentMidpointLaw means variance).map e =
          (volume.withDensity p).map e := by
        rw [map_bottomMidpointSplit_independentMidpointLaw, ih, gaussianReal_of_var_ne_zero _ hVar,
          map_withDensity_equiv volume _ hp e, hVol, hFactor,
          prod_withDensity (measurable_gaussianPDF _ _) hq]
      have hInv := congrArg (Measure.map e.symm) hEq
      rw [Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable] at hInv
      have hId : e.symm ∘ e = id := funext e.symm_apply_apply
      rwa [hId, Measure.map_id, Measure.map_id] at hInv

/-- Simultaneously translate all means and coordinates of an independent
Gaussian vector. -/
theorem independentMidpointLaw_map_add_const {n : ℕ} (means : Fin n → ℝ)
    (variance : NNReal) (d : ℝ) :
    (independentMidpointLaw means variance).map (fun x i => x i + d) =
      independentMidpointLaw (fun i => means i + d) variance := by
  unfold independentMidpointLaw
  haveI (i : Fin n) : SigmaFinite ((gaussianReal (means i) variance).map (fun x => x + d)) := by
    rw [gaussianReal_map_add_const]
    infer_instance
  have hMeas : Measurable (fun x : ℝ => x + d) := measurable_id.add_const d
  rw [Measure.pi_map_pi (fun i => hMeas.aemeasurable (μ := gaussianReal (means i) variance))]
  simp_rw [gaussianReal_map_add_const]

theorem orderedMidpointLaw_map_add_const {n : ℕ} (means : Fin n → ℝ)
    (variance : NNReal) (lower upper d : ℝ) :
    (orderedMidpointLaw means variance lower upper).map (fun x i => x i + d) =
      orderedMidpointLaw (fun i => means i + d) variance (lower + d) (upper + d) := by
  have hm : Measurable (fun (x : Fin n → ℝ) (i : Fin n) => x i + d) :=
    Measurable.of_eval fun i =>
      (show Measurable (fun x : Fin n → ℝ => x i) from measurable_pi_apply i).add_const d
  have hRegion : (fun (x : Fin n → ℝ) (i : Fin n) => x i + d) ⁻¹'
      orderedMidpointRegion (lower + d) (upper + d) = orderedMidpointRegion lower upper := by
    ext x
    simp only [mem_preimage, orderedMidpointRegion, mem_setOf_eq, StrictAnti,
      add_lt_add_iff_right]
  unfold orderedMidpointLaw
  rw [← independentMidpointLaw_map_add_const]
  ext s hs
  rw [Measure.map_apply hm hs, cond_apply' (hm hs), cond_apply' hs,
    Measure.map_apply hm (measurableSet_orderedMidpointRegion _ _),
    Measure.map_apply hm ((measurableSet_orderedMidpointRegion _ _).inter hs),
    preimage_inter, hRegion]

end

end AggarwalHuang
