module

public import HalfSpaceKPZ.Polymer.AiryExtendedHeatKernel
public import HalfSpaceKPZ.Polymer.AiryTracyWidom
public import HalfSpaceKPZ.Polymer.FredholmRowEnvelope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The extended Airy Fredholm series on finitely many upper rays -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Counting measure over a finite list of time labels, with each
spatial coordinate restricted to its designated upper ray. -/
@[expose] def extendedAiryGapRegion {k : ℕ} (b : Fin k → ℝ) : Measure (Fin k × ℝ) :=
  ((Measure.count : Measure (Fin k)).prod (volume : Measure ℝ)).restrict {p | b p.1 < p.2}

/-- The candidate multitime gap function from the extended Airy kernel. -/
@[expose] def extendedAiryGapFunction {k : ℕ} (t b : Fin k → ℝ) : ℝ :=
  gramFredholmDet (extendedAiryGapRegion b) (fun p q => extendedAiryKernel (t p.1) p.2 (t q.1) q.2)

private theorem exists_extendedAiry_commonContour {k : ℕ} (t : Fin k → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i j, t i < t j → 2*a < t j-t i := by
  classical
  let c (p : Fin k × Fin k) := if t p.1 < t p.2 then (t p.2-t p.1)/4 else 1
  let I := insert (1:ℝ) (Finset.univ.image c)
  have hI : I.Nonempty := Finset.insert_nonempty _ _
  let a := I.min' hI
  have haI : a ∈ I := Finset.min'_mem _ _
  refine ⟨a,?_,fun i j hij => ?_⟩
  · rcases Finset.mem_insert.mp haI with h | h
    · rw [h]; norm_num
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
      rw [← hp]
      by_cases h : t p.1 < t p.2 <;> simp [c,h,sub_pos]
  · have hs : a ≤ c (i,j) := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp only [c,hij,ite_true] at hs
    linarith

/-- The extended Airy kernel with finitely many labelled times is jointly measurable. -/
theorem measurable_extendedAiryKernel_at_labels {k : ℕ} (t : Fin k → ℝ) :
    Measurable (fun q : (Fin k × ℝ) × (Fin k × ℝ) =>
      extendedAiryKernel (t q.1.1) q.1.2 (t q.2.1) q.2.2) := by
  have mt : Measurable t := measurable_of_countable t
  exact measurable_extendedAiryKernel.comp
    (((mt.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      ((mt.comp measurable_snd.fst).prodMk measurable_snd.snd))

/-- On a finite union of upper rays, the extended Airy kernel has a
common integrable row envelope. -/
theorem exists_extendedAiryKernel_rowEnvelope {k : ℕ} (t b : Fin k → ℝ) :
    ∃ g : Fin k × ℝ → ℝ, Integrable g (extendedAiryGapRegion b) ∧ (∀ p, 0 ≤ g p) ∧
      ∀ p q : Fin k × ℝ, b q.1 < q.2 →
        ‖extendedAiryKernel (t p.1) p.2 (t q.1) q.2‖ ≤ g p := by
  let μ₀ := (Measure.count : Measure (Fin k)).prod (volume : Measure ℝ)
  let U : Set (Fin k × ℝ) := {p | b p.1 < p.2}
  let μ := extendedAiryGapRegion b
  obtain ⟨a,ha,hGap⟩ := exists_extendedAiry_commonContour t
  obtain ⟨C,hC,hE⟩ := exists_abs_extendedAiryKernel_le_exp ha
  let v (p : Fin k × Fin k) := |t p.2-t p.1-2*a|⁻¹
  obtain ⟨V,hV⟩ := Finite.bddAbove_range v
  obtain ⟨L,hL⟩ := Finite.bddBelow_range b
  let A := C*max V 0*Real.exp (-a*L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let g (p : Fin k × ℝ) := A*Real.exp (-a*p.2)
  have hg (p : Fin k × ℝ) : 0 ≤ g p := by dsimp [g]; positivity
  have hIp : Integrable (fun z : ℝ => A*Real.exp (-a*z)) (volume.restrict (Ioi L)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) L).const_mul A
  have hIg' : Integrable g ((Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi L))) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hIp).comp_snd (Measure.count : Measure (Fin k)))
  have hμ : μ ≤ (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi L)) := by
    have hin : U ⊆ (univ : Set (Fin k)) ×ˢ Ioi L :=
      fun p hp => ⟨mem_univ _,(hL (mem_range_self p.1)).trans_lt hp⟩
    calc
      μ ≤ μ₀.restrict (univ ×ˢ Ioi L) := Measure.restrict_mono hin le_rfl
      _ = _ := by dsimp [μ₀]; rw [← Measure.prod_restrict,Measure.restrict_univ]
  refine ⟨g,hIg'.mono_measure hμ,hg,fun p q hq => ?_⟩
  have hqL : L ≤ q.2 := (hL (mem_range_self q.1)).trans hq.le
  have hv : v (p.1,q.1) ≤ max V 0 := (hV (mem_range_self _)).trans (le_max_left _ _)
  have he : Real.exp (-a*q.2) ≤ Real.exp (-a*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hqL (neg_nonpos.mpr ha.le))
  rw [Real.norm_eq_abs]
  refine (hE (t p.1) (t q.1) (hGap p.1 q.1) p.2 q.2).trans ?_
  rw [show -a*(p.2+q.2) = -a*p.2 + -a*q.2 by ring, Real.exp_add,div_eq_mul_inv]
  change C*(Real.exp (-a*p.2)*Real.exp (-a*q.2))*v (p.1,q.1) ≤ g p
  have hce := mul_le_mul_of_nonneg_left (mul_le_mul he hv (by positivity) (by positivity))
    (show 0 ≤ C*Real.exp (-a*p.2) by positivity)
  calc
    _ = C*Real.exp (-a*p.2)*(Real.exp (-a*q.2)*v (p.1,q.1)) := by ring
    _ ≤ _ := hce
    _ = g p := by dsimp only [g,A]; ring

/-- The Fredholm series at any finite set of time labels and real
thresholds is absolutely convergent. The off-diagonal blocks use the
signed, nonsymmetric extended Airy kernel. -/
theorem summable_norm_extendedAiryFredholmTerm {k : ℕ} (t b : Fin k → ℝ) :
    Summable (fun n => ‖fredholmTerm (extendedAiryGapRegion b)
      (fun p q => extendedAiryKernel (t p.1) p.2 (t q.1) q.2) n‖) := by
  have : SigmaFinite (extendedAiryGapRegion b) := by dsimp [extendedAiryGapRegion]; infer_instance
  have hU : MeasurableSet {p : Fin k × ℝ | b p.1 < p.2} :=
    measurableSet_lt ((measurable_of_countable b).comp measurable_fst) measurable_snd
  obtain ⟨g,hi,hg,hK⟩ := exists_extendedAiryKernel_rowEnvelope t b
  exact summable_norm_fredholmTerm_of_rowEnvelope (extendedAiryGapRegion b) _
    (measurable_extendedAiryKernel_at_labels t) hi hg (ae_restrict_mem hU) (fun p _ q hq => hK p q hq)

private def singleAiryLabel : ℝ ≃ᵐ Fin 1 × ℝ where
  toFun x := (0,x)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _p := Prod.ext (Subsingleton.elim _ _) rfl
  measurable_toFun := measurable_const.prodMk measurable_id
  measurable_invFun := measurable_snd

private theorem measurePreserving_singleAiryLabel (b : ℝ) :
    MeasurePreserving singleAiryLabel (volume.restrict (Ioi b)) (extendedAiryGapRegion (fun _ => b)) := by
  refine ⟨singleAiryLabel.measurable,?_⟩
  change (volume.restrict (Ioi b)).map (Prod.mk (0:Fin 1)) =
    ((Measure.count : Measure (Fin 1)).prod volume).restrict (Prod.snd ⁻¹' Ioi b)
  rw [Subsingleton.count_eq_dirac (0:Fin 1),Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left (measurableSet_Ioi.preimage measurable_snd)]
  rfl

/-- The one-label value of the extended Fredholm series has the exact
GUE Tracy–Widom CDF normalization. -/
theorem extendedAiryGapFunction_one_eq_cdf (t b : ℝ) :
    extendedAiryGapFunction (fun _ : Fin 1 => t) (fun _ => b) = cdf gueTracyWidomMeasure b := by
  rw [cdf_gueTracyWidomMeasure,extendedAiryGapFunction,airyFredholmFunction]
  apply tsum_congr
  intro n
  unfold fredholmTerm
  congr 1
  let e := MeasurableEquiv.piCongrRight (fun _ : Fin n => singleAiryLabel)
  have hs : ∀ _ : Fin n, SigmaFinite (extendedAiryGapRegion (fun _ : Fin 1 => b)) := fun _ => by
    dsimp [extendedAiryGapRegion]
    infer_instance
  have hE : MeasurePreserving e (Measure.pi fun _ : Fin n => volume.restrict (Ioi b))
      (Measure.pi fun _ : Fin n => extendedAiryGapRegion (fun _ => b)) :=
    measurePreserving_pi _ _ (hν := hs) (fun _ => measurePreserving_singleAiryLabel b)
  rw [← hE.integral_comp' (fun x => (Matrix.of fun i j =>
    extendedAiryKernel t (x i).2 t (x j).2).det)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (Matrix.of fun i j => extendedAiryKernel t (x i) t (x j)).det =
      (Matrix.of fun i j => airyKernel (x i) (x j)).det
    simp only [extendedAiryKernel_eq_airyKernel]

end HalfSpaceKPZ.Polymer
