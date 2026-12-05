module

public import HalfSpaceKPZ.Polymer.KPZHardGibbsPairIdentification
public import HalfSpaceKPZ.Polymer.KPZParabolicExteriorPartner
public import HalfSpaceKPZ.Probability.BrownianHardBridgeContinuity
public import HalfSpaceKPZ.Probability.ResamplingExteriorMark
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Each copy retains hard Gibbs resampling in a weak limit of distant pairs -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- A weak limit of increasingly distant pairs permits the other copy to
be included in the exterior for any deterministic redraw in the first copy. -/
theorem map_eq_compProd_of_kpzHardGibbs_shifted_pair_limit
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hGibbs : IsKPZHardGibbsLaw μ.toMeasure)
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop ∨ Tendsto d atTop atBot)
    {π : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))}
    (hπ : Tendsto (fun n ↦ μ.map (fun f ↦ (f,kpzRankedParabolicShift (d n) f))) atTop (𝓝 π))
    (hπF : π.toMeasure.map Prod.fst = μ.toMeasure)
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let E := oySpatialTopBlockExterior m a T
    let J := oySpatialTopBlockWindow m a T
    π.toMeasure.map (fun p ↦ ((E p.1,p.2),J p.1)) =
      (π.toMeasure.map (fun p ↦ (E p.1,p.2))).compProd ((kpzHardKernel m a hT).comap Prod.fst measurable_fst) := by
  intro E J
  obtain ⟨U,hU,hId⟩ := exists_kpzExteriorPartner_clocks a T hd
  let Z (n : ℕ) (f : Paths) := (f,kpzRankedParabolicShift (d n) f)
  let C (n : ℕ) (p : Paths × Paths) := (p.1,kpzRankedReclock (U n) p.2)
  let D (n : ℕ) := (μ.map (Z n)).map (C n)
  have mZ n : Measurable (Z n) := measurable_id.prodMk (measurable_kpzRankedParabolicShift (d n))
  have mC n : Measurable (C n) := measurable_fst.prodMk
    ((continuous_kpzRankedReclock (U n)).measurable.comp measurable_snd)
  have hD : Tendsto D atTop (𝓝 π) := by
    have h := tendsto_probabilityMeasure_map_of_ae_varying_continuous hπ C id mC measurable_id ?_
    · have he : π.map id = π := ProbabilityMeasure.toMeasure_injective (by rw [ProbabilityMeasure.toMeasure_map, Measure.map_id])
      exact he ▸ h
    · apply ae_of_all
      intro p
      have hProj : Tendsto (fun q : ℕ × (Paths × Paths) ↦ q.2) (atTop ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
      have hS : Tendsto (fun q : ℕ × (Paths × Paths) ↦ q.2.2) (atTop ×ˢ 𝓝 p) (𝓝 p.2) :=
        continuous_snd.continuousAt.tendsto.comp hProj
      have hFirst : Tendsto (fun q : ℕ × (Paths × Paths) ↦ q.2.1) (atTop ×ˢ 𝓝 p) (𝓝 p.1) :=
        continuous_fst.continuousAt.tendsto.comp hProj
      exact hFirst.prodMk_nhds (tendsto_kpzRankedReclock_of_eventually_eqOn hS
        (fun K hK ↦ tendsto_fst.eventually (hId K hK)))
  let K := kpzHardKernel m a hT
  let A (p : Paths × Paths) := (E p.1,p.2)
  let I (p : Paths × Paths) := J p.1
  let K' : Kernel (OYSpatialTopBlockExterior m a T × Paths) (Fin (m+1) → C(Iic T,ℝ)) :=
    K.comap (Prod.fst : OYSpatialTopBlockExterior m a T × Paths → OYSpatialTopBlockExterior m a T) measurable_fst
  have cE : Continuous E := by
    unfold E oySpatialTopBlockExterior
    apply Continuous.prodMk
    · exact continuous_pi fun i ↦
        ((ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).comp
          (continuous_apply (m+1+i))).prodMk
        ((ContinuousMap.continuous_precomp (⟨fun s : Iic T ↦ a+(s.val:ℝ),by fun_prop⟩ : C(Iic T,ℝ))).comp
          (continuous_apply (m+1+i)))
    · exact continuous_pi fun i ↦ (ContinuousMap.continuous_precomp
        ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply i.val)
  have cJ : Continuous J := continuous_oySpatialTopBlockWindow m a T
  have cA : Continuous A := (cE.comp continuous_fst).prodMk continuous_snd
  have cI : Continuous I := cJ.comp continuous_fst
  have hKernel : ∀ᵐ p ∂π.toMeasure,
      Tendsto (fun q : ℕ × (Paths × Paths) ↦ (K' (A q.2)).toProbabilityMeasure)
        (atTop ×ˢ 𝓝 p) (𝓝 (K' (A p)).toProbabilityMeasure) := by
    let P (f : Paths) := oySpatialPrefixParameters m 0 a T (prefixProductProjection 1 (E f))
    have cP : Continuous P := (continuous_oySpatialPrefixParameters m 0 a T).comp
      (continuous_oySpatialTopBlockPrefixExterior m 0 a T)
    have hK (p : Paths × Paths) : (K' (A p)).toProbabilityMeasure =
        brownianHardNearestLowerCompactProbability m (√2) hT (P p.1) := by
      apply ProbabilityMeasure.toMeasure_injective
      change K (E p.1) = brownianHardNearestLowerCompactKernel m (√2) hT (P p.1)
      exact (kpzHardKernel_apply_eq_prefix m 0 a hT (E p.1)).trans (kpzHardPrefixKernel_apply m 0 a hT _)
    have hPres : MeasurePreserving Prod.fst π.toMeasure μ.toMeasure := ⟨measurable_fst,hπF⟩
    filter_upwards [hPres.quasiMeasurePreserving.ae (hOrder a),
      hPres.quasiMeasurePreserving.ae (hOrder (a+(T:ℝ)))] with p hp hq
    have h₀ : StrictAnti (P p.1).1.1 := fun i j hij ↦ hp (Fin.val_strictMono hij)
    have h₁ : StrictAnti (P p.1).1.2 := fun i j hij ↦ hq (Fin.val_strictMono hij)
    have hL₀ : (P p.1).2 ⟨0, mem_Iic.mpr zero_le⟩ < (P p.1).1.1 (Fin.last m) := by
      change p.1 (m+1) (a+((0:ℝ≥0):ℝ)) < p.1 m a
      simpa only [NNReal.coe_zero,add_zero] using hp (Nat.lt_succ_self m)
    have hL₁ : (P p.1).2 ⟨T,le_rfl⟩ < (P p.1).1.2 (Fin.last m) := hq (Nat.lt_succ_self m)
    have h := continuousAt_brownianHardNearestLowerCompactProbability m (by positivity : (0:ℝ) < √2)
      hT (P p.1) h₀ h₁ hL₀ hL₁
    have hProj : Tendsto (fun q : ℕ × (Paths × Paths) ↦ P q.2.1)
        (atTop ×ˢ 𝓝 p) (𝓝 (P p.1)) :=
      (cP.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd
    simp only [hK]
    exact h.tendsto.comp hProj
  have hPre (n : ℕ) : (D n).toMeasure.map (fun p ↦ (A p,I p)) = ((D n).toMeasure.map A).compProd K' := by
    let B := kpzExteriorReclockedPartner m a T (d n) (U n) (hU n)
    have mB := measurable_kpzExteriorReclockedPartner m a T (d n) (U n) (hU n)
    have hB (f : Paths) : kpzRankedReclock (U n) (kpzRankedParabolicShift (d n) f) = B (E f) :=
      kpzRankedReclock_parabolicShift_eq_exterior m a T (d n) (U n) (hU n) f
    have hLaw := map_with_exterior_mark_eq_compProd cE.measurable cJ.measurable (hGibbs m a T hT) B mB
    simp only [D, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (mC n) (mZ n), Measure.map_map (cA.measurable.prodMk cI.measurable) ((mC n).comp (mZ n)),
      Measure.map_map cA.measurable ((mC n).comp (mZ n))]
    change μ.toMeasure.map (fun f ↦ ((E f, kpzRankedReclock (U n) (kpzRankedParabolicShift (d n) f)), J f)) =
      (μ.toMeasure.map (fun f ↦ (E f,kpzRankedReclock (U n) (kpzRankedParabolicShift (d n) f)))).compProd K'
    simp only [hB]
    exact hLaw
  exact map_eq_compProd_of_ae_varying_kernel hD cA cI (fun _ ↦ K') K' hKernel (Eventually.of_forall hPre)

/-- Conditioning the first copy on a measurable event of the other copy
preserves all deterministic-window hard Gibbs identities in the pair limit. -/
theorem isKPZHardGibbsLaw_cond_partner_of_shifted_pair_limit
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hGibbs : IsKPZHardGibbsLaw μ.toMeasure)
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop ∨ Tendsto d atTop atBot)
    {π : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))}
    (hπ : Tendsto (fun n ↦ μ.map (fun f ↦ (f,kpzRankedParabolicShift (d n) f))) atTop (𝓝 π))
    (hπF : π.toMeasure.map Prod.fst = μ.toMeasure)
    {S : Set (ℕ → C(ℝ,ℝ))} (mS : MeasurableSet S) :
    IsKPZHardGibbsLaw ((π.toMeasure[|Prod.snd ⁻¹' S]).map Prod.fst) := by
  intro m a T hT E
  let J := oySpatialTopBlockWindow m a T
  have mE : Measurable E := measurable_oySpatialTopBlockExterior m a T
  have mJ : Measurable J := (continuous_oySpatialTopBlockWindow m a T).measurable
  rw [Measure.map_map (mE.prodMk mJ) measurable_fst, Measure.map_map mE measurable_fst]
  exact map_cond_mark_eq_compProd (mE.comp measurable_fst) (mJ.comp measurable_fst) measurable_snd
    (map_eq_compProd_of_kpzHardGibbs_shifted_pair_limit μ hGibbs hOrder hd hπ hπF m a hT) mS

end HalfSpaceKPZ.Polymer
