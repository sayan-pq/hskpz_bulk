module

public import HalfSpaceKPZ.Polymer.AiryBridgeTheorem72
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyFinite

/-! # Continuous path readout of the uniform-grid bridge representation -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Nat

namespace HalfSpaceKPZ.Polymer

/-- Translate local time on a slab into time on the whole grid. -/
@[expose] def airyBridgeGridInclusion (m : ℕ) (T : ℝ≥0) (r : Fin (m+1)) :
    C(Iic T, Iic ((m+1:ℕ)*T)) :=
  ⟨fun s ↦ ⟨r.val*T+s.val, by
      change r.val*T+s.val ≤ ((m+1:ℕ):ℝ≥0)*T
      calc
        _ ≤ (r.val:ℝ≥0)*T+T := add_le_add_right (show s.val ≤ T from s.property) _
        _ = ((r.val+1:ℕ):ℝ≥0)*T := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt r.isLt) zero_le⟩,
    (continuous_const.add continuous_subtypeVal).subtype_mk _⟩

private theorem airyBridgeGridInclusion_cover (m : ℕ) {T : ℝ≥0} (hT : 0 < T)
    (s : Iic ((m+1:ℕ)*T)) :
    ∃ (r : Fin (m+1)) (u : Iic T), airyBridgeGridInclusion m T r u = s := by
  have hTp : (0:ℝ) < T := NNReal.coe_pos.mpr hT
  let x := (s.val:ℝ)/(T:ℝ)
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x ≤ (m+1:ℕ) := by
    apply (div_le_iff₀ hTp).mpr
    exact_mod_cast s.property
  let r : Fin (m+1) := ⟨min m ⌊x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hL : (r.val:ℝ) ≤ x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx₀)
  have hU : x ≤ (r.val:ℝ)+1 := by
    by_cases h : m ≤ ⌊x⌋₊
    · simpa only [r,min_eq_left h, Nat.cast_add, Nat.cast_one] using hx₁
    · exact (Nat.lt_floor_add_one x).le.trans_eq (by rw [show r.val = ⌊x⌋₊ from min_eq_right (le_of_not_ge h)])
  have hL' : (r.val:ℝ≥0)*T ≤ s.val := by
    exact_mod_cast (le_div_iff₀ hTp).mp hL
  have hU' : s.val ≤ (r.val:ℝ≥0)*T+T := by
    have h := (div_le_iff₀ hTp).mp hU
    rw [add_mul,one_mul] at h
    exact_mod_cast h
  let u : Iic T := ⟨s.val-(r.val:ℝ≥0)*T, tsub_le_iff_right.mpr (by simpa only [add_comm] using hU')⟩
  refine ⟨r,u,Subtype.ext ?_⟩
  change (r.val:ℝ≥0)*T+(s.val-(r.val:ℝ≥0)*T) = s.val
  rw [add_comm,tsub_add_cancel_of_le hL']

/-- Split a continuous path into its translated slab restrictions. -/
@[expose] def airyBridgeSplitWindow (m k : ℕ) (T : ℝ≥0)
    (f : Fin k → C(Iic ((m+1:ℕ)*T),ℝ)) : Fin (m+1) → Fin k → C(Iic T,ℝ) :=
  fun r i ↦ (f i).comp (airyBridgeGridInclusion m T r)

local instance (D : ℝ≥0) : CompactSpace (Iic D) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := D))

private theorem isometry_airyBridgeSplitWindow (m k : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    Isometry (airyBridgeSplitWindow m k T) := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro r
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro s
    exact (ContinuousMap.dist_apply_le_dist (f := f i) (g := g i) _).trans (dist_le_pi_dist f g i)
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro s
    obtain ⟨r,u,hu⟩ := airyBridgeGridInclusion_cover m hT s
    rw [← hu]
    exact (ContinuousMap.dist_apply_le_dist (f := airyBridgeSplitWindow m k T f r i)
      (g := airyBridgeSplitWindow m k T g r i) u).trans
      ((dist_le_pi_dist (airyBridgeSplitWindow m k T f r) (airyBridgeSplitWindow m k T g r) i).trans
        (dist_le_pi_dist (airyBridgeSplitWindow m k T f) (airyBridgeSplitWindow m k T g) r))

/-- A measurable reconstruction of the continuous grid window. It takes
the zero value on slab arrays outside the range of the splitting map. -/
def airyBridgeStitchWindow (m k : ℕ) (T : ℝ≥0) :
    (Fin (m+1) → Fin k → C(Iic T,ℝ)) → Fin k → C(Iic ((m+1:ℕ)*T),ℝ) :=
  Function.extend (airyBridgeSplitWindow m k T) id (fun _ ↦ 0)

theorem measurable_airyBridgeStitchWindow (m k : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    Measurable (airyBridgeStitchWindow m k T) :=
  (isometry_airyBridgeSplitWindow m k hT).isClosedEmbedding.measurableEmbedding.measurable_extend
    measurable_id measurable_const

@[simp] theorem airyBridgeStitchWindow_split (m k : ℕ) {T : ℝ≥0} (hT : 0 < T)
    (f : Fin k → C(Iic ((m+1:ℕ)*T),ℝ)) :
    airyBridgeStitchWindow m k T (airyBridgeSplitWindow m k T f) = f :=
  (isometry_airyBridgeSplitWindow m k hT).injective.extend_apply _ _ _

/-- A slab array with shared pins at each grid boundary has a continuous
concatenation. The measurable readout agrees with that concatenation. -/
theorem airyBridgeSlab_mem_range_split_of_matching (m k : ℕ) {T : ℝ≥0} (hT : 0 < T)
    (g : Fin (m+1) → Fin k → C(Iic T,ℝ))
    (h : ∀ (j : Fin m) (i : Fin k), g j.castSucc i ⟨T,le_rfl⟩ =
      g j.succ i ⟨0,by change (0:ℝ≥0) ≤ T; exact bot_le⟩) :
    g ∈ range (airyBridgeSplitWindow m k T) := by
  let I := Iic (((m+1:ℕ):ℝ≥0)*T)
  let F := airyBridgeGridInclusion m T
  have hF (s : I) : ∃ r u, F r u = s := airyBridgeGridInclusion_cover m hT s
  choose r u hu using hF
  let f (i : Fin k) (s : I) := g (r s) i (u s)
  have hAgree (i : Fin k) (j l : Fin (m+1)) (x y : Iic T) (he : F j x = F l y) :
      g j i x = g l i y := by
    have hxy := congrArg (fun (s : I) ↦ (s.val:ℝ)) he
    change (((j.val:ℝ≥0)*T+x.val:ℝ≥0):ℝ) = (((l.val:ℝ≥0)*T+y.val:ℝ≥0):ℝ) at hxy
    push_cast at hxy
    have hx : (0:ℝ) ≤ x.val := NNReal.coe_nonneg _
    have hy : (0:ℝ) ≤ y.val := NNReal.coe_nonneg _
    have hxT : (x.val:ℝ) ≤ T := by exact_mod_cast (show x.val ≤ T from x.property)
    have hyT : (y.val:ℝ) ≤ T := by exact_mod_cast (show y.val ≤ T from y.property)
    wlog hjl : j ≤ l generalizing j l x y
    · exact (this l j y x he.symm hxy.symm hy hx hyT hxT (le_of_not_ge hjl)).symm
    by_cases hj : j = l
    · subst l
      congr 1
      exact Subtype.ext (NNReal.eq (add_left_cancel hxy))
    have hjl' : j.val < l.val := (show j < l from lt_of_le_of_ne hjl hj)
    have hΔ : ((j.val:ℝ)+1) ≤ (l.val:ℝ) := by
      exact_mod_cast (show j.val+1 ≤ l.val by omega)
    have hT₀ := NNReal.coe_pos.mpr hT
    have hBound := mul_le_mul_of_nonneg_right hΔ hT₀.le
    have h₀ : (x.val:ℝ) = T := by linarith only [hxy,hBound,hxT,hy]
    have h₁ : (y.val:ℝ) = 0 := by linarith only [hxy,hBound,hxT,hy]
    have hΔ' : (l.val:ℝ)*T = ((j.val:ℝ)+1)*T := by linarith only [hxy,h₀,h₁]
    have hEq : l.val = j.val+1 := by
      have he := mul_right_cancel₀ hT₀.ne' hΔ'
      exact_mod_cast he
    let a : Fin m := ⟨j.val,by have h := l.isLt; omega⟩
    have hJ : a.castSucc = j := Fin.ext rfl
    have hL : a.succ = l := Fin.ext hEq.symm
    have hX : x = (⟨T,le_rfl⟩ : Iic T) := Subtype.ext (NNReal.eq h₀)
    have hY : y = (⟨0,by change (0:ℝ≥0) ≤ T; exact bot_le⟩ : Iic T) := Subtype.ext (NNReal.eq h₁)
    simpa only [hJ,hL,← hX,← hY] using h a i
  have hEval (i : Fin k) (j : Fin (m+1)) (s : Iic T) : f i (F j s) = g j i s :=
    hAgree i _ j _ s (hu (F j s))
  have hCont (i : Fin k) : Continuous (f i) := by
    let S (j : Fin (m+1)) := range (F j)
    have hLC : LocallyFinite S := locallyFinite_of_finite _
    apply hLC.continuous
    · exact eq_univ_of_forall fun s ↦ mem_iUnion.mpr ⟨r s,u s,hu s⟩
    · exact fun j ↦ (isCompact_range (F j).continuous).isClosed
    · intro j
      let E : I → Iic T := fun s ↦
        ⟨min (s.val-(j.val:ℝ≥0)*T) T,min_le_right _ _⟩
      have hE : Continuous E := ((continuous_subtypeVal.sub continuous_const).min continuous_const).subtype_mk _
      refine ((g j i).continuous.comp hE).continuousOn.congr ?_
      rintro s ⟨x,rfl⟩
      have he : E (F j x) = x := by
        apply Subtype.ext
        change min ((j.val:ℝ≥0)*T+x.val-(j.val:ℝ≥0)*T) T = x.val
        rw [add_tsub_cancel_left]
        exact min_eq_left (show x.val ≤ T from x.property)
      change f i (F j x) = g j i (E (F j x))
      rw [he,hEval]
  refine ⟨fun i ↦ ⟨f i,hCont i⟩,?_⟩
  funext j i
  exact ContinuousMap.ext fun s ↦ hEval i j s

private theorem ae_scaledBrownianBridgeReferenceMeasure_pins {σ : ℝ} (hσ : σ ≠ 0)
    {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) :
    ∀ᵐ f ∂scaledBrownianBridgeReferenceMeasure σ T x y, f 0 = x ∧ f T = y := by
  have mP : MeasurableSet {f : C(ℝ≥0,ℝ) | f 0 = x ∧ f T = y} :=
    (measurableSet_eq_fun (continuous_id.eval_const _).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_id.eval_const _).measurable measurable_const)
  have mF : Measurable (scaledBrownianBridgePath σ T x y) :=
    (measurable_brownianBridgePath T (x/σ) (y/σ)).const_smul σ
  apply (ae_map_iff mF.aemeasurable mP).mpr
  filter_upwards [bridge_zero_ae_eq isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
    T (x/σ) (y/σ)] with p hp
  change σ*bridge T (x/σ) (y/σ) (fun t p ↦ p t) 0 p = x ∧
    σ*bridge T (x/σ) (y/σ) (fun t p ↦ p t) T p = y
  rw [hp,bridge_at_duration hT.ne']
  constructor <;> field_simp

/-- Every slab generated by the close-edge bridge kernel has the given
grid pins almost surely. -/
theorem ae_airyCloseBridgeKernel_pins {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (δ : ℝ) (z : AiryBridgeExterior n m) :
    ∀ᵐ f ∂airyCloseBridgeKernel n m hT δ z,
      ∀ r i, f r i 0 = z.1 r.castSucc i ∧ f r i T = z.1 r.succ i := by
  let σ := Real.sqrt 2
  let R := airyBridgeReferenceKernel n m σ hT z
  have hσ : σ ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  let μ (r : Fin m) (i : Fin (n+1)) := scaledBrownianBridgeReferenceMeasure σ T (z.1 r.castSucc i) (z.1 r.succ i)
  have hRef : ∀ᵐ f ∂R, ∀ (r : Fin m) (i : Fin (n+1)),
      f r i 0 = z.1 r.castSucc i ∧ f r i T = z.1 r.succ i := by
    have hπ := airyBridgeReferenceKernel_apply_pi n m σ hT z
    simp only [brownianBridgeFamilyReferenceKernel_apply_pi] at hπ
    rw [show R = Measure.pi (fun r ↦ Measure.pi (μ r)) from hπ]
    apply ae_all_iff.mpr
    intro r
    have hRow : ∀ᵐ f ∂Measure.pi (μ r), ∀ i,
        f i 0 = z.1 r.castSucc i ∧ f i T = z.1 r.succ i := by
      exact ae_all_iff.mpr fun i ↦ (measurePreserving_eval (μ r) i).quasiMeasurePreserving.ae
        (ae_scaledBrownianBridgeReferenceMeasure_pins hσ hT _ _)
    exact (measurePreserving_eval (fun r ↦ Measure.pi (μ r)) r).quasiMeasurePreserving.ae hRow
  exact (airyCloseBridgeKernel_absolutelyContinuous hT δ z).ae_le hRef

/-- The bridge representation is supported on slab paths that match at
each boundary. Its continuous readout therefore stitches the actual
bridges almost surely. -/
theorem ae_airyCloseBridgeReadout_mem_range_split {n m k : ℕ} (hk : k ≤ n+1) (a δ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ p ∂(airyBridgeAiryExteriorLaw n (m+1) a T ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ),
      airyBridgeTopReadout hk T p.2 ∈ range (airyBridgeSplitWindow m k T) := by
  have mR := (isometry_airyBridgeSplitWindow m k hT).isClosedEmbedding.isClosed_range.measurableSet
  apply Measure.ae_compProd_of_ae_ae (mR.preimage
    ((measurable_airyBridgeTopReadout hk T).comp measurable_snd))
  filter_upwards with z
  filter_upwards [ae_airyCloseBridgeKernel_pins hT δ z] with f hf
  apply airyBridgeSlab_mem_range_split_of_matching m k hT
  intro j i
  let j₁ : Fin (m+2) := j.castSucc.succ
  let j₂ : Fin (m+2) := j.succ.castSucc
  have he : j₁ = j₂ := Fin.ext rfl
  change f j.castSucc (Fin.castLE hk i) T = f j.succ (Fin.castLE hk i) 0
  rw [(hf j.castSucc (Fin.castLE hk i)).2,(hf j.succ (Fin.castLE hk i)).1]
  exact congrArg (fun j ↦ z.1 j (Fin.castLE hk i)) he

/-- The top `k` Airy paths over the whole interval. -/
@[expose] def airyBridgeAiryWindow (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : Fin k → C(Iic ((m+1:ℕ)*T),ℝ) :=
  fun i ↦ (f i.val).comp ⟨fun t ↦ a+(t.val:ℝ),
    continuous_const.add (NNReal.continuous_coe.comp continuous_subtypeVal)⟩

private theorem airyBridgeAiryWindow_split {n m k : ℕ} (hk : k ≤ n+1) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) :
    airyBridgeSplitWindow m k T (airyBridgeAiryWindow m k a T f) =
      airyBridgeTopReadout hk T (airyBridgeSlabPaths n (m+1) a T f) := by
  funext r i
  ext s
  simp only [airyBridgeSplitWindow, airyBridgeAiryWindow, airyBridgeGridInclusion,
    airyBridgeTopReadout, airyBridgeSlabPaths, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.restrict_apply, Fin.val_castLE, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
  congr 1
  ring

private theorem etvDist_map_le_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : X → Y} (mF : Measurable F) :
    etvDist (μ.map F) (ν.map F) ≤ etvDist μ ν := by
  have h (ρ : Measure X) [IsFiniteMeasure ρ] : (ρ.map F).toSignedMeasure = ρ.toSignedMeasure.map F := by
    ext s hs
    rw [Measure.toSignedMeasure_apply_measurable hs, VectorMeasure.map_apply _ mF hs,
      Measure.toSignedMeasure_apply_measurable (mF hs), map_measureReal_apply mF hs]
  rw [etvDist_eq_etvDist_toSignedMeasure,
    etvDist_eq_etvDist_toSignedMeasure, h μ, h ν,
    VectorMeasure.etvDist, VectorMeasure.etvDist]
  have hm := (VectorMeasure.mapₗ (R := ℝ) (M := ℝ) F).map_sub μ.toSignedMeasure ν.toSignedMeasure
  change (μ.toSignedMeasure-ν.toSignedMeasure).map F =
    μ.toSignedMeasure.map F-ν.toSignedMeasure.map F at hm
  rw [← hm]
  exact (VectorMeasure.variation_map_le univ).trans_eq (by rw [Measure.map_apply mF MeasurableSet.univ, preimage_univ])

/-- DV Theorem 7.2 on a single continuous observation interval. -/
theorem airyBridge_theorem_7_2_continuous :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ {n m k : ℕ}, 3 ≤ k → ∀ (hn : n+1 = 2*k),
      ∀ (a γ : ℝ), c*Real.log (Real.log (k:ℝ))/Real.log (k:ℝ) ≤ γ → γ ≤ 2 →
      ∀ {T : ℝ≥0} (hT : 0 < T), (T:ℝ) ≤ (k:ℝ)^(-(2/3:ℝ)-γ) →
      let hk : k ≤ n+1 := by omega
      let δ := (k:ℝ)^(-(1/3:ℝ)-γ/4)
      let ν := airyBridgeAiryExteriorLaw n (m+1) a T
      etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map
          (airyBridgeStitchWindow m k T ∘ airyBridgeTopReadout hk T ∘ Prod.snd))
        (parabolicAiryRankedPathLaw.map (airyBridgeAiryWindow m k a T)) ≤
        ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-d*γ*(k:ℝ)^(γ/12))) := by
  obtain ⟨c,d,hc,hd,h⟩ := airyBridge_theorem_7_2
  refine ⟨c,d,hc,hd,?_⟩
  intro n m k hk hn a γ hγ hγ₂ T hT hMesh hk' δ ν
  let F := airyBridgeStitchWindow m k T
  let G := airyBridgeTopReadout (m := m+1) hk' T
  let H := airyBridgeSlabPaths n (m+1) a T
  have mF := measurable_airyBridgeStitchWindow m k hT
  have mG := measurable_airyBridgeTopReadout (m := m+1) hk' T
  have mH := (continuous_airyBridgeSlabPaths n (m+1) a T).measurable
  have hComp : F ∘ G ∘ H = airyBridgeAiryWindow m k a T := by
    funext f
    change F (airyBridgeTopReadout hk' T (airyBridgeSlabPaths n (m+1) a T f)) = _
    rw [← airyBridgeAiryWindow_split hk' a T f]
    exact airyBridgeStitchWindow_split _ _ hT _
  rw [← hComp, ← Measure.map_map mF (mG.comp mH),
    ← Measure.map_map mF (mG.comp measurable_snd)]
  exact (etvDist_map_le_of_measurable _ _ mF).trans (h hk hn a γ hγ hγ₂ hT hMesh)

end HalfSpaceKPZ.Polymer
