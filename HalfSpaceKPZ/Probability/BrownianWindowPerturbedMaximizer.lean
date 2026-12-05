module

public import HalfSpaceKPZ.Probability.BrownianEndpointDisintegration
public import HalfSpaceKPZ.Probability.LinearTiltMaximizers
public import HalfSpaceKPZ.Probability.TwoSidedBrownianRecentering
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-! # Brownian paths plus a fixed continuous reward have unique compact maximizers -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem isCompact_brownianWindow (T : ℝ≥0) : IsCompact (Iic T : Set ℝ≥0) := by
  rw [show (Iic T : Set ℝ≥0) = Icc 0 T by ext x; simp]
  exact isCompact_Icc

/-- Two distinct maximizing points of a reward on the closed Brownian window. -/
@[expose] def brownianWindowMultipleMaximizers (T : ℝ≥0) : Set C(Iic T,ℝ) :=
  {f | ∃ x y : Iic T, x < y ∧ (∀ z, f z ≤ f x) ∧ (∀ z, f z ≤ f y)}

theorem measurableSet_brownianWindowMultipleMaximizers (T : ℝ≥0) :
    MeasurableSet (brownianWindowMultipleMaximizers T) := by
  let W := (Iic T : Set ℝ≥0)
  let X := C(W,ℝ) × (W × W)
  let x (p : X) : ℝ := p.2.1.val
  let y (p : X) : ℝ := p.2.2.val
  have cx : Continuous x := NNReal.continuous_coe.comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
  have cy : Continuous y := NNReal.continuous_coe.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  let S (n : ℕ) : Set X := {p | 1/((n:ℝ)+1) ≤ y p-x p ∧
    (∀ z, p.1 z ≤ p.1 p.2.1) ∧ (∀ z, p.1 z ≤ p.1 p.2.2)}
  have hS (n : ℕ) : IsClosed (S n) := by
    have c₁ : Continuous (fun p : X ↦ p.1 p.2.1) := continuous_eval.comp'
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c₂ : Continuous (fun p : X ↦ p.1 p.2.2) := continuous_eval.comp'
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have he : S n = {p : X | 1/((n:ℝ)+1) ≤ y p-x p} ∩
        ((⋂ z : W, {p : X | p.1 z ≤ p.1 p.2.1}) ∩ ⋂ z : W, {p : X | p.1 z ≤ p.1 p.2.2}) := by
      ext p
      simp only [S,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [he]
    exact (isClosed_le continuous_const (cy.sub cx)).inter
      ((isClosed_iInter fun z ↦ isClosed_le ((continuous_eval_const z).comp' continuous_fst) c₁).inter
        (isClosed_iInter fun z ↦ isClosed_le ((continuous_eval_const z).comp' continuous_fst) c₂))
  let : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_brownianWindow T)
  have he : brownianWindowMultipleMaximizers T = ⋃ n, Prod.fst '' S n := by
    ext f
    constructor
    · rintro ⟨u,v,hu,hMaxU,hMaxV⟩
      have hReal : (u.val:ℝ) < v.val := NNReal.coe_lt_coe.mpr hu
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hReal)
      exact mem_iUnion.mpr ⟨n,(f,u,v),⟨hn.le,hMaxU,hMaxV⟩,rfl⟩
    · intro h
      obtain ⟨n,⟨p,hp,rfl⟩⟩ := mem_iUnion.mp h
      have h : 0 < y p-x p := (by positivity : 0 < 1/((n:ℝ)+1)).trans_le hp.1
      exact ⟨p.2.1,p.2.2,NNReal.coe_lt_coe.mp (sub_pos.mp h),hp.2.1,hp.2.2⟩
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMap_fst_of_compactSpace _ (hS n)).measurableSet

private theorem existsUnique_brownianWindowMaximizer_of_notMem {T : ℝ≥0} (f : C(Iic T,ℝ))
    (hf : f ∉ brownianWindowMultipleMaximizers T) : ∃! x : Iic T, ∀ z : Iic T, f z ≤ f x := by
  have hK : IsCompact (univ : Set (Iic T)) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp (isCompact_brownianWindow T))
  have hZero : (0 : ℝ≥0) ∈ Iic T := mem_Iic.mpr bot_le
  have hNonempty : (univ : Set (Iic T)).Nonempty := ⟨⟨0,hZero⟩,mem_univ _⟩
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn hNonempty f.continuous.continuousOn
  have hX (z : Iic T) : f z ≤ f x := hx (mem_univ z)
  refine ⟨x,hX,fun z hz ↦ ?_⟩
  rcases lt_trichotomy z x with h|rfl|h
  · exact (hf ⟨z,x,h,hz,hX⟩).elim
  · rfl
  · exact (hf ⟨x,z,h,hX,hz⟩).elim

/-- Adding a fixed continuous function to any nonzero multiple of a
Brownian path gives almost surely one maximizer on each fixed window.
The independent continuous bridge leaves a Gaussian terminal slope. -/
theorem ae_existsUnique_brownianWindow_perturbed_maximizer {T : ℝ≥0} (hT : 0 < T)
    {σ : ℝ} (hσ : σ ≠ 0) (g : C(Iic T,ℝ)) :
    ∀ᵐ w ∂brownianPathLaw, ∃! x : Iic T, ∀ z : Iic T,
      σ*w z.val+g z ≤ σ*w x.val+g x := by
  let W := C(Iic T,ℝ)
  let B := bridgeCenteredWindow T
  let Q (w : C(ℝ≥0,ℝ)) := (w T,B w)
  let V (z : ℝ × W) : W :=
    σ • z.2 + g + z.1 • ⟨fun t ↦ (t.val:ℝ)*(σ/(T:ℝ)),by fun_prop⟩
  have hEval (z : ℝ × W) (t : Iic T) : V z t = σ*z.2 t+g t+(σ/(T:ℝ)*z.1)*(t.val:ℝ) := by
    change σ*z.2 t+g t+z.1*((t.val:ℝ)*(σ/(T:ℝ))) = _
    ring
  have cV : Continuous V := ((continuous_snd.const_smul σ).add continuous_const).add
    (continuous_fst.smul continuous_const)
  have mQ : Measurable Q := (ContinuousMap.measurable_eval T).prodMk (measurable_bridgeCenteredWindow T)
  have hQA (w : C(ℝ≥0,ℝ)) (t : Iic T) : V (Q w) t = σ*w t.val+g t := by
    rw [hEval]
    change σ*bridgeCenteredWindow T w t+g t+(σ/(T:ℝ)*w T)*(t.val:ℝ) = _
    rw [bridgeCenteredWindow_apply]
    change σ*(w t.val-(t.val:ℝ)/(T:ℝ)*w T)+g t+(σ/(T:ℝ)*w T)*(t.val:ℝ) = _
    ring
  let S := V ⁻¹' brownianWindowMultipleMaximizers T
  have mS : MeasurableSet S := cV.measurable (measurableSet_brownianWindowMultipleMaximizers T)
  have hNull : ((gaussianReal 0 T).prod (brownianPathLaw.map B)) S = 0 := by
    rw [Measure.prod_apply_symm mS]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro b
    let J (t : ℝ) : Iic T := ⟨min t.toNNReal T,min_le_right _ _⟩
    let f (t : ℝ) := σ*b (J t)+g (J t)
    let d (q : ℝ) := σ/(T:ℝ)*q
    let I := Icc (0:ℝ) (T:ℝ)
    have hJ (t : ℝ) (ht : t ∈ I) : ((J t).val:ℝ) = t := by
      change ((min t.toNNReal T:ℝ≥0):ℝ) = t
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ht.2),Real.coe_toNNReal _ ht.1]
    have hJl (t : Iic T) : J (t.val:ℝ) = t := by
      apply Subtype.ext
      apply NNReal.eq
      exact hJ _ ⟨t.val.coe_nonneg,NNReal.coe_le_coe.mpr t.2⟩
    have hCount := countable_linearTilt_multipleMaximizers I f
    have hD : Function.Injective d := mul_right_injective₀ (div_ne_zero hσ (NNReal.coe_pos.mpr hT).ne')
    have hSub : (fun q : ℝ ↦ (q,b)) ⁻¹' S ⊆ d ⁻¹'
        {e : ℝ | ∃ x ∈ I, ∃ y ∈ I, x < y ∧ (∀ z ∈ I, f z+e*z ≤ f x+e*x) ∧ (∀ z ∈ I, f z+e*z ≤ f y+e*y)} := by
      intro q h
      obtain ⟨u,v,hu,hMaxU,hMaxV⟩ := h
      change ∃ x ∈ I, ∃ y ∈ I, x < y ∧ (∀ z ∈ I, f z+d q*z ≤ f x+d q*x) ∧
        (∀ z ∈ I, f z+d q*z ≤ f y+d q*y)
      refine ⟨u.val,⟨u.val.coe_nonneg,NNReal.coe_le_coe.mpr u.2⟩,
        v.val,⟨v.val.coe_nonneg,NNReal.coe_le_coe.mpr v.2⟩,NNReal.coe_lt_coe.mpr hu, ?_, ?_⟩
      · intro z hz
        have h := hMaxU (J z)
        rw [hEval,hEval,hJ z hz] at h
        simpa only [f,d,hJl] using h
      · intro z hz
        have h := hMaxV (J z)
        rw [hEval,hEval,hJ z hz] at h
        simpa only [f,d,hJl] using h
    change gaussianReal 0 T ((fun q : ℝ ↦ (q,b)) ⁻¹' S) = 0
    exact gaussianReal_absolutelyContinuous _ hT.ne' (((hCount.preimage hD).mono hSub).measure_zero volume)
  have hSafe : ∀ᵐ w ∂brownianPathLaw, V (Q w) ∉ brownianWindowMultipleMaximizers T := by
    have h : brownianPathLaw (Q ⁻¹' S) = 0 := by
      rw [← Measure.map_apply mQ mS, map_brownianEndpoint_centeredWindow hT, hNull]
    exact measure_eq_zero_iff_ae_notMem.mp h
  filter_upwards [hSafe] with w hw
  simpa only [hQA] using existsUnique_brownianWindowMaximizer_of_notMem (V (Q w)) hw

/-- A deterministic compact window of a two-sided Brownian path has a
unique maximizer after adding any fixed continuous function. -/
theorem ae_existsUnique_twoSidedBrownianWindow_perturbed_maximizer {T : ℝ≥0} (hT : 0 < T)
    (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (g : C(Iic T,ℝ)) :
    ∀ᵐ p ∂brownianPathPairLaw, ∃! x : Iic T, ∀ z : Iic T,
      σ*twoSidedBrownianPath p (a+z.val)+g z ≤ σ*twoSidedBrownianPath p (a+x.val)+g x := by
  let e : C(Iic T,ℝ) := ⟨fun x ↦ x.val,NNReal.continuous_coe.comp continuous_subtypeVal⟩
  let V (f : C(ℝ,ℝ)) := σ • f.comp e + g
  let D := V ⁻¹' brownianWindowMultipleMaximizers T
  have mV : Measurable V := ((ContinuousMap.continuous_precomp e).const_smul σ |>.add continuous_const).measurable
  have mD : MeasurableSet D := mV (measurableSet_brownianWindowMultipleMaximizers T)
  have hZero : (brownianPathPairLaw.map twoSidedBrownianPath) D = 0 := by
    rw [Measure.map_apply measurable_twoSidedBrownianPath mD]
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hU := (measurePreserving_fst (μ := brownianPathLaw) (ν := brownianPathLaw)).quasiMeasurePreserving.ae
      (ae_existsUnique_brownianWindow_perturbed_maximizer hT hσ g)
    filter_upwards [hU] with p hp hBad
    obtain ⟨x,y,hxy,hx,hy⟩ := hBad
    have hV (t : Iic T) : V (twoSidedBrownianPath p) t = σ*p.1 t.val+g t-σ*p.1 0 := by
      change σ*twoSidedBrownianPath p t.val+g t = _
      rw [twoSidedBrownianPath_nonneg]
      ring
    obtain ⟨u,_,hu⟩ := hp
    have hX : x = u := hu x (fun z ↦ by have h := hx z; rw [hV,hV] at h; linarith only [h])
    have hY : y = u := hu y (fun z ↦ by have h := hy z; rw [hV,hV] at h; linarith only [h])
    exact hxy.ne (hX.trans hY.symm)
  have hShift : brownianPathPairLaw
      ((recenteredRealPath a ∘ twoSidedBrownianPath) ⁻¹' D) = 0 := by
    rw [← Measure.map_apply ((measurable_recenteredRealPath a).comp measurable_twoSidedBrownianPath) mD,
      ← Measure.map_map (measurable_recenteredRealPath a) measurable_twoSidedBrownianPath,
      map_recenteredRealPath_twoSidedBrownian a, hZero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hShift] with p hp
  let G := V (recenteredRealPath a (twoSidedBrownianPath p))
  have hG (t : Iic T) : G t = σ*twoSidedBrownianPath p (a+t.val)+g t-σ*twoSidedBrownianPath p a := by
    change σ*(twoSidedBrownianPath p (a+t.val)-twoSidedBrownianPath p a)+g t = _
    ring
  obtain ⟨x,hx,hUnique⟩ := existsUnique_brownianWindowMaximizer_of_notMem G hp
  refine ⟨x,fun z ↦ ?_,fun z hz ↦ hUnique z (fun w ↦ ?_)⟩
  · have h := hx z
    rw [hG,hG] at h
    linarith only [h]
  · rw [hG,hG]
    linarith only [hz w]

/-- The compact uniqueness result also holds for an independent random
continuous reward with a measurable path law. -/
theorem ae_existsUnique_twoSidedBrownianWindow_independent_perturbed_maximizer
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Ω → C(Iic T,ℝ)) (mG : Measurable G) :
    ∀ᵐ p ∂(brownianPathPairLaw.prod μ), ∃! x : Iic T, ∀ z : Iic T,
      σ*twoSidedBrownianPath p.1 (a+z.val)+G p.2 z ≤
        σ*twoSidedBrownianPath p.1 (a+x.val)+G p.2 x := by
  let R (p : BrownianPathPair × Ω) : C(Iic T,ℝ) :=
    ⟨fun t ↦ σ*twoSidedBrownianPath p.1 (a+t.val)+G p.2 t,by fun_prop⟩
  have mR : Measurable R := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval (a+t.val)).comp
      (measurable_twoSidedBrownianPath.comp measurable_fst)).const_mul σ).add
      ((ContinuousMap.measurable_eval t).comp (mG.comp measurable_snd))
  let D := R ⁻¹' brownianWindowMultipleMaximizers T
  have mD : MeasurableSet D := mR (measurableSet_brownianWindowMultipleMaximizers T)
  have hNull : (brownianPathPairLaw.prod μ) D = 0 := by
    rw [Measure.prod_apply_symm mD]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro v
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_existsUnique_twoSidedBrownianWindow_perturbed_maximizer hT a hσ (G v)] with p hp hpD
    obtain ⟨u,_,hu⟩ := hp
    obtain ⟨x,y,hxy,hx,hy⟩ := hpD
    exact hxy.ne ((hu x hx).trans (hu y hy).symm)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with p hp
  exact existsUnique_brownianWindowMaximizer_of_notMem (R p) hp

end HalfSpaceKPZ
