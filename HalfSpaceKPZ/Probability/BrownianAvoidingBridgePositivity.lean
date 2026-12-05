module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeKernel
public import HalfSpaceKPZ.Probability.BrownianUniformSupport
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Positive avoidance for compatible Brownian bridge bands -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

private theorem exists_uniform_tube_subset_brownianBridgeBandEvent {n l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) (g : BrownianBridgeFamily n)
    (hg : g ∈ brownianBridgeBandEvent T lower upper) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : BrownianBridgeFamily n, (∀ i t, t ≤ T → |p i t-g i t| < ε) →
      p ∈ brownianBridgeBandEvent T lower upper := by
  let _ : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T)))
  let R (p : C(ℝ≥0,ℝ)) : C(Iic T,ℝ) := p.comp ⟨Subtype.val,continuous_subtypeVal⟩
  let P := Fin n → C(Iic T,ℝ)
  let A (i j : Fin n) : Set P := if i < j then {x | ∀ s, x j s < x i s} else univ
  let B (i : Fin n) (j : Fin l) : Set P := {x | ∀ s, R (lower j) s < x i s}
  let D (i : Fin n) (j : Fin u) : Set P := {x | ∀ s, x i s < R (upper j) s}
  let W : Set P := (⋂ i, ⋂ j, A i j) ∩ ((⋂ i, ⋂ j, B i j) ∩ (⋂ i, ⋂ j, D i j))
  have hO : IsOpen {f : C(Iic T,ℝ) | ∀ s, 0 < f s} := by
    simpa only [MapsTo,mem_univ,true_implies,Set.mem_Ioi] using
      (ContinuousMap.isOpen_setOfPred_mapsTo (X := Iic T) isCompact_univ (isOpen_Ioi (a := (0:ℝ))))
  have hComp (f₁ f₂ : P → C(Iic T,ℝ)) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
      IsOpen {p | ∀ s, f₁ p s < f₂ p s} := by
    convert hO.preimage (h₂.sub h₁) using 1
    ext p
    change (∀ s, f₁ p s < f₂ p s) ↔ ∀ s, 0 < (f₂ p-f₁ p) s
    simp only [sub_apply,sub_pos]
  have hW : IsOpen W := by
    unfold W
    refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_).inter
      ((isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_).inter
        (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_))
    · unfold A
      split
      · exact hComp _ _ (continuous_apply j) (continuous_apply i)
      · exact isOpen_univ
    · exact hComp _ _ continuous_const (continuous_apply i)
    · exact hComp _ _ (continuous_apply i) continuous_const
  have hReq (p : BrownianBridgeFamily n) : (fun i ↦ R (p i)) ∈ W ↔
      p ∈ brownianBridgeBandEvent T lower upper := by
    have hAeq (i j : Fin n) : (fun k ↦ R (p k)) ∈ A i j ↔
        (i < j → ∀ t ≤ T, p j t < p i t) := by
      by_cases hij : i < j
      · rw [show A i j = {x | ∀ s, x j s < x i s} from ite_eq_left hij]
        exact ⟨fun h _ t ht ↦ h ⟨t,ht⟩,fun h s ↦ h hij s.val s.property⟩
      · simp [A,hij]
    simp only [W,brownianBridgeBandEvent,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hA,hB,hD⟩
      exact ⟨fun i j ↦ (hAeq i j).mp (hA i j),fun i j t ht ↦ hB i j ⟨t,ht⟩,
        fun i j t ht ↦ hD i j ⟨t,ht⟩⟩
    · rintro ⟨hA,hB,hD⟩
      exact ⟨fun i j ↦ (hAeq i j).mpr (hA i j),fun i j (s : Iic T) ↦ hB i j s.val s.property,
        fun i j (s : Iic T) ↦ hD i j s.val s.property⟩
  obtain ⟨ε,hε,hεW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds ((hReq g).mpr hg))
  refine ⟨ε,hε,fun p hp ↦ (hReq p).mp (hεW ?_)⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ hε]
  exact fun s ↦ hp i s.val s.property

/-- Whenever deterministic continuous paths satisfy the strict band and
have the pinned endpoints, the independent bridge law assigns positive
mass to the same band. -/
theorem brownianBridgeFamilyReferenceKernel_band_pos_of_template {n l u : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l u)
    (g : BrownianBridgeFamily n) (h₀ : ∀ i, g i 0 = p.1 i) (hTg : ∀ i, g i T = p.2.1 i)
    (hg : g ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2) :
    0 < brownianBridgeFamilyReferenceKernel σ hT p (brownianBridgeBandEvent T p.2.2.1 p.2.2.2) := by
  obtain ⟨ε,hε,hCover⟩ := exists_uniform_tube_subset_brownianBridgeBandEvent T _ _ g hg
  let F (x : BrownianBridgeFamily n) (i : Fin n) :=
    σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (x i)
  let E (i : Fin n) : Set C(ℝ≥0,ℝ) := {x | ∀ t ≤ T, |(σ • brownianBridgePath T
    (p.1 i/σ) (p.2.1 i/σ) x) t -g i t| < ε}
  have hE (i : Fin n) : 0 < brownianPathLaw (E i) := by
    let c : C(ℝ≥0,ℝ) := σ⁻¹ • g i
    have hc₀ : c 0 = p.1 i/σ := by
      change σ⁻¹*g i 0 = _
      rw [h₀,div_eq_mul_inv,mul_comm]
    have hc₁ : c T = p.2.1 i/σ := by
      change σ⁻¹*g i T = _
      rw [hTg,div_eq_mul_inv,mul_comm]
    refine (brownianBridge_compact_tube_pos hT (p.1 i/σ) (p.2.1 i/σ) c hc₀ hc₁
      (div_pos hε hσ)).trans_le (measure_mono ?_)
    intro x hx t ht
    change |σ*brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x t-g i t| < ε
    have hEq : σ*brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x t-g i t =
        σ*(brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) x t-c t) := by
      change _ = σ*(_-σ⁻¹*g i t)
      field_simp [hσ.ne']
    rw [hEq,abs_mul,abs_of_nonneg hσ.le,mul_comm σ]
    exact (lt_div_iff₀ hσ).mp (hx t ht)
  let Q := Measure.pi (fun _ : Fin n ↦ brownianPathLaw)
  have hQ : 0 < Q (univ.pi E) := by
    unfold Q
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hE i).ne')
  have mF : Measurable F := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).sub
      (((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_mul _)).add_const _ |>.const_mul _
  have mBand : MeasurableSet (brownianBridgeBandEvent T p.2.2.1 p.2.2.2 : Set (BrownianBridgeFamily n)) :=
    measurableSet_brownianBridgeBandEvent T _ _
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change 0 < Q.map F _
  rw [Measure.map_apply mF mBand]
  exact hQ.trans_le (measure_mono fun x hx ↦ hCover (F x) fun i t ht ↦ (mem_univ_pi.mp hx i) t ht)

/-- Between two continuous strictly separated walls and strictly interior,
ordered endpoints, there is a strictly ordered continuous interpolant. -/
theorem exists_brownianAvoidingBridge_template_between {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (lower upper : C(ℝ≥0,ℝ)) (x y : Fin n → ℝ)
    (hWalls : ∀ t ≤ T, lower t < upper t) (hx : StrictAnti x) (hy : StrictAnti y)
    (h₀ : ∀ i, lower 0 < x i ∧ x i < upper 0) (h₁ : ∀ i, lower T < y i ∧ y i < upper T) :
    ∃ g : BrownianBridgeFamily n, (∀ i, g i 0 = x i) ∧ (∀ i, g i T = y i) ∧
      g ∈ brownianBridgeBandEvent T (fun _ : Fin 1 ↦ lower) (fun _ : Fin 1 ↦ upper) := by
  let w (t : ℝ≥0) := upper t-lower t
  let f₀ (i : Fin n) := (x i-lower 0)/w 0
  let f₁ (i : Fin n) := (y i-lower T)/w T
  let θ (t : ℝ≥0) := (t:ℝ)/(T:ℝ)
  let f (i : Fin n) (t : ℝ≥0) := (1-θ t)*f₀ i+θ t*f₁ i
  have cθ : Continuous θ := continuous_subtypeVal.div_const _
  have cf (i : Fin n) : Continuous (f i) :=
    ((continuous_const.sub cθ).mul continuous_const).add (cθ.mul continuous_const)
  let g (i : Fin n) : C(ℝ≥0,ℝ) := ⟨fun t ↦ lower t+f i t*w t,
    lower.continuous.add ((cf i).mul (upper.continuous.sub lower.continuous))⟩
  have hw (t : ℝ≥0) (ht : t ≤ T) : 0 < w t := sub_pos.mpr (hWalls t ht)
  have hT₀ : 0 < (T:ℝ) := hT
  have hθ (t : ℝ≥0) (ht : t ≤ T) : θ t ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold θ; positivity,(div_le_iff₀ hT₀).mpr (by simpa using ht)⟩
  have hEndpoints (i : Fin n) : 0 < f₀ i ∧ f₀ i < 1 ∧ 0 < f₁ i ∧ f₁ i < 1 := by
    refine ⟨div_pos (sub_pos.mpr (h₀ i).1) (hw 0 bot_le), (div_lt_iff₀ (hw 0 bot_le)).mpr ?_,
      div_pos (sub_pos.mpr (h₁ i).1) (hw T le_rfl), (div_lt_iff₀ (hw T le_rfl)).mpr ?_⟩ <;>
      dsimp [w] <;> linarith [(h₀ i).2,(h₁ i).2]
  have hConv {a b q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
      min a b ≤ (1-q)*a+q*b ∧ (1-q)*a+q*b ≤ max a b := by
    have hq' : 0 ≤ 1-q := sub_nonneg.mpr hq.2
    have ha := mul_le_mul_of_nonneg_left (min_le_left a b) hq'
    have hb := mul_le_mul_of_nonneg_left (min_le_right a b) hq.1
    have ha' := mul_le_mul_of_nonneg_left (le_max_left a b) hq'
    have hb' := mul_le_mul_of_nonneg_left (le_max_right a b) hq.1
    constructor <;> nlinarith
  have hf (i : Fin n) (t : ℝ≥0) (ht : t ≤ T) : 0 < f i t ∧ f i t < 1 := by
    have h := hConv (a := f₀ i) (b := f₁ i) (hθ t ht)
    exact ⟨(lt_min (hEndpoints i).1 (hEndpoints i).2.2.1).trans_le h.1,
      h.2.trans_lt (max_lt (hEndpoints i).2.1 (hEndpoints i).2.2.2)⟩
  have hAnti (t : ℝ≥0) (ht : t ≤ T) : StrictAnti (fun i ↦ f i t) := by
    intro i j hij
    have hD₀ : 0 < f₀ i-f₀ j := sub_pos.mpr ((div_lt_div_iff_of_pos_right (hw 0 bot_le)).mpr
      (by linarith [hx hij]))
    have hD₁ : 0 < f₁ i-f₁ j := sub_pos.mpr ((div_lt_div_iff_of_pos_right (hw T le_rfl)).mpr
      (by linarith [hy hij]))
    have h := (lt_min hD₀ hD₁).trans_le (hConv (hθ t ht)).1
    change (1-θ t)*f₀ j+θ t*f₁ j < (1-θ t)*f₀ i+θ t*f₁ i
    linarith
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro i
    change lower 0+f i 0*w 0 = x i
    simp only [f,θ,NNReal.coe_zero,zero_div,sub_zero,one_mul,zero_mul,add_zero,f₀]
    rw [div_mul_cancel₀ _ (hw 0 bot_le).ne']
    ring
  · intro i
    change lower T+f i T*w T = y i
    simp only [f,θ,div_self hT₀.ne',sub_self,zero_mul,one_mul,zero_add,f₁]
    rw [div_mul_cancel₀ _ (hw T le_rfl).ne']
    ring
  · intro i j hij t ht
    change lower t+f j t*w t < lower t+f i t*w t
    linarith [mul_lt_mul_of_pos_right (hAnti t ht hij) (hw t ht)]
  · intro i _ t ht
    change lower t < lower t+f i t*w t
    linarith [mul_pos (hf i t ht).1 (hw t ht)]
  · intro i _ t ht
    change lower t+f i t*w t < upper t
    have h := mul_lt_mul_of_pos_right (hf i t ht).2 (hw t ht)
    dsimp [w] at h ⊢
    linarith

end HalfSpaceKPZ
