module

public import HalfSpaceKPZ.Polymer.AiryBridgeLocalModulus
public import HalfSpaceKPZ.Polymer.AiryBridgeModulusScales

/-! # Critical time moduli for the Airy line ensemble from the slab law -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The gauge in DV Theorem 8.1. -/
@[expose] def dvCriticalModulus (r : ℝ) : ℝ :=
  sqrt (r*log (1+1/r))

/-- One rank fails the modulus bound with the specified coefficient. -/
@[expose] def airyRankedModulusBad (rank : ℕ) (t b : ℝ) :
    Set (ℕ → C(ℝ,ℝ)) :=
  {f | ∃ s ∈ Icc (0:ℝ) t, ∃ u ∈ Icc (0:ℝ) t,
    b*dvCriticalModulus (dist s u) < dist (f rank s) (f rank u)}

theorem isOpen_airyRankedModulusBad (rank : ℕ) (t b : ℝ) :
    IsOpen (airyRankedModulusBad rank t b) := by
  rw [show airyRankedModulusBad rank t b = ⋃ (s : Icc (0:ℝ) t) (u : Icc (0:ℝ) t),
    {f : ℕ → C(ℝ,ℝ) | b*dvCriticalModulus (dist s.val u.val) < dist (f rank s) (f rank u)} by
      ext f
      simp only [airyRankedModulusBad,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨s,hs,u,hu,h⟩ ↦ ⟨⟨s,hs⟩,⟨u,hu⟩,h⟩,
        fun ⟨s,u,h⟩ ↦ ⟨s,s.property,u,u.property,h⟩⟩]
  exact isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ isOpen_lt continuous_const
    (((continuous_apply rank).eval_const s.val).dist ((continuous_apply rank).eval_const u.val))

theorem airySlab_dist_sub_chord_le_of_good {T : ℝ≥0} (hT : 0 < T) {H B : ℝ}
    (hHT : (T:ℝ) ≤ H) (hB : 0 ≤ B)
    {f : C(Iic T,ℝ)} (hGood : f ∉ airyBridgeLocalModulusBad T (B*sqrt (T:ℝ)))
    (u v : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) (hv : v ∈ Icc 0 (T:ℝ)) :
    dist (f ⟨u.toNNReal,by exact_mod_cast (show (u.toNNReal:ℝ) ≤ (T:ℝ) by
      rw [Real.coe_toNNReal _ hu.1]; exact hu.2)⟩-
        airySlabChord T (f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩) (f ⟨T,le_rfl⟩) u)
      (f ⟨v.toNNReal,by exact_mod_cast (show (v.toNNReal:ℝ) ≤ (T:ℝ) by
        rw [Real.coe_toNNReal _ hv.1]; exact hv.2)⟩-
        airySlabChord T (f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩) (f ⟨T,le_rfl⟩) v) ≤
      B*airyWindowModulus H (dist u v) := by
  let x := u/(T:ℝ)
  let y := v/(T:ℝ)
  have hp := NNReal.coe_pos.mpr hT
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 hp.le,(div_le_one hp).mpr hu.2⟩
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hv.1 hp.le,(div_le_one hp).mpr hv.2⟩
  have he : airyBridgeUnitTime T x = ⟨u.toNNReal,by exact_mod_cast
      (show (u.toNNReal:ℝ) ≤ (T:ℝ) by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)⟩ := by
    apply Subtype.ext
    apply NNReal.eq
    rw [coe_airyBridgeUnitTime hx,Real.coe_toNNReal _ hu.1,div_mul_cancel₀ _ hp.ne']
  have he' : airyBridgeUnitTime T y = ⟨v.toNNReal,by exact_mod_cast
      (show (v.toNNReal:ℝ) ≤ (T:ℝ) by rw [Real.coe_toNNReal _ hv.1]; exact hv.2)⟩ := by
    apply Subtype.ext
    apply NNReal.eq
    rw [coe_airyBridgeUnitTime hy,Real.coe_toNNReal _ hv.1,div_mul_cancel₀ _ hp.ne']
  have h := le_of_not_gt (fun h ↦ hGood ⟨x,hx,y,hy,h⟩)
  unfold airyBridgeCenteredUnit at h
  rw [he,he'] at h
  have hr : (T:ℝ)*dist x y = dist u v := by
    rw [Real.dist_eq,Real.dist_eq]
    have hxy : x-y = (u-v)/(T:ℝ) := (sub_div ..).symm
    rw [hxy,abs_div,abs_of_pos hp,mul_comm (T:ℝ),div_mul_cancel₀ _ hp.ne']
  simp only [airySlabChord,show (1-x)*f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩+x*f ⟨T,le_rfl⟩ =
    f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩+u/(T:ℝ)*(f ⟨T,le_rfl⟩-f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩) by dsimp [x]; ring,
    show (1-y)*f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩+y*f ⟨T,le_rfl⟩ =
    f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩+v/(T:ℝ)*(f ⟨T,le_rfl⟩-f ⟨0,by exact (show (0:ℝ≥0) ≤ T from bot_le)⟩) by dsimp [y]; ring] at h ⊢
  refine h.trans ?_
  rw [mul_assoc,← hr]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_unitModulus_le hHT hp dist_nonneg) hB

/-- The large modulus event is covered by bad pins and bad centered slab
paths. The comparison allows the full grid to extend past the window. -/
theorem measure_airyRankedModulusBad_le_of_grid {n m k : ℕ} (hk : k ≤ n+1)
    (i : Fin k) {T : ℝ≥0} (hT : 0 < T) {t H A B D b : ℝ}
    (ht : t ≤ ((m+1:ℕ):ℝ)*(T:ℝ)) (hH : ((m+1:ℕ):ℝ)*(T:ℝ) ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hGauge : ∀ r ∈ Ioc (0:ℝ) H, airyWindowModulus H r ≤ D*dvCriticalModulus r)
    (hb : 3*(2*H*sqrt H+2*(A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ)))/sqrt (T:ℝ)+B)*D ≤ b) :
    parabolicAiryRankedPathLaw (airyRankedModulusBad i.val t b) ≤
      airyBridgeAiryExteriorLaw n (m+1) 0 T (airyBridgePinRigidityFailure 0 T A)+
      parabolicAiryRankedPathLaw
        {f | ∃ r : Fin (m+1), airyBridgeTopReadout hk T (airyBridgeSlabPaths n (m+1) 0 T f) r i ∈
          airyBridgeLocalModulusBad T (B*sqrt (T:ℝ))} := by
  let μ := parabolicAiryRankedPathLaw
  let F := airyBridgeAiryExterior n (m+1) 0 T
  let P := airyBridgePinRigidityFailure (n := n) (m := m+1) 0 T A
  let Q : Set (ℕ → C(ℝ,ℝ)) := {f | ∃ r : Fin (m+1),
    airyBridgeTopReadout hk T (airyBridgeSlabPaths n (m+1) 0 T f) r i ∈
      airyBridgeLocalModulusBad T (B*sqrt (T:ℝ))}
  let E := A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ))
  have hE : 0 ≤ E := by unfold E; positivity
  have hT0 := NNReal.coe_pos.mpr hT
  have hH₀ : 0 ≤ H := le_trans (by positivity) hH
  have hTH : (T:ℝ) ≤ H := by
    have hm : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
    have hmT : (T:ℝ) ≤ ((m+1:ℕ):ℝ)*(T:ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hT0.le
    exact hmT.trans hH
  have hSub : airyRankedModulusBad i.val t b ⊆ F ⁻¹' P ∪ Q := by
    rintro f ⟨s,hs,u,hu,hBad⟩
    by_contra hn
    have hP : F f ∉ P := fun h ↦ hn (Or.inl h)
    have hQ (r : Fin (m+1)) : airyBridgeTopReadout hk T (airyBridgeSlabPaths n (m+1) 0 T f) r i ∉
        airyBridgeLocalModulusBad T (B*sqrt (T:ℝ)) := fun h ↦ hn (Or.inr ⟨r,h⟩)
    let g (x : ℝ) := -(x^2)-airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)
    have hPin (r : Fin (m+2)) : |f i.val ((r.val:ℝ)*(T:ℝ))-g ((r.val:ℝ)*(T:ℝ))| ≤ E := by
      have h := airyBridgePinRigidity_le_of_notMem hP r (Fin.castLE hk i)
      simp only [F,airyBridgeAiryExterior,Fin.val_castLE,zero_add] at h
      convert h using 2; unfold g; ring
    have hLip (x : ℝ) (hx : x ∈ Icc (0:ℝ) (((m+1:ℕ):ℝ)*(T:ℝ)))
        (y : ℝ) (hy : y ∈ Icc (0:ℝ) (((m+1:ℕ):ℝ)*(T:ℝ))) :
        dist (g x) (g y) ≤ (2*H)*dist x y := by
      simp only [Real.dist_eq,g]
      rw [show -(x^2)-airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)-
        (-(y^2)-airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)) = (x-y)*(-(x+y)) by ring,
        abs_mul,abs_neg,abs_of_nonneg (add_nonneg hx.1 hy.1),mul_comm (2*H)]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2,hy.2]) (abs_nonneg _)
    have hSlab (r : Fin (m+1)) (v w : ℝ) (hv : v ∈ Icc 0 (T:ℝ)) (hw : w ∈ Icc 0 (T:ℝ)) :
        let a := (r.val:ℝ)*(T:ℝ)
        let b := ((r.val:ℝ)+1)*(T:ℝ)
        dist (f i.val (a+v)-airySlabChord T (f i.val a) (f i.val b) v)
          (f i.val (a+w)-airySlabChord T (f i.val a) (f i.val b) w) ≤
          B*airyWindowModulus H (dist v w) := by
      have h := airySlab_dist_sub_chord_le_of_good hT hTH hB (hQ r) v w hv hw
      simp only [airyBridgeTopReadout,airyBridgeSlabPaths,ContinuousMap.restrict_apply,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,Fin.val_castLE,zero_add,NNReal.coe_zero,add_zero,Real.coe_toNNReal _ hv.1,
        Real.coe_toNNReal _ hw.1] at h
      simpa only [add_mul,one_mul] using h
    have hsu := airyWindow_dist_le_of_slab_moduli m hT0 hH hE (show 0 ≤ 2*H by positivity) hB
      (f i.val) g hPin hLip hSlab s ⟨hs.1,hs.2.trans ht⟩ u ⟨hu.1,hu.2.trans ht⟩
    have hDist : dist s u ≤ H := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [hs.1,hu.2],by linarith [hs.2,hu.1]⟩
    by_cases hEq : s = u
    · subst u
      simp [dvCriticalModulus] at hBad
    have hG := hGauge _ ⟨dist_pos.mpr hEq,hDist⟩
    have hCoeff : 0 ≤ 3*(2*H*sqrt H+2*E/sqrt (T:ℝ)+B) := by positivity
    have hStep := mul_le_mul_of_nonneg_left hG hCoeff
    have hEnd := mul_le_mul_of_nonneg_right hb (sqrt_nonneg (dist s u*log (1+1/dist s u)))
    exact hBad.not_ge (hsu.trans (hStep.trans (by rw [← mul_assoc]; exact hEnd)))
  calc
    _ ≤ μ (F ⁻¹' P ∪ Q) := measure_mono hSub
    _ ≤ μ (F ⁻¹' P)+μ Q := measure_union_le _ _
    _ = _ := by rw [← Measure.map_apply (continuous_airyBridgeAiryExterior n (m+1) 0 T).measurable
      (measurableSet_airyBridgePinRigidityFailure 0 T A)]; rfl

end HalfSpaceKPZ.Polymer
