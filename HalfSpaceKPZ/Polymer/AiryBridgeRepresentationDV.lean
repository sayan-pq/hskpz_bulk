module

public import HalfSpaceKPZ.Polymer.AiryBridgeGridGibbs
public import HalfSpaceKPZ.Polymer.AiryBridgeLowerGood

/-! # The quantitative Airy bridge comparison on good exterior data -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem airyBridge_dv_lower_width_exp {K : ℝ} (hK : 0 < K) (γ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (hMesh : (T:ℝ) ≤ K^(-(2/3:ℝ)-γ)) :
    let δ := K^(-(1/3:ℝ)-γ/4)
    let w := δ/(2*K^(γ/12))
    Real.exp (-(w^2)/(4*(T:ℝ))) ≤ Real.exp (-(K^(γ/3))/64) := by
  intro δ w
  let A := K^(γ/12)
  have hA : 0 < A := Real.rpow_pos_of_pos hK _
  have hT' : (0:ℝ) < T := NNReal.coe_pos.mpr hT
  have hδ' : δ^2 = K^(-(2/3:ℝ)-γ/2) := by
    dsimp [δ]
    rw [sq,← Real.rpow_add hK]
    congr 1
    ring
  have hA' : A^2 = K^(γ/6) := by
    dsimp [A]
    rw [sq,← Real.rpow_add hK]
    congr 1
    ring
  have hRatio : K^(γ/3) ≤ δ^2/(A^2*(T:ℝ)) := by
    rw [le_div_iff₀ (by positivity),hδ',hA']
    calc
      _ ≤ K^(γ/3)*(K^(γ/6)*K^(-(2/3:ℝ)-γ)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hK,← Real.rpow_add hK]; congr 1; ring
  apply Real.exp_le_exp.mpr
  have he : w^2/(4*(T:ℝ)) = δ^2/(A^2*(T:ℝ))/16 := by
    change (δ/(2*A))^2/(4*(T:ℝ)) = _
    field_simp
    ring
  rw [neg_div,he,neg_div,neg_le_neg_iff]
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num :
    (16:ℝ) ≤ 64)).trans (div_le_div_of_nonneg_right hRatio (by norm_num))

/-- The TV bound on the grid with the upper and lower conditional bridge
errors both evaluated at the scales of DV Theorem 7.2. -/
theorem airyBridge_etvDist_airy_le_of_good_exterior {n m k : ℕ}
    (hk₀ : 0 < k) (hk : k ≤ n+1) (a : ℝ)
    (γ : ℝ) {T : ℝ≥0} (hT : 0 < T) (hMesh : (T:ℝ) ≤ (k:ℝ)^(-(2/3:ℝ)-γ))
    (pairs : ℕ) (hPairs : 0 < pairs) (u : Fin (n+1)) (hu : k-1+4*pairs ≤ u.val)
    (hSpan : ((4*pairs:ℕ):ℝ) ≤ (k:ℝ)^(γ/12))
    (wallLevel : ℝ)
    {B : Set (AiryBridgeExterior n (m+1))} (mB : MeasurableSet B)
    (hSmall : ∀ z ∉ B, z ∉ airyBridgeLargeComponentEvent (5*(k:ℝ)^(-(1/3:ℝ)-γ/4)) pairs)
    (hWall : ∀ z ∉ B, z ∉ airyBridgeWallAbove a T wallLevel)
    (hAnchor : ∀ z ∉ B, ∀ t : Fin (m+2),
      wallLevel+(T:ℝ)^2+((n+1-u.val:ℕ):ℝ)*((k:ℝ)^(-(1/3:ℝ)-γ/4)/(k:ℝ)^(γ/12)) ≤
        z.1 t u+(a+t.val*(T:ℝ))^2) :
    let δ := (k:ℝ)^(-(1/3:ℝ)-γ/4)
    let ν := airyBridgeAiryExteriorLaw n (m+1) a T
    let q := (((m+1)*(n+1):ℕ):ℝ≥0∞)*
      (ENNReal.ofReal ((k:ℝ)^(γ/12))*(4*ENNReal.ofReal (Real.exp (-((k:ℝ)^(γ/3))/64))))
    etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map (airyBridgeTopReadout hk T ∘ Prod.snd))
      (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hk T ∘ airyBridgeSlabPaths n (m+1) a T))
      ≤ 6*ν B+4*q := by
  intro δ ν q
  let A := (k:ℝ)^(γ/12)
  let w := δ/(2*A)
  let cut (z : AiryBridgeExterior n (m+1)) :=
    airyBridgeChooseCut (4*δ) (airyBridgeLowerCutCandidates k u) z.1
  have mc : Measurable cut := (measurable_airyBridgeChooseCut _ _).comp measurable_fst
  have hK : (0:ℝ) < k := Nat.cast_pos.mpr hk₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hK _
  have hA : 0 < A := Real.rpow_pos_of_pos hK _
  have hA₁ : 1 ≤ A := le_trans (by exact_mod_cast (show 1 ≤ 4*pairs by omega)) hSpan
  have hw : 0 < w := div_pos hδ (by positivity)
  have hWidth : 2*w = δ/A := by dsimp [w]; field_simp
  have hScale : ((4*pairs:ℕ):ℝ)*(2*w) ≤ δ := by
    rw [hWidth]
    have hs : ((4*pairs:ℕ):ℝ) ≤ A := hSpan
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by field_simp)
  let U := airyBridgeLowerClearanceFailure T δ cut
  have hChosen (z : AiryBridgeExterior n (m+1)) (hz : z ∉ B) (r : Fin (m+1)) :
      ∃ i : Fin n, k ≤ i.succ.val ∧ i.succ ≤ u ∧ ¬ airyBridgeCloseEdge (4*δ) z.1 r i ∧
        cut z r = i.succ :=
    airyBridgeChooseCut_of_small_components hδ.le k pairs hk₀ u hu z (hSmall z hz) r
  have hTop (z : AiryBridgeExterior n (m+1)) (hz : z ∉ B) (r : Fin (m+1)) : k ≤ (cut z r).val := by
    obtain ⟨i,hi,_,_,he⟩ := hChosen z hz r
    rwa [he]
  have hWide (z : AiryBridgeExterior n (m+1)) (hz : z ∉ B) (r : Fin (m+1)) (i : Fin n)
      (hc : i.succ = cut z r) : i.succ ≤ u ∧ ¬ airyBridgeCloseEdge (4*δ) z.1 r i := by
    obtain ⟨j,_,hj,hw,he⟩ := hChosen z hz r
    have hEq : i = j := Fin.succ_injective _ (hc.trans he)
    rw [hEq]
    exact ⟨hj,hw⟩
  have hCut (z : AiryBridgeExterior n (m+1)) (hz : z ∉ B) (r : Fin (m+1)) (i : Fin n)
      (hc : i.succ = cut z r) : ¬ airyBridgeCloseEdge δ z.1 r i := by
    intro h
    apply (hWide z hz r i hc).2
    rcases h with h | h
    · exact Or.inl (h.trans (by linarith))
    · exact Or.inr (h.trans (by linarith))
  have hSize (z : AiryBridgeExterior n (m+1)) (hz : z ∉ B) (r : Fin (m+1)) (l u : Fin (n+1))
      (hs : airyBridgeSameComponent δ z.1 r l u) : ((u.val-l.val+1:ℕ):ℝ) ≤ A := by
    by_contra! h
    have hSpan' : 4*pairs < u.val-l.val+1 := by exact_mod_cast hSpan.trans_lt h
    have hlu : l.val+4*pairs ≤ u.val := by omega
    apply hSmall z hz
    refine ⟨r,l,u,hlu,fun j h₀ h₁ ↦ ?_⟩
    rcases hs j h₀ h₁ with hj | hj
    · exact Or.inl (hj.trans (by linarith))
    · exact Or.inr (hj.trans (by linarith))
  have hLift : ∀ᵐ z ∂ν, z ∉ B → ∀ (r : Fin (m+1)) (i : Fin n), i.succ = cut z r →
      airyBridgeLowerLiftReady T δ w (4*pairs) z r i := by
    filter_upwards [ae_airyBridgeAiryExteriorLaw_antitone n (m+1) a T,
      ae_airyBridgeAiryExteriorLaw_wall_endpoint_order n (m+1) a T] with z hPins hzOrder
    intro hz r i hc
    let t := a+r.val*(T:ℝ)
    have ht : a+((r.succ.val:ℕ):ℝ)*(T:ℝ) = t+(T:ℝ) := by simp only [t, Fin.val_succ]; push_cast; ring
    obtain ⟨hu',hWide'⟩ := hWide z hz r i hc
    refine airyBridgeLowerLiftReady_of_wall_and_anchor hδ.le pairs z r i u hu' hPins hWide' (hSmall z hz)
      (wallLevel-t^2+(T:ℝ)^2) (wallLevel-(t+(T:ℝ))^2+(T:ℝ)^2)
      (hzOrder r).1 (hzOrder r).2 ?_ ?_ ?_
    · intro s hs
      apply le_bridgePinLine_of_parabolic_ceiling hT t wallLevel hs
      exact le_of_not_gt (fun h ↦ hWall z hz ⟨r,s,hs,h⟩)
    · have h := hAnchor z hz r.castSucc
      simp only [Fin.val_castSucc] at h
      rw [hWidth]
      dsimp [t]
      linarith
    · have h := hAnchor z hz r.succ
      rw [ht] at h
      rw [hWidth]
      linarith
  have hLower := measure_airyHybridBridgeKernel_clearance_average_le hT δ hw
    (by omega : 0 < 4*pairs) hScale mc ν
    (ae_airyBridgeAiryExteriorLaw_strictAnti n (m+1) a T)
    (ae_airyBridgeAiryExteriorLaw_full_ne_zero n (m+1) a hT) mB hLift
  have hLower' : (ν ⊗ₘ airyHybridBridgeKernel hT δ mc) U ≤ ν B+q := by
    refine hLower.trans ?_
    dsimp only [q]
    have hExp := airyBridge_dv_lower_width_exp hK γ hT hMesh
    dsimp only at hExp
    have he : Real.exp (-(w^2)/(4*(T:ℝ))) ≤ Real.exp (-((k:ℝ)^(γ/3))/64) := hExp
    have ha₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal A := ENNReal.one_le_ofReal.mpr hA₁
    have hTerm : 2*ENNReal.ofReal (Real.exp (-(w^2)/(4*(T:ℝ)))) ≤
        ENNReal.ofReal A*(4*ENNReal.ofReal (Real.exp (-((k:ℝ)^(γ/3))/64))) := calc
      2*ENNReal.ofReal (Real.exp (-(w^2)/(4*(T:ℝ)))) ≤
          4*ENNReal.ofReal (Real.exp (-((k:ℝ)^(γ/3))/64)) := by gcongr; norm_num
      _ ≤ ENNReal.ofReal A*(4*ENNReal.ofReal (Real.exp (-((k:ℝ)^(γ/3))/64))) :=
        le_mul_of_one_le_left' ha₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTerm zero_le)
  have hClear (p : AiryBridgeJoint n (m+1)) (hp : p ∉ U) (r : Fin (m+1)) (i : Fin n)
      (hc : i.succ = cut p.1 r) (s : ℝ≥0) (hs : s ≤ T) :
      p.2 r i.succ s ≤ bridgePinLine T (p.1.1 r.castSucc i.castSucc) (p.1.1 r.succ i.castSucc) s-δ :=
    le_of_not_gt fun h ↦ hp ⟨r,i,hc,s,hs,h⟩
  have hCompare := airyBridge_etvDist_airy_le_dv_upper hk a hK γ hT hMesh mc mB hTop hCut hSize U hClear
  exact hCompare.trans <| (by gcongr : 2*(ν B+(ν B+q+(ν ⊗ₘ airyHybridBridgeKernel hT δ mc) U)) ≤
    2*(ν B+(ν B+q+(ν B+q)))).trans_eq (by ring)

end HalfSpaceKPZ.Polymer
