module

public import HalfSpaceKPZ.Polymer.AiryBridgeLowerClearance
public import HalfSpaceKPZ.Polymer.AiryBridgeComponentTail
public import HalfSpaceKPZ.Polymer.AiryShortWindowRankTail

/-! # Good exterior data for the lower bridge lift -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The cut candidates whose lower rank is at most the anchor and at
least the number of ranks to be observed. -/
@[expose] def airyBridgeLowerCutCandidates {n : ℕ} (k : ℕ) (u : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ k ≤ i.val+1 ∧ i.val < u.val)

theorem airyBridgeChooseCut_of_small_components {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (k pairs : ℕ) (hk : 0 < k) (u : Fin (n+1)) (hu : k-1+4*pairs ≤ u.val)
    (z : AiryBridgeExterior n m)
    (hz : z ∉ airyBridgeLargeComponentEvent (5*δ) pairs) (r : Fin m) :
    ∃ i : Fin n, k ≤ i.succ.val ∧ i.succ ≤ u ∧ ¬ airyBridgeCloseEdge (4*δ) z.1 r i ∧
      airyBridgeChooseCut (4*δ) (airyBridgeLowerCutCandidates k u) z.1 r = i.succ := by
  let l : Fin (n+1) := ⟨k-1, by have := u.isLt; omega⟩
  have hlu : l ≤ u := by change k-1 ≤ u.val; omega
  have hSep : ¬ airyBridgeSameComponent (4*δ) z.1 r l u := by
    intro h
    apply hz
    refine ⟨r,l,u,hu,fun a ha hb ↦ ?_⟩
    rcases h a ha hb with h | h
    · exact Or.inl (h.trans (by linarith))
    · exact Or.inr (h.trans (by linarith))
  obtain ⟨i,hi,hj,he⟩ := exists_airyBridgeWideCut_of_not_sameComponent (4*δ) z.1 r l u hlu hSep
  have hMem : i ∈ airyBridgeLowerCutCandidates k u := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by change k-1 ≤ i.val at hi; omega⟩
  obtain ⟨j,hj',hw,hcut⟩ := airyBridgeChooseCut_spec (4*δ) (airyBridgeLowerCutCandidates k u)
    z.1 r ⟨i,hMem,he⟩
  have h := (Finset.mem_filter.mp hj').2
  exact ⟨j,h.1,Nat.succ_le_of_lt h.2,hw,hcut⟩

private theorem airyBridgePinsFromWall_no_run {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (pairs : ℕ) (z : AiryBridgeExterior n m)
    (hz : z ∉ airyBridgeLargeComponentEvent (5*δ) pairs) (r : Fin m)
    (t : Fin (m+1)) (ht : t = r.castSucc ∨ t = r.succ) (hAnti : Antitone (z.1 t))
    (j : ℕ) (hj : 0 < j) (hEnd : j+4*pairs ≤ n+1) :
    ∃ u, j ≤ u ∧ u < j+4*pairs ∧ δ <
      airyBridgePinsFromWall (z.1 t) (u+1)-airyBridgePinsFromWall (z.1 t) u := by
  by_contra! h
  let l : Fin (n+1) := ⟨n+1-(j+4*pairs), by omega⟩
  let u : Fin (n+1) := ⟨n+1-j, by omega⟩
  have hl : l.val+4*pairs = u.val := by dsimp [l,u]; omega
  have hlu : l.val ≤ u.val := by omega
  apply hz
  refine ⟨r,l,u,hl.le,fun i hi hu ↦ ?_⟩
  rw [min_eq_left hlu] at hi
  rw [max_eq_right hlu] at hu
  have hil : n+1-(j+4*pairs) ≤ i.val := hi
  have hiu : i.val < n+1-j := hu
  have hin := i.isLt
  have hj' : j ≤ n-i.val := by omega
  have hu' : n-i.val < j+4*pairs := by omega
  have hL : airyBridgePinsFromWall (z.1 t) (n-i.val+1) = z.1 t i.castSucc := by
    apply congrArg (z.1 t)
    apply Fin.ext
    change min n (n+1-(n-i.val+1)) = i.val
    rw [min_eq_right (by omega)]
    omega
  have hR : airyBridgePinsFromWall (z.1 t) (n-i.val) = z.1 t i.succ := by
    apply congrArg (z.1 t)
    apply Fin.ext
    change min n (n+1-(n-i.val)) = i.val+1
    rw [min_eq_right (by omega)]
    omega
  have hGap := h (n-i.val) hj' hu'
  rw [hL,hR] at hGap
  have hAbs : |z.1 t i.castSucc-z.1 t i.succ| ≤ 5*δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hAnti (Fin.castSucc_le_succ i)))]
    linarith
  rcases ht with rfl | rfl
  · exact Or.inl hAbs
  · exact Or.inr hAbs

/-- The size bound on both endpoint components and a wide cut turn the
geometric wall and anchor bounds into the lift hypotheses. -/
theorem airyBridgeLowerLiftReady_of_wall_and_anchor {n m : ℕ}
    {T : ℝ≥0} {δ w : ℝ} (hδ : 0 ≤ δ) (pairs : ℕ) (z : AiryBridgeExterior n m)
    (r : Fin m) (i : Fin n) (u : Fin (n+1)) (hu : i.succ ≤ u)
    (hPins : ∀ t, Antitone (z.1 t))
    (hWide : ¬ airyBridgeCloseEdge (4*δ) z.1 r i)
    (hSmall : z ∉ airyBridgeLargeComponentEvent (5*δ) pairs)
    (floor₀ floor₁ : ℝ)
    (hWall₀ : z.2 r 0 < z.1 r.castSucc (Fin.last n))
    (hWall₁ : z.2 r T < z.1 r.succ (Fin.last n))
    (hWall : ∀ s ≤ T, z.2 r s ≤ bridgePinLine T floor₀ floor₁ s)
    (hAnchor₀ : floor₀+((n+1-u.val:ℕ):ℝ)*(2*w) ≤ z.1 r.castSucc u)
    (hAnchor₁ : floor₁+((n+1-u.val:ℕ):ℝ)*(2*w) ≤ z.1 r.succ u) :
    airyBridgeLowerLiftReady T δ w (4*pairs) z r i := by
  let d := n-i.succ.val
  let A := n+1-u.val
  have hA : 0 < A := Nat.sub_pos_of_lt u.isLt
  have hAD : A ≤ d+1 := by have := u.isLt; change i.val+1 ≤ u.val at hu; dsimp [A,d]; omega
  have hAt (t : Fin (m+1)) : airyBridgePinsFromWall (z.1 t) A = z.1 t u := by
    convert airyBridgePinsFromWall_atCut (z.1 t) u using 2
    have := u.isLt
    dsimp [A]
    omega
  refine ⟨hWall₀,hWall₁,floor₀,floor₁,A,hA,hAD,hWall,
    by simpa only [hAt] using hAnchor₀, by simpa only [hAt] using hAnchor₁, ?_, ?_, ?_, ?_⟩
  · intro j hj he
    exact airyBridgePinsFromWall_no_run hδ pairs z hSmall r r.castSucc (.inl rfl)
      (hPins _) j hj (he.trans (Nat.succ_le_succ (Nat.sub_le _ _)))
  · intro j hj he
    exact airyBridgePinsFromWall_no_run hδ pairs z hSmall r r.succ (.inr rfl)
      (hPins _) j hj (he.trans (Nat.succ_le_succ (Nat.sub_le _ _)))
  · have h₀ := fun h ↦ hWide (Or.inl h)
    rw [airyBridgePinsFromWall_aboveCut _ i, airyBridgePinsFromWall_atCut _ i.succ]
    have h := lt_of_not_ge h₀
    rw [abs_of_nonneg (sub_nonneg.mpr (hPins _ (Fin.castSucc_le_succ i)))] at h
    exact h.le
  · have h₁ := fun h ↦ hWide (Or.inr h)
    rw [airyBridgePinsFromWall_aboveCut _ i, airyBridgePinsFromWall_atCut _ i.succ]
    have h := lt_of_not_ge h₁
    rw [abs_of_nonneg (sub_nonneg.mpr (hPins _ (Fin.castSucc_le_succ i)))] at h
    exact h.le

/-- A restored upper wall bound gives an affine upper bound on that wall
throughout the slab, with a quadratic allowance for its curvature. -/
theorem le_bridgePinLine_of_parabolic_ceiling {T : ℝ≥0} (hT : 0 < T) (a b : ℝ)
    {s : ℝ≥0} (hs : s ≤ T) {v : ℝ} (hv : v+(a+(s:ℝ))^2 ≤ b) :
    v ≤ bridgePinLine T (b-a^2+(T:ℝ)^2) (b-(a+(T:ℝ))^2+(T:ℝ)^2) s := by
  have hTp : (0:ℝ) < T := NNReal.coe_pos.mpr hT
  have hsp : (s:ℝ) ≤ T := hs
  have he : bridgePinLine T (b-a^2+(T:ℝ)^2) (b-(a+(T:ℝ))^2+(T:ℝ)^2) s =
      b-(a+(s:ℝ))^2+((T:ℝ)^2-(s:ℝ)*((T:ℝ)-(s:ℝ))) := by
    unfold bridgePinLine
    field_simp [hTp.ne']
    ring
  have hExtra : 0 ≤ (T:ℝ)^2-(s:ℝ)*((T:ℝ)-(s:ℝ)) := by
    rw [sub_nonneg]
    calc
      _ ≤ (s:ℝ)*(T:ℝ) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ _ := by rw [pow_two]; gcongr
  rw [he]
  linarith only [hv,hExtra]

/-- The restored lower wall exceeds the prescribed level on a slab. -/
@[expose] def airyBridgeWallAbove {n m : ℕ} (a : ℝ) (T : ℝ≥0) (b : ℝ) :
    Set (AiryBridgeExterior n m) :=
  {z | ∃ (r : Fin m) (s : ℝ≥0), s ≤ T ∧ b < z.2 r s+(a+r.val*(T:ℝ)+(s:ℝ))^2}

theorem measurableSet_airyBridgeWallAbove {n m : ℕ} (a : ℝ) (T : ℝ≥0) (b : ℝ) :
    MeasurableSet (airyBridgeWallAbove (n := n) (m := m) a T b) := by
  let p (r : Fin m) : C(ℝ≥0,ℝ) :=
    ⟨fun s ↦ (a+r.val*(T:ℝ)+(s:ℝ))^2, (continuous_const.add NNReal.continuous_coe).pow 2⟩
  let F (r : Fin m) (z : AiryBridgeExterior n m) := z.2 r+p r
  have hF (r : Fin m) : Continuous (F r) := ((continuous_apply r).comp continuous_snd).add continuous_const
  have he : (airyBridgeWallAbove (n := n) (m := m) a T b)ᶜ = ⋂ r,
      F r ⁻¹' {f : C(ℝ≥0,ℝ) | MapsTo f (Iic T) (Iic b)} := by
    ext z
    simp only [airyBridgeWallAbove, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and,
      not_lt, mem_iInter, Set.mem_preimage, MapsTo, mem_Iic, F, add_apply, p, ContinuousMap.coe_mk]
  apply MeasurableSet.of_compl
  rw [he]
  exact MeasurableSet.iInter fun r ↦ ((ContinuousMap.isClosed_setOfPred_mapsTo
    (isClosed_Iic (a := b)) (Iic T)).preimage (hF r)).measurableSet

theorem exists_airyBridgeAiryExteriorLaw_wallAbove_le {lo : ℝ}
    (hlo : 0 < lo) (hlo' : lo < airyClassicalRankConstant) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ a : ℝ, ∀ T : ℝ≥0, T ≤ 1 →
      airyBridgeAiryExteriorLaw n m a T
          (airyBridgeWallAbove a T (-lo*((n+2:ℕ):ℝ)^(2/3:ℝ))) ≤
        (m:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-d*((n+2:ℕ):ℝ))) := by
  obtain ⟨d,hd,h⟩ := exists_parabolicAiryRankedPathLaw_shortWindow_upper_tail hlo hlo'
  refine ⟨d,hd,?_⟩
  have ht : Tendsto (fun n : ℕ ↦ n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id
  filter_upwards [ht.eventually h] with n hn
  intro m a T hT
  let b := -lo*((n+2:ℕ):ℝ)^(2/3:ℝ)
  let F := airyBridgeAiryExterior n m a T
  let ν := parabolicAiryRankedPathLaw
  let t (r : Fin m) := a+r.val*(T:ℝ)
  let E (r : Fin m) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | ∃ s ∈ Icc (t r) (t r+1), b < f (n+1) s+s^2}
  have hSub : F ⁻¹' airyBridgeWallAbove a T b ⊆ ⋃ r, E r := by
    rintro f ⟨r,s,hs,h⟩
    refine mem_iUnion.mpr ⟨r,t r+(s:ℝ),⟨by linarith [show (0:ℝ) ≤ s from NNReal.coe_nonneg s],?_⟩,h⟩
    have hT' : (T:ℝ) ≤ 1 := hT
    have hs' : (s:ℝ) ≤ T := hs
    linarith
  change (ν.map F) (airyBridgeWallAbove a T b) ≤ _
  rw [Measure.map_apply (continuous_airyBridgeAiryExterior n m a T).measurable
    (measurableSet_airyBridgeWallAbove a T b)]
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun r _ ↦ hn (t r)).trans_eq (by simp [add_assoc])

theorem ae_airyBridgeAiryExteriorLaw_wall_endpoint_order (n m : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂airyBridgeAiryExteriorLaw n m a T, ∀ r : Fin m,
      z.2 r 0 < z.1 r.castSucc (Fin.last n) ∧ z.2 r T < z.1 r.succ (Fin.last n) := by
  let E : Set (AiryBridgeExterior n m) := {z | ∀ r : Fin m,
    z.2 r 0 < z.1 r.castSucc (Fin.last n) ∧ z.2 r T < z.1 r.succ (Fin.last n)}
  have mE : MeasurableSet E := by
    have he : E = ⋂ r : Fin m, {z | z.2 r 0 < z.1 r.castSucc (Fin.last n) ∧
        z.2 r T < z.1 r.succ (Fin.last n)} := by ext z; simp [E]
    rw [he]
    refine MeasurableSet.iInter fun r ↦ ?_
    have mw : Measurable (fun z : AiryBridgeExterior n m ↦ z.2 r) :=
      (measurable_pi_apply r).comp measurable_snd
    have mp (t : Fin (m+1)) : Measurable (fun z : AiryBridgeExterior n m ↦ z.1 t (Fin.last n)) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply t).comp measurable_fst)
    exact (measurableSet_lt ((ContinuousMap.measurable_eval 0).comp mw) (mp r.castSucc)).inter
      (measurableSet_lt ((ContinuousMap.measurable_eval T).comp mw) (mp r.succ))
  apply (ae_map_iff (continuous_airyBridgeAiryExterior n m a T).measurable.aemeasurable mE).2
  filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf
  intro r
  have h₀ := hf (a+r.val*(T:ℝ)) (show n < n+1 from Nat.lt_succ_self n)
  have h₁ := hf (a+r.val*(T:ℝ)+(T:ℝ)) (show n < n+1 from Nat.lt_succ_self n)
  have htime : a+((r.val+1:ℕ):ℝ)*(T:ℝ) = a+r.val*(T:ℝ)+(T:ℝ) := by push_cast; ring
  constructor
  · simpa only [airyBridgeAiryExterior, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      NNReal.coe_zero, add_zero, Fin.val_last, Fin.val_castSucc] using h₀
  · simpa only [airyBridgeAiryExterior, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Fin.val_last, Fin.val_succ, htime] using h₁

end HalfSpaceKPZ.Polymer
