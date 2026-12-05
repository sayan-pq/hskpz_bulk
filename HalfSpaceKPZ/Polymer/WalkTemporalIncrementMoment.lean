module

public import HalfSpaceKPZ.Polymer.WalkPrefixIncrementMoment

/-! # Common and newly admitted marks in a terminal time increment -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem foldl_departure_time_le (v : List Site) (s t : ℤ)
    (hs : s ≤ t) (hv : ∀ x ∈ v, time x ≤ t) : v.foldl (fun _ x ↦ time x) s ≤ t := by
  induction v generalizing s with
  | nil => exact hs
  | cons x v ih =>
    rw [List.foldl_cons]
    exact ih (time x) (hv x (by simp)) (fun y hy ↦ hv y (by simp [hy]))

/-- For an ordered tuple in the earlier window, the final gap increases by
exactly the terminal time displacement. -/
theorem terminal_markGap_add_of_mem_earlier {kind : WalkKind} {p q q' : Site} {k u : ℕ}
    (hpq : time p ≤ time q) (ht : time q' = time q+2*(u:ℤ)) {v : Fin k → Site}
    (hv : v ∈ walkKernelTuples kind p q k) :
    markGap (time p) (time q') v (Fin.last k) = markGap (time p) (time q) v (Fin.last k)+2*u := by
  rw [last_markGap,last_markGap,ht]
  have hLast : (List.ofFn v).foldl (fun _ x ↦ time x) (time p) ≤ time q :=
    foldl_departure_time_le _ _ _ hpq (fun x hx ↦ by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact ((mem_walkKernelTuples.mp hv).2.2 j).2.1.le)
  omega

/-- On common tuples, a terminal time displacement appears only in the
duration of the normalized last transition. -/
theorem scaled_walkTupleKernel_sub_terminal_time {k N u : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q q' : Site} (hpq : time p ≤ time q)
    (ht : time q' = time q+2*(u:ℤ)) (hx : position q' = position q)
    {v : Fin k → Site} (hv : v ∈ walkKernelTuples kind p q k) :
    let d := markGap (time p) (time q) v
    let x : Fin (k+1) → ℤ := Fin.cons (position p) (fun e ↦ position (v e))
    let K := walkEndpointTransition kind m
    (noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v) =
      (sqrt N/2) * (bulkWalkNoiseCoefficient N)^k *
        (∏ e : Fin k, walkModelTransition kind m (d e.castSucc) (x e.castSucc) (x e.succ)) *
        (K (d (Fin.last k)+2*u) (x (Fin.last k)) (position q)-
          K (d (Fin.last k)) (x (Fin.last k)) (position q)) := by
  rw [scaled_walkTupleKernel_sub_terminal hN,terminal_markGap_add_of_mem_earlier hpq ht hv,hx]

/-- The marked-chain majorant for coefficients with a specified last
transition. This applies to a difference or to a single new coefficient. -/
theorem sum_factoredWalkTerminalCoefficients_le {k N : ℕ}
    (kind : WalkKind) (m : ℝ) {p q : Site} (hpq : time p ≤ time q)
    {b : ℝ} (hb : 0 ≤ b) (V : Finset (Fin k → Site)) (hV : V ⊆ walkKernelTuples kind p q k)
    (F : (Fin k → Site) → ℝ) (J : ℕ → ℤ → ℝ)
    (hF : ∀ v ∈ V,
      let d := markGap (time p) (time q) v
      let x : Fin (k+1) → ℤ := Fin.cons (position p) (fun e ↦ position (v e))
      (F v)^2 ≤ ((sqrt N/2)*(bulkWalkNoiseCoefficient N)^k *
        (∏ e : Fin k, walkModelTransition kind m (d e.castSucc) (x e.castSucc) (x e.succ)) *
        J (d (Fin.last k)) (x (Fin.last k)))^2) :
    let S := (robinDepartureUniverse p q).image position
    let W (_ : Fin k) (_ : ℤ) := b*(bulkWalkNoiseCoefficient N)^2
    b^k * (∑ v ∈ V, (F v)^2) ≤
      ((N:ℝ)/4) * ∑ d ∈ robinFixedLengthGaps k (stepCount p q), ∑ z : Fin k → ↥S,
        markedKernelChain (fun e x y ↦ if e = Fin.last k then (J (d e) x)^2
          else (walkModelTransition kind m (d e) x y)^2) W
          (position p) (position q) (fun i ↦ (z i).val) := by
  classical
  intro S W
  let D := robinFixedLengthGaps k (stepCount p q)
  let R (e : Fin (k+1)) (d : ℕ) (x y : ℤ) :=
    if e = Fin.last k then (J d x)^2 else (walkModelTransition kind m d x y)^2
  have hD (v : Fin k → Site) (hv : v ∈ V) (d : Fin (k+1) → Fin (stepCount p q+1))
      (hd : ∀ e, (d e:ℕ) = markGap (time p) (time q) v e) : d ∈ D := by
    obtain ⟨_,horder,hwin⟩ := mem_walkKernelTuples.mp (hV hv)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp_rw [hd]
    exact sum_markGap hpq horder (fun j ↦ ⟨(hwin j).1,(hwin j).2.1⟩)
  have hR (e d i j) : 0 ≤ R e d i j := by unfold R; split <;> positivity
  have hW (e i) : 0 ≤ W e i := by unfold W; positivity
  have hSum := sum_walkMarkChains_le kind hpq V hV D hD R W hR hW
  rw [Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hSum (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ (mul_le_mul_of_nonneg_left (hF v hv) (pow_nonneg hb _)).trans_eq ?_
  unfold markedKernelChain
  dsimp only
  rw [Fin.prod_univ_castSucc]
  simp only [R,Fin.castSucc_ne_last,ite_false,ite_true,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last,
    W,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hx : ∀ e : Fin (k+1),
      Fin.cons (α := fun _ ↦ ℤ) (position p) (Fin.snoc (fun j ↦ position (v j)) (position q)) e.castSucc =
        Fin.cons (α := fun _ ↦ ℤ) (position p) (fun j ↦ position (v j)) e := by
    intro e
    refine Fin.cases rfl (fun j ↦ ?_) e
    simp [Fin.castSucc_succ]
  simp_rw [hx]
  simp only [mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg (α := ℝ) N),← Finset.prod_pow,← pow_mul,mul_comm k 2]
  ring

theorem walkKernelTuples_mono_of_end_time_le (kind : WalkKind) {p q q' : Site}
    (ht : time q ≤ time q') (k : ℕ) : walkKernelTuples kind p q k ⊆ walkKernelTuples kind p q' k := by
  intro v hv
  obtain ⟨hU,hOrder,hWindow⟩ := mem_walkKernelTuples.mp hv
  refine mem_walkKernelTuples.mpr ⟨fun j ↦ robinDepartureUniverse_mono_of_end_time_le p ht (hU j),hOrder,?_⟩
  intro j
  exact ⟨(hWindow j).1,(hWindow j).2.1.trans_le ht,(hWindow j).2.2⟩

/-- A tuple newly admitted by a later terminal time has a short final leg. -/
theorem terminal_markGap_le_of_mem_later {kind : WalkKind} {p q q' : Site} {k : ℕ}
    (hpq : time p ≤ time q) (ht : time q ≤ time q') {v : Fin k → Site}
    (hv : v ∈ walkKernelTuples kind p q' k) (hnv : v ∉ walkKernelTuples kind p q k) :
    markGap (time p) (time q') v (Fin.last k) ≤ (time q'-time q).toNat := by
  obtain ⟨hU,hOrder,hWin⟩ := mem_walkKernelTuples.mp hv
  have hLater : ∃ j, time q ≤ time (v j) := by
    by_contra! hw
    apply hnv
    refine mem_walkKernelTuples.mpr ⟨?_,hOrder,fun j ↦ ⟨(hWin j).1,hw j,(hWin j).2.2⟩⟩
    intro j
    rw [robinDepartureUniverse_eq_filter_of_end_time_le p hpq ht]
    exact Finset.mem_filter.mpr ⟨hU j,hw j⟩
  rcases k with _|k
  · obtain ⟨j,_⟩ := hLater
    exact Fin.elim0 j
  · obtain ⟨j,hj⟩ := hLater
    have hLast : time q ≤ time (v (Fin.last k)) :=
      hj.trans (hOrder.monotone (Fin.le_last j))
    unfold markGap markTimes
    simp only [← Fin.succ_last,Fin.castSucc_succ,Fin.cons_succ,Fin.snoc_castSucc]
    rw [Fin.succ_last,Fin.snoc_last]
    exact Int.toNat_le_toNat (sub_le_sub_left hLast _)

private theorem walkConstrainedPrefix_eq_zero_of_not_subset (kind : WalkKind) (mean : Site → ℝ)
    (p q : Site) (M : Finset Site) (hM : ¬ M ⊆ robinDepartureUniverse p q) :
    walkConstrainedPrefix kind mean p q M = 0 := by
  unfold walkConstrainedPrefix
  apply Finset.sum_eq_zero
  intro w _
  exact ite_eq_right (fun hw ↦ hM (hw.trans (departures_subset_robinDepartureUniverse p q w)))

private theorem sum_walkKernelTuples_sub_later_eq_markSets {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q q' : Site} (hpq : time p ≤ time q) (ht : time q ≤ time q') :
    let a (b : Site) (M : Finset Site) := walkModelEndpointFactor N kind b *
      bulkWalkNoiseCoefficient N^k * walkConstrainedPrefix kind (walkModelMean kind m) p b M
    (∑ M ∈ ((robinDepartureUniverse p q').powersetCard k).filter
      (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), (a q' M-a q M)^2) =
    ∑ v ∈ walkKernelTuples kind p q' k,
      ((noiseCellCoefficient N)^k *
        (walkTupleKernel N kind m p q' v-if v ∈ walkKernelTuples kind p q k then
          walkTupleKernel N kind m p q v else 0))^2 := by
  classical
  intro a
  let V := walkKernelTuples kind p q' k
  let U := robinDepartureUniverse p q'
  let S := (U.powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)
  let M (v : Fin k → Site) := Finset.univ.image v
  have hpq' := hpq.trans ht
  have hMono (v : Fin k → Site) (hv : v ∈ V) := (mem_walkKernelTuples.mp hv).2.1
  have hInj : Set.InjOn M V := fun u hu v hv hEq ↦
    eq_of_ordered_siteFinsets_eq (hMono u hu) (hMono v hv) hEq
  have hImage : V.image M ⊆ S := by
    intro A hA
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hU,_,hWin⟩ := mem_walkKernelTuples.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro w hw
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      exact hU j
    · have hinj : Function.Injective v := fun _ _ h ↦ (hMono v hv).injective (congrArg time h)
      simp only [M,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    · intro w hw
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      exact (hWin j).2.2
  have hZero (A : Finset Site) (hA : A ∈ S) (hNot : A ∉ V.image M) (b : Site)
      (hp : time p ≤ time b) (hb : time b ≤ time q') : a b A = 0 := by
    by_contra hz
    have hNonzero : walkConstrainedPrefix kind (walkModelMean kind m) p b A ≠ 0 :=
      fun he ↦ hz (by simp [a,he])
    obtain ⟨hI,hWin⟩ := valid_departureMarks_of_walkConstrainedPrefix_ne_zero kind _ hp A hNonzero
    obtain ⟨hSub,hCard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
    obtain ⟨v,hOrder,hEq⟩ := exists_ordered_siteTuple_of_injOn_time A hCard hI
    have hv (j : Fin k) : v j ∈ A := hEq ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
    refine hNot (Finset.mem_image.mpr ⟨v,mem_walkKernelTuples.mpr ⟨fun j ↦ hSub (hv j),hOrder,?_⟩,hEq⟩)
    intro j
    obtain ⟨hl,hr⟩ := hWin _ (hv j)
    exact ⟨hl,hr.trans_le hb,(Finset.mem_filter.mp hA).2 _ (hv j)⟩
  have hZeroEarly (v : Fin k → Site) (hv : v ∈ V) (hn : v ∉ walkKernelTuples kind p q k) :
      a q (M v) = 0 := by
    by_contra hh
    have hNonzero : walkConstrainedPrefix kind (walkModelMean kind m) p q (M v) ≠ 0 :=
      fun he ↦ hh (by simp [a,he])
    obtain ⟨_,hsmall⟩ := valid_departureMarks_of_walkConstrainedPrefix_ne_zero kind _ hpq (M v) hNonzero
    have hsub : M v ⊆ robinDepartureUniverse p q := by
      by_contra hs
      exact hNonzero (walkConstrainedPrefix_eq_zero_of_not_subset kind _ p q (M v) hs)
    apply hn
    refine mem_walkKernelTuples.mpr ⟨fun j ↦ hsub (Finset.mem_image_of_mem v (Finset.mem_univ j)),
      hMono v hv,?_⟩
    intro j
    obtain ⟨hl,hr⟩ := hsmall _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
    exact ⟨hl,hr,((mem_walkKernelTuples.mp hv).2.2 j).2.2⟩
  change (∑ A ∈ S, (a q' A-a q A)^2) = ∑ v ∈ V, _
  calc
    _ = ∑ A ∈ V.image M, (a q' A-a q A)^2 := by
      symm
      refine Finset.sum_subset hImage fun A hA hNot ↦ ?_
      simp [hZero A hA hNot q' hpq' le_rfl,hZero A hA hNot q hpq ht]
    _ = _ := by
      rw [Finset.sum_image hInj]
      apply Finset.sum_congr rfl
      intro v hv
      rw [mul_sub,scaled_walkTupleKernel_eq_walkConstrainedPrefix hN kind m hpq' hv]
      by_cases hh : v ∈ walkKernelTuples kind p q k
      · rw [ite_eq_left hh,scaled_walkTupleKernel_eq_walkConstrainedPrefix hN kind m hpq hh]
      · rw [ite_eq_right hh,hZeroEarly v hv hh,mul_zero]

/-- The terminal time increment is controlled by the common-mark coefficient
differences and the coefficients of the newly admitted marks. -/
theorem walkModelPrefix_sub_terminal_time_lpNorm_sq_uniform (r : ℕ) (hr : 2 ≤ r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (m : ℝ) (p q q' : Site),
      time p ≤ time q → time q ≤ time q' →
      let μ := environmentLaw (latticeTheta N)
      lpNorm (fun ω ↦ (walkModelPrefix N kind m p q' ω-walkModelPrefix N kind m p q ω)^2)
        (r:ℝ≥0∞) μ ≤
      ∑ k ∈ Finset.range ((robinDepartureUniverse p q').card+1), D^k *
        ∑ v ∈ walkKernelTuples kind p q' k,
          ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-
            if v ∈ walkKernelTuples kind p q k then walkTupleKernel N kind m p q v else 0))^2 := by
  obtain ⟨C,hC,hCmom⟩ := bulkNoise_even_moment_uniform r
  let D : ℝ := (1+C)*2^(2*r)
  refine ⟨D,by unfold D; positivity,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hCmom,eventually_gt_atTop 0,hsN.eventually_ge_atTop 3] with N hCmom hN hs
  change (3:ℝ) ≤ sqrt (N:ℝ) at hs
  intro kind m p q q' hpq ht μ
  classical
  let U := robinDepartureUniverse p q'
  let S := U.powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)
  let a (b : Site) (M : Finset Site) := walkModelEndpointFactor N kind b *
    (bulkWalkNoiseCoefficient N)^M.card * walkConstrainedPrefix kind (walkModelMean kind m) p b M
  have hS : ((robinDepartureUniverse p q).powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)) ⊆ S :=
    Finset.filter_subset_filter _ (Finset.powerset_mono.mpr (robinDepartureUniverse_mono_of_end_time_le p ht))
  have hp (ω : Environment) : walkModelPrefix N kind m p q' ω-walkModelPrefix N kind m p q ω =
      discreteChaos (bulkNoise N) S (fun M ↦ a q' M-a q M) ω := by
    rw [walkModelPrefix_eq_discreteChaos,walkModelPrefix_eq_discreteChaos]
    unfold discreteChaos
    rw [Finset.mul_sum,Finset.mul_sum]
    rw [Finset.sum_subset hS (f := fun M ↦ walkModelEndpointFactor N kind q *
      ((bulkWalkNoiseCoefficient N ^ M.card * walkConstrainedPrefix kind (walkModelMean kind m) p q M) *
        ∏ v ∈ M, bulkNoise N v ω))]
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun M _ ↦ by unfold a; ring
    · intro M hM hMs
      have hsub : ¬ M ⊆ robinDepartureUniverse p q := fun h ↦
        hMs (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,(Finset.mem_filter.mp hM).2⟩)
      rw [walkConstrainedPrefix_eq_zero_of_not_subset kind _ p q M hsub,mul_zero,zero_mul,mul_zero]
  simp_rw [hp]
  have hcenter (v : Site) := (bulkNoise_moments (N := N) (by linarith : 6 ≤ 2*sqrt (N:ℝ)) v).2.1
  refine (lpNorm_discreteChaos_sq_le_of_subset (bulkNoise N) (measurable_bulkNoise N)
    (iIndepFun_bulkNoise N) hcenter r hr hC (fun v ↦ (hCmom v).1) (fun v ↦ (hCmom v).2)
    U S (Finset.filter_subset _ _) _).trans_eq ?_
  change (∑ M ∈ S, D^M.card*(a q' M-a q M)^2) = _
  have hsplit : (∑ M ∈ S, D^M.card*(a q' M-a q M)^2) =
      ∑ k ∈ Finset.range (U.card+1), ∑ M ∈ (U.powersetCard k).filter
        (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), D^k*(a q' M-a q M)^2 := by
    simp only [S,Finset.sum_filter]
    rw [Finset.powerset_card_biUnion,Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M hM ↦ by
        rw [(Finset.mem_powersetCard.mp hM).2]
    · intro k _ l _ hkl
      exact Finset.disjoint_left.mpr fun M hk hl ↦
        hkl ((Finset.mem_powersetCard.mp hk).2.symm.trans (Finset.mem_powersetCard.mp hl).2)
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have he := sum_walkKernelTuples_sub_later_eq_markSets (k := k) hN kind m hpq ht
  calc
    _ = _ := by
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hm := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1).2
      simp only [a,hm]
    _ = _ := he

end HalfSpaceKPZ.Polymer
