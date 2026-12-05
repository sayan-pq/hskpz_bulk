module

public import HalfSpaceKPZ.Polymer.WalkIncrementChains
public import HalfSpaceKPZ.Polymer.UniformChaosMoment
import HalfSpaceKPZ.Polymer.LogGammaHigherMoments

/-! # Higher moments of the bulk-driven prefix increments -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

theorem bulkNoise_even_moment_uniform (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ v : Site,
      let μ := environmentLaw (latticeTheta N)
      Integrable (fun ω ↦ |bulkNoise N v ω|^(2*r)) μ ∧
      (∫ ω, |bulkNoise N v ω|^(2*r) ∂μ) ≤ C := by
  obtain ⟨C,hC,hmom⟩ := standardizedBulkWeight_even_moment_uniform r
  refine ⟨C,hC,?_⟩
  have hN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hN.eventually_ge_atTop ((2*r+1:ℕ):ℝ)] with N hN
  change ((2*r+1:ℕ):ℝ) ≤ sqrt (N:ℝ) at hN
  intro v μ
  have hθ : 0 < latticeTheta (N:ℝ) := by unfold latticeTheta; positivity
  let f := (bulkWeight · v)
  let F (w : ℝ) := |latticeBulkWeight N w|^(2*r)
  have mf : Measurable f := measurable_environment_bulkWeight v
  have mF : Measurable F := by
    exact (continuous_abs.measurable.comp (measurable_latticeBulkWeight _)).pow_const _
  have hEq : 2*latticeTheta N = 2*sqrt (N:ℝ)+1 := by unfold latticeTheta; ring
  have hmap : μ.map f = inverseGammaMeasure (2*sqrt (N:ℝ)+1) :=
    (map_environment_bulkWeight hθ v).trans (congrArg inverseGammaMeasure hEq)
  obtain ⟨hI,hB⟩ := hmom (2*sqrt (N:ℝ)) (by linarith)
  change Integrable F _ at hI
  change (∫ w, F w ∂_) ≤ C at hB
  rw [← hmap] at hI hB
  exact ⟨(integrable_map_measure mF.aestronglyMeasurable mf.aemeasurable).mp hI,
    (integral_map mf.aemeasurable mF.aestronglyMeasurable).symm.trans_le hB⟩

private theorem walkKernelTuples_eq_of_end_time_eq (kind : WalkKind) (p : Site)
    {q q' : Site} (h : time q = time q') (k : ℕ) :
    walkKernelTuples kind p q k = walkKernelTuples kind p q' k := by
  ext v
  simp only [mem_walkKernelTuples,h,robinDepartureUniverse_eq_of_end_time_eq p h]

private theorem sum_walkKernelTuples_sub_end_eq_markSets {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q q' : Site} (hpq : time p ≤ time q) (h : time q = time q') :
    let a (b : Site) (M : Finset Site) := walkModelEndpointFactor N kind b *
      bulkWalkNoiseCoefficient N^k * walkConstrainedPrefix kind (walkModelMean kind m) p b M
    (∑ M ∈ ((robinDepartureUniverse p q).powersetCard k).filter
      (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), (a q' M-a q M)^2) =
    ∑ v ∈ walkKernelTuples kind p q k,
      ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v))^2 := by
  classical
  intro a
  let V := walkKernelTuples kind p q k
  let U := robinDepartureUniverse p q
  let S := (U.powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)
  let M (v : Fin k → Site) := Finset.univ.image v
  have hV := walkKernelTuples_eq_of_end_time_eq kind p h k
  have hpq' : time p ≤ time q' := hpq.trans_eq h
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
      (hb : time b = time q) : a b A = 0 := by
    by_contra hz
    have hNonzero : walkConstrainedPrefix kind (walkModelMean kind m) p b A ≠ 0 :=
      fun he ↦ hz (by simp [a,he])
    obtain ⟨hI,hWin⟩ := valid_departureMarks_of_walkConstrainedPrefix_ne_zero kind _
      (hpq.trans_eq hb.symm) A hNonzero
    obtain ⟨hSub,hCard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
    obtain ⟨v,hOrder,hEq⟩ := exists_ordered_siteTuple_of_injOn_time A hCard hI
    have hv (j : Fin k) : v j ∈ A := hEq ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
    refine hNot (Finset.mem_image.mpr ⟨v,mem_walkKernelTuples.mpr ⟨fun j ↦ hSub (hv j),hOrder,?_⟩,hEq⟩)
    intro j
    obtain ⟨hl,hr⟩ := hWin _ (hv j)
    exact ⟨hl,hr.trans_eq hb,(Finset.mem_filter.mp hA).2 _ (hv j)⟩
  change (∑ A ∈ S, (a q' A-a q A)^2) = ∑ v ∈ V, _
  calc
    _ = ∑ A ∈ V.image M, (a q' A-a q A)^2 := by
      symm
      refine Finset.sum_subset hImage fun A hA hNot ↦ ?_
      simp [hZero A hA hNot q' h.symm,hZero A hA hNot q rfl]
    _ = _ := by
      rw [Finset.sum_image hInj]
      apply Finset.sum_congr rfl
      intro v hv
      rw [mul_sub,scaled_walkTupleKernel_eq_walkConstrainedPrefix hN kind m hpq' (hV ▸ hv),
        scaled_walkTupleKernel_eq_walkConstrainedPrefix hN kind m hpq hv]

/-- A terminal increment at fixed lattice time is controlled in higher moment
by the squared difference of the two walk kernels at each chaos order. -/
theorem walkModelPrefix_sub_end_time_eq_lpNorm_sq_uniform (r : ℕ) (hr : 2 ≤ r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (m : ℝ) (p q q' : Site),
      time p ≤ time q → time q = time q' →
      let μ := environmentLaw (latticeTheta N)
      lpNorm (fun ω ↦ (walkModelPrefix N kind m p q' ω-walkModelPrefix N kind m p q ω)^2)
        (r:ℝ≥0∞) μ ≤
      ∑ k ∈ Finset.range ((robinDepartureUniverse p q).card+1), D^k *
        ∑ v ∈ walkKernelTuples kind p q k,
          ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v))^2 := by
  obtain ⟨C,hC,hCmom⟩ := bulkNoise_even_moment_uniform r
  let D : ℝ := (1+C)*2^(2*r)
  refine ⟨D,by unfold D; positivity,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hCmom,eventually_gt_atTop 0,hsN.eventually_ge_atTop 3] with N hCmom hN hs
  change (3:ℝ) ≤ sqrt (N:ℝ) at hs
  intro kind m p q q' hpq htime μ
  classical
  let U := robinDepartureUniverse p q
  let S := U.powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)
  let a (b : Site) (M : Finset Site) := walkModelEndpointFactor N kind b *
    (bulkWalkNoiseCoefficient N)^M.card * walkConstrainedPrefix kind (walkModelMean kind m) p b M
  have hp (ω : Environment) : walkModelPrefix N kind m p q' ω-walkModelPrefix N kind m p q ω =
      discreteChaos (bulkNoise N) S (fun M ↦ a q' M-a q M) ω := by
    rw [walkModelPrefix_eq_discreteChaos,walkModelPrefix_eq_discreteChaos,
      ← robinDepartureUniverse_eq_of_end_time_eq p htime]
    unfold discreteChaos
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun M _ ↦ by unfold a; ring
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
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M hM ↦ ?_
      rw [(Finset.mem_powersetCard.mp hM).2]
    · intro k _ l _ hkl
      exact Finset.disjoint_left.mpr fun M hk hl ↦
        hkl ((Finset.mem_powersetCard.mp hk).2.symm.trans (Finset.mem_powersetCard.mp hl).2)
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have he := sum_walkKernelTuples_sub_end_eq_markSets (k := k) hN kind m hpq htime
  calc
    _ = _ := by
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hm := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1).2
      simp only [a,hm]
    _ = _ := he

/-- Marked-chain form of the squared coefficient difference at a common
terminal time. The variance multiplier is absorbed into the mark weight. -/
theorem sum_scaled_walkTupleKernel_sub_end_time_eq_le_chain {k N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q q' : Site} (hpq : time p ≤ time q)
    (htime : time q = time q') {b : ℝ} (hb : 0 ≤ b) :
    let S := (robinDepartureUniverse p q).image position
    let K := walkEndpointTransition kind m
    let R (e : Fin (k+1)) (d : ℕ) (x y : ℤ) :=
      if e = Fin.last k then (K d x (position q')-K d x (position q))^2
      else walkModelTransition kind m d x y ^ 2
    let W (_ : Fin k) (_ : ℤ) := b*(bulkWalkNoiseCoefficient N)^2
    b^k * (∑ v ∈ walkKernelTuples kind p q k,
        ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v))^2) ≤
      ((N:ℝ)/4) * ∑ d ∈ robinFixedLengthGaps k (stepCount p q), ∑ z : Fin k → ↥S,
        markedKernelChain (fun e ↦ R e (d e)) W (position p) (position q) (fun i ↦ (z i).val) := by
  classical
  intro S K R W
  let V := walkKernelTuples kind p q k
  let D := robinFixedLengthGaps k (stepCount p q)
  have hD (v : Fin k → Site) (hv : v ∈ V) (d : Fin (k+1) → Fin (stepCount p q+1))
      (hd : ∀ e, (d e:ℕ) = markGap (time p) (time q) v e) : d ∈ D := by
    obtain ⟨_,horder,hwin⟩ := mem_walkKernelTuples.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp_rw [hd]
    exact sum_markGap hpq horder (fun j ↦ ⟨(hwin j).1,(hwin j).2.1⟩)
  have hR (e d i j) : 0 ≤ R e d i j := by unfold R; split <;> positivity
  have hW (e i) : 0 ≤ W e i := by unfold W; positivity
  have hSum := sum_walkMarkChains_le kind hpq V (fun _ ↦ id) D hD R W hR hW
  have hTerm (v : Fin k → Site) :
      b^k * ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v))^2 =
      ((N:ℝ)/4) * markedKernelChain (fun e ↦ R e (markGap (time p) (time q) v e)) W
        (position p) (position q) (fun e ↦ position (v e)) := by
    rw [scaled_walkTupleKernel_sub_terminal hN]
    simp only [htime]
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
    simp only [K,mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg (α := ℝ) N),← Finset.prod_pow,
      ← pow_mul,mul_comm k 2]
    ring
  refine (show _ = ((N:ℝ)/4) * ∑ v ∈ V, markedKernelChain
    (fun e ↦ R e (markGap (time p) (time q) v e)) W (position p) (position q)
    (fun e ↦ position (v e)) by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ hTerm v).le.trans ?_
  exact mul_le_mul_of_nonneg_left hSum (by positivity)

end HalfSpaceKPZ.Polymer
