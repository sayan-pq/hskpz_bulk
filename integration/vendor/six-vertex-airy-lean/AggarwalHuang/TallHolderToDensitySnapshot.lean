import AggarwalHuang.TallDensitySnapshotTransfer
import AggarwalHuang.TallDensityToHolder

/-!
# The mesh reduction in Proposition 14.6

The only input about the density is the fixed-time estimate of Lemma
14.10. It gives a density witness on each grid time. The coarse path
bound lets the same measure serve as a witness throughout the cell.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- The fixed-time statement in (14.18), for the six exact aspect and
time cutoffs used by the improved Hölder iteration. -/
def HasTallHolderToDensitySnapshots (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∀ r < 6, ∀ R ≥ 4,
    TallHolderRate μ B (fun q k => tallHolderIterationEvent q k r R) →
    ∃ U ≥ 1, ∃ C > 1, ∃ M > 0, ∃ c > 0,
      ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q → ∀ᶠ k : ℕ in atTop,
        let N := (tallExactAspectRoot q)^3*k
        let L := tallExactAspect q
        let A := tallHolderTime (r+1)
        let S := tallHolderCutoff (r+1)
        let β := 2*tallHolderExponent r-7/8
        ∀ i ≤ tallHolderRank q (r+1) k,
          L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ) →
          ∀ t ∈ Icc (-A) A,
            μ (boundaryTallRectangleEvent N k 4 B L \ tallDensityAt k N i L t β U) ≤
              ENNReal.ofReal (M*Real.exp (-c*(Real.log (k:ℝ))^2))

private def tallDensityAtMesh (k N n : ℕ) (L A β R S : ℝ) : Set Ensemble :=
  {X | ∀ i ≤ n, L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ) →
    ∀ j ∈ meshIndices (holderMeshSize k) A,
      X ∈ tallDensityAt k N i L ((j:ℝ)*holderMeshSize k) β R}

private theorem measure_tallDensityAtMesh_failure {μ : Measure Ensemble}
    {k P n : ℕ} (hk : 0 < k) (hP : 0 < P) (hn : n ≤ P*k) {B L A β R S M c : ℝ}
    (hA : A ∈ Icc (0:ℝ) 4) (hM : 0 ≤ M)
    (hPoint : ∀ i ≤ n, L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ) →
      ∀ t ∈ Icc (-A) A, μ (boundaryTallRectangleEvent (P*k) k 4 B L \
      tallDensityAt k (P*k) i L t β R) ≤ ENNReal.ofReal (M*Real.exp (-c*(Real.log (k:ℝ))^2))) :
    μ (boundaryTallRectangleEvent (P*k) k 4 B L \ tallDensityAtMesh k (P*k) n L A β R S) ≤
      ENNReal.ofReal (18*(P:ℝ)*M*(k:ℝ)^101*Real.exp (-c*(Real.log (k:ℝ))^2)) := by
  let N := P*k
  let E := boundaryTallRectangleEvent N k 4 B L
  let D := meshIndices (holderMeshSize k) A
  let I := Fin (n+1) × {j : ℤ // j ∈ D}
  let a := ENNReal.ofReal (M*Real.exp (-c*(Real.log (k:ℝ))^2))
  let G (z : I) := tallDensityAt k N z.1.val L ((z.2.val:ℝ)*holderMeshSize k) β R
  let F (z : I) : Set Ensemble :=
    if L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (z.1.val:ℝ) then E \ G z else ∅
  have hEach (z : I) : μ (F z) ≤ a := by
    by_cases h : L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (z.1.val:ℝ)
    · simp only [F,if_pos h]
      exact hPoint z.1.val (Nat.lt_succ_iff.mp z.1.isLt) h _
        (tallDensityMeshPoint_scaled_mem hk z.2.property)
    · simp [F,h]
  have hIncl : E \ tallDensityAtMesh k N n L A β R S ⊆ ⋃ z : I, F z := by
    intro X hX
    by_contra hBad
    apply hX.2
    intro i hi hI j hj
    by_contra h
    let z : I := (⟨i,Nat.lt_succ_iff.mpr hi⟩,⟨j,hj⟩)
    have hZ : X ∈ F z := by
      simp only [F,if_pos (show L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (z.1.val:ℝ) from hI)]
      exact ⟨hX.1,h⟩
    exact hBad (mem_iUnion.mpr ⟨z,hZ⟩)
  have hCard : (Fintype.card I:ℝ) ≤ 18*(P:ℝ)*(k:ℝ)^101 := by
    have hN : 1 ≤ N := Nat.mul_pos hP hk
    have hn₁ : ((n+1:ℕ):ℝ) ≤ 2*(P:ℝ)*(k:ℝ) := by
      have h : n+1 ≤ 2*N := by omega
      exact_mod_cast (by simpa only [N,mul_assoc] using h : n+1 ≤ 2*P*k)
    have hSize := holderMesh_card_le hk hA
    change (Fintype.card (Fin (n+1) × {j : ℤ // j ∈ D}):ℝ) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul]
    refine (mul_le_mul hn₁ hSize (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [show (101:ℕ)=100+1 by decide,pow_add,pow_one]
    ring
  refine (measure_mono hIncl).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun z _ => hEach z)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card I) : 0≤(Fintype.card I:ℝ))]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hCard (mul_nonneg hM (Real.exp_nonneg _))).trans_eq (by ring))

private theorem eventually_densitySnapshotRate {P : ℕ} (hP : 0 < P)
    {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, 18*(P:ℝ)*M*(k:ℝ)^101*Real.exp (-c*(Real.log (k:ℝ))^2) ≤
      Real.exp (-(c/2)*(Real.log (k:ℝ))^2) := by
  let D := 18*(P:ℝ)*M
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hP)) hM
  have hAt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hAt.eventually_ge_atTop (max 1 (max (Real.log D) (204/c))),
    eventually_gt_atTop (0:ℕ)] with k hBound hk
  let x := Real.log (k:ℝ)
  have hx : 1 ≤ x := (le_max_left ..).trans hBound
  have hxD : Real.log D ≤ x := ((le_max_left ..).trans (le_max_right ..)).trans hBound
  have hxC := (div_le_iff₀ hc).mp (((le_max_right ..).trans (le_max_right ..)).trans hBound :
    204/c ≤ x)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  change D*(k:ℝ)^101*Real.exp (-c*x^2) ≤ Real.exp (-(c/2)*x^2)
  rw [← Real.exp_log hD,show (k:ℝ)^101 = Real.exp (101*x) by
    rw [show (101:ℝ)=((101:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hK],
    ← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hxD,mul_le_mul_of_nonneg_left hxC (show 0≤x by linarith only [hx])]

private theorem tallDensityEvent_of_mesh_and_coarse
    {k N n : ℕ} (hk : 0 < k) (hn : n ≤ N)
    {L A β R S : ℝ} (hL : 1 ≤ L) (hS : 0 ≤ S) (hR : 1 ≤ R) (hβ : 0 ≤ β)
    (hNear : (k:ℝ)^5*(holderMeshSize k*onScaleTime k)^(1/3:ℝ) ≤ onScaleTime k^2*R)
    {X : Ensemble} (hX : X ∈ tallDensityAtMesh k N n L A β R S)
    (hCoarse : X ∈ tallCoarseHolderEvent k N A) :
    X ∈ tallDensityEvent k N n L A β (2*R) S := by
  intro i hi hRank t ht
  have hT := onScaleTime_pos hk
  have hχ : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
  have hP : 1 ≤ L^(3*S*tallRectangleChi/2:ℝ) := Real.one_le_rpow hL (by positivity)
  have hi' : k ≤ i := by
    have h := (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg k : (0:ℝ)≤k)).trans hRank
    rw [one_mul] at h
    exact_mod_cast h
  have ht' : t*onScaleTime k ∈ onScaleInterval k A :=
    ⟨mul_le_mul_of_nonneg_right ht.1 hT.le,mul_le_mul_of_nonneg_right ht.2 hT.le⟩
  obtain ⟨p,hp,hδ⟩ := exists_meshPoint_near (holderMeshSize_pos hk) hk (interval_abs_le ht')
  let s := (p:ℝ)*holderMeshSize k
  have hs : X ∈ tallDensityAt k N i L s β R := hX i hi hRank p hp
  refine tallDensityAt_change_time hk hi' (hi.trans hn) (zero_le_one.trans hL) hβ hR hs
    fun j hj => ?_
  have hsp : s*onScaleTime k = meshPoint (holderMeshSize k) k p := mul_assoc .. 
  rw [hsp]
  refine (tallCoarseHolderEvent_abs hCoarse (hj.trans_le (hi.trans hn)) (holderMeshPoint_mem hk hp) ht').trans ?_
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hδ (by norm_num))
    (by positivity)).trans hNear

/-- Theorem 14.6 reduced to the genuine fixed-time Lemma 14.10. -/
theorem hasTallHolderToDensity_of_snapshots_and_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {𝒜 : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (𝒜 : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((𝒜 : Measure Ensemble).map scaledParabolicAiry))
    (hSnap : HasTallHolderToDensitySnapshots μ) : HasTallHolderToDensity μ := by
  intro B hB r hr R hR hHold
  let A := tallHolderTime (r+1)
  let β := 2*tallHolderExponent r-7/8
  let S := tallHolderCutoff (r+1)
  have hA' := tallHolderTime_bounds (r := r+1) (by omega)
  have hA₀ : A ∈ Ioo (0:ℝ) 4 := ⟨(by norm_num : (0:ℝ)<2).trans_le hA'.1,hA'.2⟩
  have hA₁ : A ∈ Icc (0:ℝ) 4 := ⟨hA₀.1.le,hA₀.2.le⟩
  have hβ : 0 ≤ β := (tallHolderExponent_density_bounds hr).1
  have hS : 0 ≤ S := by unfold S tallHolderCutoff; positivity
  obtain ⟨U,hU,C,hC,M,hM,c,hc,hPoint⟩ := hSnap B hB r hr R hR hHold
  obtain ⟨M₂,hM₂,c₂,hc₂,hComplete⟩ := eventually_tallRectangle_fullLocation_of_Airy hG hA hAG
  obtain ⟨M₃,hM₃,hCoarse⟩ := eventually_tallCoarseHolder_on_completed hG hA₀
  let d := min (c/2) (min c₂ 1)
  refine ⟨2*U,by linarith only [hU],C,hC,1+M₂+M₃,by positivity,d,
    lt_min (by positivity) (lt_min hc₂ zero_lt_one),?_⟩
  intro q hq hqC
  let L := tallExactAspect q
  let P := (tallExactAspectRoot q)^3
  have hP : 0 < P := pow_pos (tallExactAspectRoot_pos hq) _
  have hL : 1 ≤ L := tallExactAspect_one_le hq
  filter_upwards [hPoint q hq hqC,hComplete P hP B hB,hCoarse P B hB,eventually_densitySnapshotRate hP hM hc,
    eventually_holderMesh_rounding hP (zero_le_one.trans hL),eventually_log_squared_le_half_rank,
    eventually_gt_atTop (0:ℕ)]
    with k hPoint hComplete hCoarse hRate hRound hLog hk
  let n := tallHolderRank q (r+1) k
  let N := P*k
  let E := boundaryTallRectangleEvent N k 4 B L
  let H := completeTallRectangleEvent N k 4 (192*B^3) L
  let G := tallDensityAtMesh k N n L A β U S
  let K := tallCoarseHolderEvent k N A
  let Z := tallHolderDensityStepEvent q k r (2*U)
  have hn : n ≤ N := tallHolderRank_le_outer hq (r+1) k
  have hN : 0 < N := Nat.mul_pos hP hk
  have hNear : (k:ℝ)^5*(holderMeshSize k*onScaleTime k)^(1/3:ℝ) ≤ onScaleTime k^2*U := by
    have h := hRound 0 hN
    dsimp only at h
    have hA : 0 ≤ (L^tallRectangleChi/2)*onScaleTime (max (0+1) k)*
        (2*(holderMeshSize k*onScaleTime k)) := by
      have hL' : 0 ≤ L^tallRectangleChi := Real.rpow_nonneg (zero_le_one.trans hL) _
      have hTime : 0 ≤ onScaleTime (max (0+1) k) := (onScaleTime_pos (hk.trans_le (le_max_right _ _))).le
      have hε : 0 ≤ holderMeshSize k := (holderMeshSize_pos hk).le
      have hkT : 0 ≤ onScaleTime k := (onScaleTime_pos hk).le
      positivity
    have hB' : 0 ≤ (63/16)*Real.sqrt (2*((max (0+1) k:ℕ):ℝ)*(holderMeshSize k*onScaleTime k)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hC' := (le_add_of_nonneg_left (add_nonneg (add_nonneg hA hB')
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans h
    have hOne : onScaleTime k^2/(k:ℝ) ≤ onScaleTime k^2*U := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast hk)).trans hU
    have hPos : 0 ≤ (k:ℝ)^5*(holderMeshSize k*onScaleTime k)^(1/3:ℝ) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg
        (mul_nonneg (holderMeshSize_pos hk).le (onScaleTime_pos hk).le) _)
    linarith only [hC',hOne,hPos]
  have hZ {X : Ensemble} (hX : X ∈ G) (hK : X ∈ K) : X ∈ Z :=
    tallDensityEvent_of_mesh_and_coarse hk hn hL hS hU hβ hNear hX hK
  have hSub : E \ Z ⊆ (E \ G) ∪ ((E \ H) ∪ ((E ∩ H) \ K)) := by
    rintro X ⟨hE,hBad⟩
    by_cases hG : X ∈ G
    · by_cases hH : X ∈ H
      · exact Or.inr (Or.inr ⟨⟨hE,hH⟩,fun hK => hBad (hZ hG hK)⟩)
      · exact Or.inr (Or.inl ⟨hE,hH⟩)
    · exact Or.inl ⟨hE,hG⟩
  have hMesh := (measure_tallDensityAtMesh_failure hk hP hn hA₁ hM.le hPoint).trans
    (ENNReal.ofReal_le_ofReal hRate)
  have hCo : μ ((E ∩ H) \ K) ≤ ENNReal.ofReal (M₃*Real.exp (-(Real.log (k:ℝ))^2)) := by
    refine (hCoarse L).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM₃.le))
    exact Real.exp_le_exp.mpr (by linarith only [hLog,Nat.cast_nonneg (α := ℝ) k])
  have hExp (u : ℝ) (hu : d ≤ u) :
      Real.exp (-u*(Real.log (k:ℝ))^2) ≤ Real.exp (-d*(Real.log (k:ℝ))^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (sq_nonneg _))
  have hMesh' := hMesh.trans (ENNReal.ofReal_le_ofReal (hExp (c/2) (min_le_left ..)))
  have hComp' := (hComplete L).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hExp c₂ ((min_le_right ..).trans (min_le_left ..))) hM₂.le))
  have hExp₁ : Real.exp (-(Real.log (k:ℝ))^2) ≤ Real.exp (-d*(Real.log (k:ℝ))^2) := by
    simpa only [neg_one_mul] using hExp 1 ((min_le_right ..).trans (min_le_right ..))
  have hCo' := hCo.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp₁ hM₃.le))
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add_right (measure_union_le _ _) _).trans ?_
  refine (add_le_add hMesh' (add_le_add hComp' hCo')).trans_eq ?_
  repeat' rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The improved Hölder estimate follows from the fixed-time density
transfer and the Brownian Gibbs and Airy reference laws. -/
theorem hasTallImprovedHolderEstimate_of_snapshots_and_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {𝒜 : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (𝒜 : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((𝒜 : Measure Ensemble).map scaledParabolicAiry))
    (hSnap : HasTallHolderToDensitySnapshots μ) : HasTallImprovedHolderEstimate μ :=
  hasTallImprovedHolderEstimate_of_density_steps_and_Airy hG hA hAG
    (hasTallHolderToDensity_of_snapshots_and_Airy hG hA hAG hSnap)
    (hasTallDensityToHolder_of_Airy hG hA hAG)

end
end AggarwalHuang
