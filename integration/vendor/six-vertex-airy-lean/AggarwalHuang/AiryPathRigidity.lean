import AHPortCompat
import AggarwalHuang.AiryDyadicEstimates

/-!
# Uniform Airy rigidity on a compact interval

The fixed-time Airy estimate controls the first grid. Local Gibbs
increments control successive dyadic refinements. Chaining and
continuity yield the pathwise estimate of Lemma 4.34 at the reference
curvature, given the Brownian Gibbs property of the scaled Airy law.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem measure_iUnion_fin_le_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (n : ℕ) (E : Fin n → Set α) {r : ℝ}
    (hE : ∀ j, μ (E j) ≤ ENNReal.ofReal r) :
    μ (⋃ j, E j) ≤ ENNReal.ofReal ((n:ℝ)*r) := by
  refine (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum hE).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem rank_pow_eq_exp (i : ℕ) :
    ((i : ℝ)+1)^4 = Real.exp (4*Real.log ((i : ℝ)+1)) := by
  rw [← show (((4 : ℕ) : ℝ)) = (4:ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < (i:ℝ)+1)]

private theorem two_le_exp_one : (2:ℝ) ≤ Real.exp 1 :=
  (by norm_num : (2:ℝ) = 1+1) ▸ Real.add_one_le_exp 1

private theorem exp_neg_nat_le_half_pow (k : ℕ) :
    Real.exp (-(k:ℝ)) ≤ (1/2:ℝ)^k := by
  rw [← mul_neg_one,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_nonneg _)
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)]
  exact two_le_exp_one

private theorem grid_base_weight (i : ℕ) {C c u : ℝ} (hC : 0 ≤ C) (hcu : 0 ≤ c*u)
    (hLog : 4*Real.log ((i:ℝ)+1) ≤ c*u/4) :
    ((airyInitialMesh i+1 : ℕ):ℝ)*(C*Real.exp (-c*u)) ≤
      2*C*Real.exp (-(c*u/4)) := by
  let N := (i:ℝ)+1
  let V := 4*Real.log N
  have hNp : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hCast : ((airyInitialMesh i+1 : ℕ):ℝ) = N^4+1 := by
    simp [airyInitialMesh,N]
  rw [hCast]
  have hN : 1 ≤ N^4 := one_le_pow₀ hNp
  have h1 : N^4+1 ≤ 2*N^4 := by linarith only [hN]
  calc
    _ ≤ 2*N^4*(C*Real.exp (-c*u)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2*C*Real.exp (V-c*u) := by
      rw [show N^4 = Real.exp V from rank_pow_eq_exp i,sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by change V ≤ c*u/4 at hLog; linarith only [hLog,hcu])) (by positivity)

private theorem grid_step_weight (i k : ℕ) {C c u : ℝ} (hC : 0 ≤ C)
    (hLog : 4*Real.log ((i:ℝ)+1) ≤ u)
    (hLog' : 4*Real.log ((i:ℝ)+1) ≤ c*u/4) :
    (dyadicMeshSize (airyInitialMesh i) (k+1):ℝ)*
      (4*C*Real.exp (-(c*u/2)-2*(k:ℝ)) + 8*Real.exp (-2*u-2*(k:ℝ))) ≤
        (8*C+16)*Real.exp (-min 1 (c/4)*u)*(1/2:ℝ)^k := by
  let N := (i:ℝ)+1
  let V := 4*Real.log N
  let e := -(c*u/2)-2*(k:ℝ)
  let f := -2*u-2*(k:ℝ)
  have hU : 0 ≤ u := by
    have hN : 1 ≤ (i:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (mul_nonneg (by norm_num) (Real.log_nonneg hN)).trans hLog
  have h2 : (2:ℝ)^k ≤ Real.exp (k:ℝ) := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) two_le_exp_one _
  have hD : (dyadicMeshSize (airyInitialMesh i) (k+1):ℝ) ≤ 2*Real.exp (V+(k:ℝ)) := by
    rw [dyadicMeshSize_cast_airyInitialMesh,Real.exp_add,← rank_pow_eq_exp i]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hFirst : V+(k:ℝ)+e ≤ -(c*u/4)-(k:ℝ) := by
    dsimp only [e]
    change V ≤ c*u/4 at hLog'
    linarith only [hLog']
  have hSecond : V+(k:ℝ)+f ≤ -u-(k:ℝ) := by
    dsimp only [f]
    change V ≤ u at hLog
    linarith only [hLog]
  let d := min 1 (c/4)
  have hd1 : d*u ≤ (1:ℝ)*u := mul_le_mul_of_nonneg_right (min_le_left _ _) hU
  have hd2 : d*u ≤ (c/4)*u := mul_le_mul_of_nonneg_right (min_le_right _ _) hU
  have hE : V+(k:ℝ)+e ≤ -d*u-(k:ℝ) := hFirst.trans (by linarith only [hd2])
  have hF : V+(k:ℝ)+f ≤ -d*u-(k:ℝ) := hSecond.trans (by linarith only [hd1])
  change (dyadicMeshSize (airyInitialMesh i) (k+1):ℝ)*(4*C*Real.exp e+8*Real.exp f) ≤ _
  calc
    _ ≤ (2*Real.exp (V+(k:ℝ)))*(4*C*Real.exp e+8*Real.exp f) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = 8*C*Real.exp (V+(k:ℝ)+e)+16*Real.exp (V+(k:ℝ)+f) := by
      rw [Real.exp_add (V+_) e,Real.exp_add (V+_) f]
      ring
    _ ≤ 8*C*Real.exp (-d*u-(k:ℝ)) + 16*Real.exp (-d*u-(k:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hF) (by norm_num))
    _ = ((8*C+16)*Real.exp (-d*u))*Real.exp (-(k:ℝ)) := by rw [sub_eq_add_neg,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_nat_le_half_pow k) (by positivity)

set_option maxHeartbeats 1000000 in
private theorem airyReferencePathDeviation_unit
    {A : Measure Ensemble} [IsProbabilityMeasure (A.map scaledParabolicAiry)]
    (hG : HasBrownianGibbs 1 (A.map scaledParabolicAiry))
    {B C c : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hTail : ∀ (i : ℕ) (t u : ℝ), B*Real.log ((i : ℝ)+2) ≤ u →
        (A.map scaledParabolicAiry) {L | u*airyRankScale i ≤ |airyReferenceResidual i t L|} ≤
          ENNReal.ofReal (C*Real.exp (-c*u)))
    (i : ℕ) (a : ℝ) {u : ℝ} (hu : 1000 ≤ u) (hcu : 8 ≤ c*u)
    (hBu : 2*B*Real.log ((i:ℝ)+2) ≤ u)
    (hLog : 4*Real.log ((i:ℝ)+1) ≤ u) (hLog' : 4*Real.log ((i:ℝ)+1) ≤ c*u/4) :
    (A.map scaledParabolicAiry) {L | ∃ t ∈ Icc a (a+1),
        5*u*airyRankScale i < |airyReferenceResidual i t L|} ≤
      ENNReal.ofReal ((18*C+32)*Real.exp (-min 1 (c/4)*u)) := by
  let μ := A.map scaledParabolicAiry
  let M := airyInitialMesh i
  let q := u*airyRankScale i
  let d := min 1 (c/4)
  let F (j : Fin (M+1)) : Set Ensemble := {L | q < |airyReferenceResidual i (dyadicMeshPoint a M 0 j) L|}
  let H (k : ℕ) (j : Fin (dyadicMeshSize M (k+1))) : Set Ensemble :=
    {L | q*(3/4:ℝ)^k <
      |airyReferenceResidual i (dyadicMeshPoint a M (k+1) j.val) L -
        airyReferenceResidual i (dyadicMeshPoint a M (k+1) (j.val+1)) L|}
  have hU : 0 ≤ u := by linarith only [hu]
  have hq : 0 ≤ q := mul_nonneg hU (airyRankScale_pos i).le
  have hPc : B*Real.log ((i:ℝ)+2) ≤ u := by
    have hLog := Real.log_nonneg (show 1 ≤ (i:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith only [hBu,mul_nonneg hB.le hLog]
  have hSub : {L | ∃ t ∈ Icc a (a+1), 5*u*airyRankScale i < |airyReferenceResidual i t L|} ⊆
      (⋃ j, F j) ∪ (⋃ k, ⋃ j, H k j) := by
    rintro L ⟨t,ht,hL⟩
    by_contra hBad
    simp only [mem_union,mem_iUnion,not_or,not_exists] at hBad
    rcases hBad with ⟨hF,hH⟩
    have hCont : Continuous (fun t => airyReferenceResidual i t L) := by
      simp only [airyReferenceResidual,airyReferenceHeight_eq_classicalDepth]
      exact (L i).continuous.sub (((continuous_id.pow 2).neg.sub continuous_const).div_const _)
    have hBase (j : ℕ) (hj : j ≤ M) :
        |airyReferenceResidual i (dyadicMeshPoint a M 0 j) L| ≤ q :=
      le_of_not_gt (hF ⟨j,Nat.lt_succ_of_le hj⟩)
    have hRefinement (k j : ℕ) (hj : j < dyadicMeshSize M (k+1)) :
        |airyReferenceResidual i (dyadicMeshPoint a M (k+1) j) L -
          airyReferenceResidual i (dyadicMeshPoint a M (k+1) (j+1)) L| ≤ q*(3/4:ℝ)^k :=
      le_of_not_gt (hH k ⟨j,hj⟩)
    have hLe := abs_le_of_dyadicMesh hCont (airyInitialMesh_pos i) hq hBase hRefinement ht
    exact hL.not_ge (by simpa only [q,mul_assoc] using hLe)
  have hF : μ (⋃ j, F j) ≤ ENNReal.ofReal (2*C*Real.exp (-d*u)) := by
    refine (measure_iUnion_fin_le_ofReal μ (M+1) F (r := C*Real.exp (-c*u)) (fun j => ?_)).trans ?_
    · refine (measure_mono (t := {L | q ≤ |airyReferenceResidual i (dyadicMeshPoint a M 0 j) L|})
        ?_).trans (hTail i _ u hPc)
      intro L hL
      exact (show q < |airyReferenceResidual i (dyadicMeshPoint a M 0 j) L| from hL).le
    · refine ENNReal.ofReal_le_ofReal ((grid_base_weight i hC (by linarith only [hcu]) hLog').trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (c/4)) hU
        change - (c*u/4) ≤ -d*u
        linarith only [h])
  let p := (8*C+16)*Real.exp (-d*u)
  have hQ (k : ℕ) : μ (⋃ j, H k j) ≤ ENNReal.ofReal (p*(1/2:ℝ)^k) := by
    refine (measure_iUnion_fin_le_ofReal μ _ (H k) (fun j =>
      airyDyadicIncrement_le hG hC hTail i k j.val a hu hcu hBu)).trans ?_
    exact ENNReal.ofReal_le_ofReal (grid_step_weight i k hC hLog hLog')
  have hH : μ (⋃ k, ⋃ j, H k j) ≤ ENNReal.ofReal (2*p) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hQ).trans_eq ?_)
    have hS := summable_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp only [p]; positivity) (hS.mul_left p)]
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    ring
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hF hH).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by dsimp only [p]; positivity)]
  congr 1
  dsimp only [p,d]
  ring


set_option maxHeartbeats 1000000 in
/-- The pathwise rigidity estimate for the diffusion-one Airy ensemble.
The determinantal law supplies the fixed-time estimates and the Gibbs
property supplies the local increment estimates. -/
theorem airyReferenceDeviation_path {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ B C c : ℝ, 0 < B ∧ 0 < C ∧ 0 < c ∧
      ∀ (i : ℕ) (T u : ℝ), 1 ≤ T → B*Real.log ((i:ℝ)+2) ≤ u →
        ((A : Measure Ensemble).map scaledParabolicAiry)
          {L | ∃ t ∈ Icc (-T) T, u*airyRankScale i < |airyReferenceResidual i t L|} ≤
            ENNReal.ofReal (C*T*Real.exp (-c*u)) := by
  obtain ⟨B,C,c,hB,hC,hc,hTail⟩ := airyReferenceDeviation_point
  let μ := (A : Measure Ensemble).map scaledParabolicAiry
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  let D : ℝ := 1000/l + 8/(c*l) + 2*B + 4 + 16/c
  let p := 18*C+32
  let d := min 1 (c/4)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hd : 0 < d := lt_min zero_lt_one (div_pos hc (by norm_num))
  have h1 : 0 < 1000/l := div_pos (by norm_num) hl
  have h2 : 0 < 8/(c*l) := div_pos (by norm_num) (mul_pos hc hl)
  have h3 : 0 < 16/c := div_pos (by norm_num) hc
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨5*D,5*p,d/5,by positivity,by positivity,by positivity,?_⟩
  intro i T u hT hu
  let v := u/5
  let R := Real.log ((i:ℝ)+2)
  let R' := Real.log ((i:ℝ)+1)
  have hR : l ≤ R := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hR0 : 0 ≤ R := hl.le.trans hR
  have hR' : R' ≤ R := Real.log_le_log (by positivity) (by linarith)
  have hVR : D*R ≤ v := by
    change 5*D*R ≤ u at hu
    dsimp only [v]
    linarith only [hu]
  have hVR_le (s : ℝ) (hs : s ≤ D) : s*R ≤ v :=
    (mul_le_mul_of_nonneg_right hs hR0).trans hVR
  have hv1 : 1000 ≤ v := by
    have h := hVR_le (1000/l) (by dsimp only [D]; linarith only [h1,h2,h3,hB])
    have he : (1000/l)*l = 1000 := div_mul_cancel₀ _ hl.ne'
    exact he.ge.trans ((mul_le_mul_of_nonneg_left hR h1.le).trans h)
  have hv2 : 8 ≤ c*v := by
    have h := hVR_le (8/(c*l)) (by dsimp only [D]; linarith only [h1,h2,h3,hB])
    have he : c*((8/(c*l))*l) = 8 := by field_simp [hl.ne',hc.ne']
    exact he.ge.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hR h2.le).trans h) hc.le)
  have hv3 : 2*B*R ≤ v := hVR_le (2*B) (by dsimp only [D]; linarith only [h1,h2,h3,hB])
  have hv4 : 4*R' ≤ v := (mul_le_mul_of_nonneg_left hR' (by norm_num)).trans
    (hVR_le 4 (by dsimp only [D]; linarith only [h1,h2,h3,hB]))
  have hv5 : 4*R' ≤ c*v/4 := by
    have h := (mul_le_mul_of_nonneg_left hR' h3.le).trans
      (hVR_le (16/c) (by dsimp only [D]; linarith only [h1,h2,h3,hB]))
    have h' := mul_le_mul_of_nonneg_left h hc.le
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne'] at h'
    linarith only [h']
  let K := ⌈T⌉₊
  let a (j : Fin (2*K+1)) := -(K:ℝ)+(j.val:ℝ)
  let E (j : Fin (2*K+1)) : Set Ensemble :=
    {L | ∃ t ∈ Icc (a j) (a j+1), u*airyRankScale i < |airyReferenceResidual i t L|}
  have hE (j : Fin (2*K+1)) : μ (E j) ≤ ENNReal.ofReal (p*Real.exp (-d*v)) := by
    have hq : 5*v*airyRankScale i = u*airyRankScale i := by dsimp only [v]; ring
    simpa only [hq] using airyReferencePathDeviation_unit hG hB hC (hTail hA)
      i (a j) hv1 hv2 hv3 hv4 hv5
  have hK : T ≤ (K:ℝ) := Nat.le_ceil _
  have hSub : {L | ∃ t ∈ Icc (-T) T, u*airyRankScale i < |airyReferenceResidual i t L|} ⊆ ⋃ j, E j := by
    rintro L ⟨t,ht,hL⟩
    let j := ⌊t+(K:ℝ)⌋₊
    have ht0 : 0 ≤ t+(K:ℝ) := by linarith only [ht.1,hK]
    have hj : j ≤ 2*K := by
      apply Nat.floor_le_of_le
      push_cast
      linarith only [ht.2,hK]
    have hL' : (j:ℝ) ≤ t+(K:ℝ) := Nat.floor_le ht0
    have hU' : t+(K:ℝ) < (j:ℝ)+1 := Nat.lt_floor_add_one _
    let e : Fin (2*K+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    refine mem_iUnion.mpr ⟨e,t,⟨?_,?_⟩,hL⟩
    · change -(K:ℝ)+(j:ℝ) ≤ t
      linarith only [hL']
    · change t ≤ -(K:ℝ)+(j:ℝ)+1
      linarith only [hU']
  refine (measure_mono hSub).trans ((measure_iUnion_fin_le_ofReal μ _ E hE).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hCard : ((2*K+1:ℕ):ℝ) ≤ 5*T := by
    push_cast
    have h := Nat.ceil_lt_add_one (show 0 ≤ T by linarith only [hT])
    change (K:ℝ) < T+1 at h
    linarith only [h,hT]
  calc
    _ ≤ (5*T)*(p*Real.exp (-d*v)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = (5*p)*T*Real.exp (-(d/5)*u) := by dsimp only [v]; ring

end

end AggarwalHuang
