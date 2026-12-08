import AggarwalHuang.CenteredBottomBridgeTails

/-!
# A downward snapshot estimate with a larger rank scale

When the scale rank exceeds the size of a Gibbs block, the same
Gaussian calculation gives a tail exponential in the larger rank.
Both endpoints of the interval can be used as the origin of the
increment.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem deviation_scale_le
    {a b : ℝ} (hab : a < b) (t : UnitTime) (n : ℕ) (right : Bool) :
    Real.sqrt (b-a)*bridgePointDeviation t*Real.sqrt (n:ℝ) ≤
      Real.sqrt ((n:ℝ)*(if right then b-physicalTime a b t else physicalTime a b t-a)) := by
  let u := (t:ℝ)
  have hu : u ∈ Icc (0:ℝ) 1 := t.property
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have hσ : 0 ≤ bridgePointDeviation t := Real.sqrt_nonneg _
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h₁ : physicalTime a b t-a = (b-a)*u := by rw [physicalTime_apply]; dsimp only [u]; ring
  have h₂ : b-physicalTime a b t = (b-a)*(1-u) := by rw [physicalTime_apply]; dsimp only [u]; ring
  have hSq : (Real.sqrt (b-a)*bridgePointDeviation t*Real.sqrt (n:ℝ))^2 =
      (b-a)*(u*(1-u))*(n:ℝ) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hba,Real.sq_sqrt hn]
    change (b-a)*(Real.sqrt (u*(1-u)))^2*_ = _
    rw [Real.sq_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
  have hL := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (b-a)) hσ) (Real.sqrt_nonneg (n:ℝ))
  have hU₁ := mul_le_mul_of_nonneg_left (show 1-u ≤ 1 by linarith only [hu.1]) hu.1
  have hU₂ := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr hu.2)
  cases right
  · simp only [Bool.false_eq_true,if_false,h₁]
    apply (Real.le_sqrt hL (mul_nonneg hn (mul_nonneg hba hu.1))).mpr
    rw [hSq]
    have h := mul_le_mul_of_nonneg_left hU₁ (mul_nonneg hba hn)
    nlinarith only [h]
  · simp only [if_true,h₂]
    apply (Real.le_sqrt hL (mul_nonneg hn (mul_nonneg hba (sub_nonneg.mpr hu.2)))).mpr
    rw [hSq]
    have h := mul_le_mul_of_nonneg_left hU₂ (mul_nonneg hba hn)
    nlinarith only [h]

private theorem centeredBlock_snapshot_rank_bound
    {i k : ℕ} (hki : i+1 ≤ k) {a b : ℝ} (hab : a < b) {L : Ensemble}
    (hO : StrictlyOrdered L) (ha : L i a = 0) (hb : L i b = 0)
    (hP : 0 < blockBridgeMeasure 1 a b 0 i L {Z | AcceptsBlock a b 0 i L Z})
    (u : UnitTime) (right : Bool) {q : ℝ} (hq : 0 < q) :
    avoidanceBlockMeasure 1 a b 0 i L
      {Z | Z (Fin.last i) u ≤
        -(63/16)*Real.sqrt ((k:ℝ)*(if right then b-physicalTime a b u else physicalTime a b u-a))-q} ≤
      ENNReal.ofReal (4*Real.exp (-(k:ℝ))) := by
  let d := Real.sqrt (b-a)
  let τ := bridgePointDeviation u
  let r := (31/8:ℝ)*Real.sqrt (k:ℝ)
  let R := (63/16:ℝ)*τ*Real.sqrt (k:ℝ)+q/(2*d)
  let ε := 2*Real.exp (-(k:ℝ))
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hR : τ*r < R := by
    have h := mul_nonneg (Real.sqrt_nonneg ((u:ℝ)*(1-u))) (Real.sqrt_nonneg (k:ℝ))
    have hp : 0 < q/(2*d) := div_pos hq (by positivity)
    change 0 ≤ τ*Real.sqrt (k:ℝ) at h
    dsimp only [r,R]
    nlinarith only [h,hp]
  have hSpec : hermitianBridgeEigenMeasure (i+1) {p | τ*r < ‖p u‖} ≤ ENNReal.ofReal ε := by
    refine (hermitianBridgeEigenMeasure_snapshot_tail_quadratic (i+1) u hr).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    have hn : ((i+1:ℕ):ℝ) ≤ k := by exact_mod_cast hki
    have hK : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    dsimp only [r]
    rw [mul_pow,Real.sq_sqrt hK]
    nlinarith only [hn,hK]
  have hTail := avoidanceBlockMeasure_bottom_snapshot_tail_of_gap hab hO ha hb hP
    u hR (mul_pos (by norm_num) (Real.exp_pos _)) hSpec
  refine (measure_mono ?_).trans (hTail.trans_eq ?_)
  · intro Z hZ
    have hdR : d*R = (63/16)*d*τ*Real.sqrt (k:ℝ)+q/2 := by
      dsimp only [R]
      field_simp [hd.ne']
    have hD := deviation_scale_le hab u k right
    change d*τ*Real.sqrt (k:ℝ) ≤ _ at hD
    change Z (Fin.last i) u < -d*R
    rw [neg_mul,hdR]
    exact lt_of_le_of_lt hZ (by nlinarith only [hD,hq])
  · congr 1
    ring

/-- The integrated chord-centered snapshot tail at any larger rank scale. -/
theorem gibbs_chordCentered_snapshot_rank_tail {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {i k : ℕ} (hki : i+1 ≤ k)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (right : Bool)
    {q : ℝ} (hq : 0 < q) :
    μ {X | chordCentered i a b X i t ≤
      -(63/16)*Real.sqrt ((k:ℝ)*(if right then b-t else t-a))-q} ≤
      ENNReal.ofReal (4*Real.exp (-(k:ℝ))) := by
  let u := unitTimeOfInterval a b hab ⟨t,ht⟩
  let p := removeChordSlope i a b
  let c := removeChordIntercept i a b
  let z := -(63/16)*Real.sqrt ((k:ℝ)*(if right then b-t else t-a))-q
  let F : Set (Block i) := {Z | Z (Fin.last i) u ≤ z}
  have hu : physicalTime a b u = t := by
    rw [physicalTime_apply,unitTimeOfInterval_val,div_eq_mul_inv,
      ← mul_assoc,mul_comm (b-a) (t-a),mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'),mul_one,
      add_sub_cancel]
  have hp : Measurable[exteriorSigma 0 i a b] p :=
    ((measurable_eval_exterior 0 i i a b a (by simp)).sub
      (measurable_eval_exterior 0 i i a b b (by simp))).div_const _
  have hc : Measurable[exteriorSigma 0 i a b] c :=
    (measurable_eval_exterior 0 i i a b a (by simp)).neg.sub (hp.mul_const a)
  have hF : MeasurableSet F := measurableSet_le
    ((continuous_eval_const u).measurable.comp (measurable_pi_apply _)) measurable_const
  have hL := (hG.conditional_affineShift hab 0 i hp hc hF).2 univ MeasurableSet.univ
  rw [univ_inter,Measure.restrict_univ] at hL
  have hSet : (fun X => extractBlock a b 0 i (affineShift (p X) (c X) X)) ⁻¹' F =
      {X | chordCentered i a b X i t ≤ z} := by
    ext X
    simp [F,extractBlock,hu,chordCentered,p,c]
  rw [hSet] at hL
  change μ {X | chordCentered i a b X i t ≤ z} ≤ _
  rw [hL]
  have hTail : ∀ᵐ X ∂μ, avoidanceBlockMeasure 1 a b 0 i (affineShift (p X) (c X) X) F ≤
      ENNReal.ofReal (4*Real.exp (-(k:ℝ))) := by
    filter_upwards [(hG.2.2 a b 0 i hab).1,hG.2.1] with X hP hO
    obtain ⟨ha,hb⟩ := chordCentered_endpoints i hab X
    have hO' : StrictlyOrdered (chordCentered i a b X) := fun j s => by
      simpa only [chordCentered,affineShift_apply,add_lt_add_iff_right] using hO j s
    have hP' : 0 < blockBridgeMeasure 1 a b 0 i (chordCentered i a b X)
        {Z | AcceptsBlock a b 0 i (chordCentered i a b X) Z} := by
      simpa only [chordCentered,blockBridgeMeasure_acceptance_affineShift] using hP
    simpa only [F,z,p,c,chordCentered,hu] using
      centeredBlock_snapshot_rank_bound hki hab hO' ha hb hP' u right hq
  exact (lintegral_mono_ae hTail).trans_eq (by simp)

end
end AggarwalHuang
