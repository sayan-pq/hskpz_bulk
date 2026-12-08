import AggarwalHuang.DysonLinearBottomTail
import AggarwalHuang.TallDysonBottomComparison
import AggarwalHuang.CenteredBottomBridgeTails

/-!
# The improved bottom snapshot for an exterior with dispersed endpoints
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The slope condition on heights above the bottom of the specified
prefix, in increasing rank order from that bottom. -/
def linearEndpointGap (m : ℕ) (s a M : ℝ) : Set Ensemble :=
  {X | ∀ j : Fin (m+1), a*(j.val:ℝ)-M ≤ X j.rev.val s-X m s}

private theorem measurableSet_linearEndpointGap (m : ℕ) (s a b c M : ℝ)
    (hs : s ≤ a ∨ b ≤ s) :
    MeasurableSet[exteriorSigma 0 m a b] (linearEndpointGap m s c M) := by
  change MeasurableSet[exteriorSigma 0 m a b]
    {X | ∀ j : Fin (m+1), c*(j.val:ℝ)-M ≤ X j.rev.val s-X m s}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro j
  have hJ := measurable_eval_exterior 0 m j.rev.val a b s (by
    simp
    exact fun h => hs.resolve_left (not_le.mpr h))
  have hM := measurable_eval_exterior 0 m m a b s (by
    simp
    exact fun h => hs.resolve_left (not_le.mpr h))
  exact measurableSet_le measurable_const (hJ.sub hM)

/-- Conditional application of a dispersed-endpoint Dyson bound to a
Brownian Gibbs block, in either time direction. The comparison lowers
the distant endpoint to a common pin. -/
theorem gibbs_chordCentered_bottom_linear_tail {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {m : ℕ} {a b : ℝ} (hab : a < b)
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (right : Bool)
    {c M t : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    let u₀ := if right then 1-(u:ℝ) else (u:ℝ)
    let s := if right then b else a
    let τ := (b-a)*(u₀/(1-u₀))
    let Q := dysonLinearBottomError (m+1) c M τ t
    μ (linearEndpointGap m s c M ∩
      {X | chordCentered m a b X m (physicalTime a b u) < -(1-u₀)*Q}) ≤
      ENNReal.ofReal (4*((m+1:ℕ):ℝ)^2*Real.exp (-t^2)) := by
  intro u₀ s τ Q
  let r := if right then a else b
  let p := removeChordSlope m a b
  let q := removeChordIntercept m a b
  let E := linearEndpointGap m s c M
  let F : Set (Block m) := {Y | Y (Fin.last m) u < -(1-u₀)*Q}
  let ε := ENNReal.ofReal (4*((m+1:ℕ):ℝ)^2*Real.exp (-t^2))
  have hu₀ : 0 < u₀ := by cases right <;> simp [u₀,hu,sub_pos.mpr hu']
  have hu₁ : u₀ < 1 := by cases right <;> simp [u₀,hu',hu]
  have hτ : 0 < τ := mul_pos (sub_pos.mpr hab) (div_pos hu₀ (sub_pos.mpr hu₁))
  have hp : Measurable[exteriorSigma 0 m a b] p :=
    ((measurable_eval_exterior 0 m m a b a (by simp)).sub
      (measurable_eval_exterior 0 m m a b b (by simp))).div_const _
  have hq : Measurable[exteriorSigma 0 m a b] q :=
    (measurable_eval_exterior 0 m m a b a (by simp)).neg.sub (hp.mul_const a)
  have hE : MeasurableSet[exteriorSigma 0 m a b] E :=
    measurableSet_linearEndpointGap _ _ _ _ _ _ (by cases right <;> simp [s])
  have hE' : MeasurableSet E := exteriorSigma_le 0 m a b E hE
  have hF : MeasurableSet F := measurableSet_lt
    ((continuous_eval_const u).measurable.comp (measurable_pi_apply _)) measurable_const
  have hL := (hG.conditional_affineShift hab 0 m hp hq hF).2 E hE
  have hSet : (fun X => extractBlock a b 0 m (affineShift (p X) (q X) X)) ⁻¹' F =
      {X | chordCentered m a b X m (physicalTime a b u) < -(1-u₀)*Q} := by
    ext X
    simp [F,extractBlock,chordCentered,p,q]
  rw [hSet] at hL
  change μ (E ∩ _) ≤ _
  rw [hL]
  have hEach : ∀ᵐ X ∂(μ.restrict E),
      avoidanceBlockMeasure 1 a b 0 m (affineShift (p X) (q X) X) F ≤ ε := by
    filter_upwards [ae_restrict_of_ae (s := E) (hG.2.2 a b 0 m hab).1,
      ae_restrict_of_ae (s := E) hG.2.1,ae_restrict_mem hE'] with X hP hO hX
    let Y := chordCentered m a b X
    obtain ⟨ha,hb⟩ := chordCentered_endpoints m hab X
    have hYs : Y m s = 0 := by cases right <;> simp [s,Y,ha,hb]
    have hYr : Y m r = 0 := by cases right <;> simp [r,Y,ha,hb]
    have hO' : StrictlyOrdered Y := fun j u => by
      simpa only [Y,chordCentered,affineShift_apply,add_lt_add_iff_right] using hO j u
    have hP' : 0 < blockBridgeMeasure 1 a b 0 m Y {Z | AcceptsBlock a b 0 m Y Z} := by
      simpa only [Y,chordCentered,blockBridgeMeasure_acceptance_affineShift] using hP
    have hOrder : StrictAnti (fun j : ℕ => Y j r) := strictAnti_nat_of_succ_lt fun j => hO' j r
    have hFar (j : Fin (m+1)) : 0 ≤ Y j.val r :=
      hYr ▸ hOrder.antitone (show j.val ≤ m by have hj := j.isLt; omega)
    have hBridge := avoidanceBlockMeasure_bottomTail_le_dysonMotion_direction
      hab hO' 0 right hFar hP' hu hu' (-Q)
    let Z := physicalDysonBottomStart (m := m) Y s 0 hO'
    have hZ (j : Fin (m+1)) : Z.val j = Y j.rev.val s := sub_zero _
    have hZ₀ : Z.val 0 = 0 := by
      rw [hZ,Fin.rev_zero]
      exact hYs
    have hGap (j : Fin (m+1)) : c*(j.val:ℝ)-M ≤ Z.val j-Z.val 0 := by
      rw [hZ j,hZ 0,Fin.rev_zero]
      change c*(j.val:ℝ)-M ≤ chordCentered m a b X j.rev.val s-chordCentered m a b X m s
      simp only [chordCentered,affineShift_apply,add_sub_add_right_eq_sub]
      exact hX j
    have hMotion := dysonMotionMeasure_bottom_le_of_linear_separation Z hc hM hτ ht hGap
    change dysonMotionMeasure τ Z {v | v 0 ≤ Z.val 0-Q} ≤ ε at hMotion
    rw [hZ₀,zero_sub] at hMotion
    have hSet' : {Y : Block m | Y (Fin.last m) u < 0+(1-u₀)*(-Q)} = F := by
      simp only [zero_add,mul_neg,neg_mul,F]
    change avoidanceBlockMeasure 1 a b 0 m Y _ ≤ _
    apply le_trans _ hMotion
    exact hSet' ▸ hBridge
  refine (lintegral_mono_ae hEach).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

end
end AggarwalHuang
