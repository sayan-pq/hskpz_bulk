import AggarwalHuang.GibbsChordSnapshot
import AggarwalHuang.RecenteringRankRigidity

/-!
# Two-time estimates for the Airy lines

For a pair separated by less than one time unit, place the higher
point at one endpoint of a unit Gibbs block. The stationary endpoint
errors bound the contribution of the other endpoint to the chord.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def airyRankScale (i : ℕ) : ℝ := ((i : ℝ)+1)^(-(1/3:ℝ))

theorem airyRankScale_pos (i : ℕ) : 0 < airyRankScale i :=
  Real.rpow_pos_of_pos (by positivity) _

theorem inv_rank_le_airyRankScale (i : ℕ) : (((i : ℝ)+1)⁻¹) ≤ airyRankScale i := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by norm_num)

def airyReferenceResidual (i : ℕ) (t : ℝ) (L : Ensemble) : ℝ :=
  L i t - airyReferenceHeight i t

theorem measurable_airyReferenceResidual (i : ℕ) (t : ℝ) :
    Measurable (airyReferenceResidual i t) :=
  (measurable_eval i t).sub_const _

theorem airyReferenceDeviation_point :
    ∃ B C c : ℝ, 0 < B ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ {A : Measure Ensemble}, Airy.IsStationaryAiryLaw A →
      ∀ (i : ℕ) (t u : ℝ), B*Real.log ((i : ℝ)+2) ≤ u →
        (A.map scaledParabolicAiry) {L | u*airyRankScale i ≤ |airyReferenceResidual i t L|} ≤
          ENNReal.ofReal (C*Real.exp (-c*u)) := by
  obtain ⟨B,C,c,hB,hC,hc,hTail⟩ := airyRankDeviation_exponential_rankScale
  refine ⟨B,C,c,hB,hC,hc,?_⟩
  intro A hA i t u hu
  have hE : MeasurableSet {L | u*airyRankScale i ≤ |airyReferenceResidual i t L|} :=
    measurableSet_le measurable_const (measurable_airyReferenceResidual i t).abs
  rw [Measure.map_apply measurable_scaledParabolicAiry hE]
  refine (measure_mono (t := {L : Ensemble | u*airyRankScale i ≤ |L i t + airyClassicalDepth i|}) ?_).trans
    (hTail hA t i u hu)
  intro L hL
  change u*airyRankScale i ≤ |scaledParabolicAiry L i t - airyReferenceHeight i t| at hL
  rw [scaledParabolicAiry_reference_error] at hL
  have h2 : 1 ≤ Real.sqrt 2 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
  exact hL.trans (div_le_self (abs_nonneg _) h2)

private theorem chordCentered_eq_airyReferenceResidual (i : ℕ) (a : ℝ) (t : UnitTime)
    (L : Ensemble) :
    chordCentered i a (a+1) L i (a+(t : ℝ)) =
      airyReferenceResidual i (a+(t : ℝ)) L -
      ((1-(t : ℝ))*airyReferenceResidual i a L + (t : ℝ)*airyReferenceResidual i (a+1) L) +
        (t : ℝ)*(1-(t : ℝ))/Real.sqrt 2 := by
  rw [chordCentered_apply i (show a < a+1 by linarith)]
  simp only [airyReferenceResidual, airyReferenceHeight_eq_classicalDepth]
  rw [show a + (t:ℝ) - a = (t:ℝ) by ring, show a+1-a = 1 by ring, div_one]
  ring

private theorem bridgePointDeviation_le_sqrt_endpointDist (t : UnitTime) (right : Bool) :
    bridgePointDeviation t ≤ Real.sqrt (if right then 1-(t : ℝ) else (t : ℝ)) := by
  apply Real.sqrt_le_sqrt
  cases right
  · simp only [Bool.false_eq_true, if_false]
    nlinarith only [sq_nonneg (t:ℝ)]
  · simp only [if_true]
    nlinarith only [sq_nonneg (1-(t:ℝ))]

private theorem airyReferenceEndpointDrop
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (i : ℕ) (a : ℝ) (t : UnitTime) (ht : (t : ℝ) ∈ Ioo 0 1) (right : Bool)
    {u P : ℝ} (hP : 0 ≤ P)
    (hPoint : ∀ s, μ {L | u*airyRankScale i ≤ |airyReferenceResidual i s L|} ≤ ENNReal.ofReal P)
    {w : ℝ} (hw : 0 < w) (hDrift : 4*(if right then 1-(t:ℝ) else (t:ℝ)) ≤ w)
    (hLevel : u*airyRankScale i * (4*(if right then 1-(t:ℝ) else (t:ℝ))) ≤ w) :
    μ {L | w < airyReferenceResidual i (if right then a+1 else a) L -
          airyReferenceResidual i (a+(t : ℝ)) L} ≤
      ENNReal.ofReal (2*P + 4*Real.exp (5*((i+1 : ℕ):ℝ) -
        (9/200)*(w/(4*Real.sqrt (if right then 1-(t:ℝ) else (t:ℝ))))^2)) := by
  let h := if right then 1-(t:ℝ) else (t:ℝ)
  let R := w/(4*Real.sqrt h)
  let F (s : ℝ) : Set Ensemble := {L | u*airyRankScale i ≤ |airyReferenceResidual i s L|}
  let D : Set Ensemble := {L | chordCentered i a (a+1) L i (a+(t:ℝ)) < -bridgePointDeviation t * R}
  let H : Set Ensemble := {L | w < airyReferenceResidual i (if right then a+1 else a) L -
          airyReferenceResidual i (a+(t : ℝ)) L}
  have hh : 0 < h := by cases right <;> simp [h,ht.1,sub_pos.mpr ht.2]
  have hR : 0 < R := div_pos hw (mul_pos (by norm_num) (Real.sqrt_pos.mpr hh))
  have hb : a < a+1 := by linarith
  have hS : Real.sqrt (a+1-a) = 1 := by rw [show a+1-a=1 by ring,Real.sqrt_one]
  have hT : physicalTime a (a+1) t = a+(t:ℝ) := by
    rw [physicalTime_apply,show a+1-a=1 by ring,one_mul]
  have hD := gibbs_chordCentered_snapshot_tail hG i hb t ht hR
  rw [hS,hT,neg_mul,one_mul] at hD
  change μ D ≤ _ at hD
  have hSub : H ⊆ (F a ∪ F (a+1)) ∪ D := by
    intro L hL
    by_contra hBad
    change ¬ ((L ∈ F a ∨ L ∈ F (a+1)) ∨ L ∈ D) at hBad
    rcases (not_or.mp hBad) with ⟨hF,hD⟩
    rcases (not_or.mp hF) with ⟨hFa,hFb⟩
    have hFa' : |airyReferenceResidual i a L| < u*airyRankScale i := lt_of_not_ge hFa
    have hFb' : |airyReferenceResidual i (a+1) L| < u*airyRankScale i := lt_of_not_ge hFb
    have hGood : -bridgePointDeviation t * R ≤ chordCentered i a (a+1) L i (a+(t:ℝ)) :=
      le_of_not_gt hD
    change w < airyReferenceResidual i (if right then a+1 else a) L -
      airyReferenceResidual i (a+(t:ℝ)) L at hL
    have hBound : |airyReferenceResidual i (a+1) L - airyReferenceResidual i a L| ≤
        2*(u*airyRankScale i) := by
      refine (abs_sub _ _).trans ?_
      linarith only [hFa',hFb']
    have hEnd : h * |airyReferenceResidual i (a+1) L - airyReferenceResidual i a L| ≤ w/2 := by
      have hMul := mul_le_mul_of_nonneg_left hBound hh.le
      change u*airyRankScale i * (4*h) ≤ w at hLevel
      linarith only [hMul,hLevel]
    have hParab : (t:ℝ)*(1-(t:ℝ))/Real.sqrt 2 ≤ h := by
      have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
      apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ)))).mpr
      refine le_trans ?_ (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hh.le)
      cases right
      · change (t:ℝ)*(1-(t:ℝ)) ≤ (t:ℝ)
        nlinarith only [sq_nonneg (t:ℝ)]
      · change (t:ℝ)*(1-(t:ℝ)) ≤ 1-(t:ℝ)
        nlinarith only [sq_nonneg (1-(t:ℝ))]
    have hDeviation : bridgePointDeviation t * R ≤ w/4 := by
      refine (mul_le_mul_of_nonneg_right (bridgePointDeviation_le_sqrt_endpointDist t right) hR.le).trans_eq ?_
      change Real.sqrt h * (w/(4*Real.sqrt h)) = w/4
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hh)]
    have hHeld : h ≤ w/4 := by
      change 4*h ≤ w at hDrift
      linarith only [hDrift]
    rw [chordCentered_eq_airyReferenceResidual] at hGood
    have hLo := mul_le_mul_of_nonneg_left (neg_le_abs (airyReferenceResidual i (a+1) L -
      airyReferenceResidual i a L)) hh.le
    have hHi := mul_le_mul_of_nonneg_left (le_abs_self (airyReferenceResidual i (a+1) L -
      airyReferenceResidual i a L)) hh.le
    cases right
    · simp only [h,Bool.false_eq_true,if_false] at hLo hHi hEnd hHeld hParab hL
      nlinarith only [hGood,hDeviation,hL,hLo,hEnd,hHeld,hParab]
    · simp only [h,if_true] at hLo hHi hEnd hHeld hParab hL
      nlinarith only [hGood,hDeviation,hL,hHi,hEnd,hHeld,hParab]
  change μ H ≤ _
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add (hPoint a) (hPoint (a+1)))) hD).trans_eq ?_
  rw [← ENNReal.ofReal_add hP hP,← ENNReal.ofReal_add (add_nonneg hP hP) (by positivity)]
  congr 1
  ring


/-- An increment on a small interval has a contribution from fixed-time
errors and a Gaussian contribution with the local bridge variance. -/
theorem airyReferenceIncrement_le
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (i : ℕ) {a b : ℝ} (hab : b-a ∈ Ioo (0:ℝ) 1)
    {u P : ℝ} (hP : 0 ≤ P)
    (hPoint : ∀ s, μ {L | u*airyRankScale i ≤ |airyReferenceResidual i s L|} ≤ ENNReal.ofReal P)
    {w : ℝ} (hw : 0 < w) (hDrift : 4*(b-a) ≤ w)
    (hLevel : u*airyRankScale i * (4*(b-a)) ≤ w) :
    μ {L | w < |airyReferenceResidual i a L - airyReferenceResidual i b L|} ≤
      ENNReal.ofReal (4*P + 8*Real.exp
        (5*((i+1 : ℕ):ℝ) - (9/200)*(w/(4*Real.sqrt (b-a)))^2)) := by
  let h := b-a
  let s : UnitTime := ⟨h,hab.1.le,hab.2.le⟩
  let t : UnitTime := ⟨1-h,(sub_pos.mpr hab.2).le,sub_le_self _ hab.1.le⟩
  let M := 2*P + 4*Real.exp (5*((i+1 : ℕ):ℝ) - (9/200)*(w/(4*Real.sqrt h))^2)
  let F : Set Ensemble := {L | w < airyReferenceResidual i a L - airyReferenceResidual i b L}
  let G : Set Ensemble := {L | w < airyReferenceResidual i b L - airyReferenceResidual i a L}
  have hLeft : μ F ≤ ENNReal.ofReal M := by
    have he : a + (s : ℝ) = b := by dsimp only [s,h]; ring
    simpa only [Bool.false_eq_true,if_false,he] using
      airyReferenceEndpointDrop hG i a s hab false hP hPoint hw hDrift hLevel
  have hRight : μ G ≤ ENNReal.ofReal M := by
    have ht : (t : ℝ) ∈ Ioo (0:ℝ) 1 :=
      ⟨sub_pos.mpr hab.2,sub_lt_self _ hab.1⟩
    have hT : 1-(t : ℝ) = h := by dsimp only [t]; ring
    have hA : (b-1)+1 = b := by ring
    have hB : (b-1)+(t : ℝ) = a := by dsimp only [t,h]; ring
    have hDr : 4*(if true then 1-(t : ℝ) else (t : ℝ)) ≤ w := by
      simpa only [if_true,hT] using hDrift
    have hLv : u*airyRankScale i * (4*(if true then 1-(t : ℝ) else (t : ℝ))) ≤ w := by
      simpa only [if_true,hT] using hLevel
    simpa only [if_true,hT,hA,hB] using
      airyReferenceEndpointDrop hG i (b-1) t ht true hP hPoint hw hDr hLv
  have hSub : {L | w < |airyReferenceResidual i a L - airyReferenceResidual i b L|} ⊆ F ∪ G := by
    intro L hL
    by_contra h'
    change ¬ ((w < airyReferenceResidual i a L - airyReferenceResidual i b L) ∨
      (w < airyReferenceResidual i b L - airyReferenceResidual i a L)) at h'
    rcases not_or.mp h' with ⟨hF,hG⟩
    have hF' := le_of_not_gt hF
    have hG' := le_of_not_gt hG
    have hAbs : |airyReferenceResidual i a L - airyReferenceResidual i b L| ≤ w :=
      abs_le.mpr ⟨by linarith only [hG'],hF'⟩
    exact (show w < |airyReferenceResidual i a L - airyReferenceResidual i b L| from hL).not_ge hAbs
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hLeft hRight).trans_eq ?_))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  rw [← ENNReal.ofReal_add hM hM]
  congr 1
  dsimp only [M,h]
  ring

end

end AggarwalHuang
