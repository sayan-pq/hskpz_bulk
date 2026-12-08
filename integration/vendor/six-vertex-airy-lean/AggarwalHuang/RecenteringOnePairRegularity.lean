import AggarwalHuang.RecenteringOnScaleEstimates

/-!
# The two-time estimate in Lemma 7.3

Resampling the first `k` curves with the affine chord of the last of
these curves removed reduces the increment estimate to the bottom
curve comparison with a watermelon. The chosen affine shift depends
measurably on exterior endpoint data.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def onePairAllowance (i : ℕ) (A B d : ℝ) : ℝ :=
  4 * Real.sqrt (((i : ℝ)+1)*d) + 3*(A+B)*onScaleTime (i+1)*d +
    ((i : ℝ)+1) ^ (-(50 : ℝ))

/-- Lemma 7.3, with its padded MED interval and symmetric increment. -/
def HasOnePairRegularity (μ : Measure Ensemble) : Prop :=
  ∃ C > 1, ∀ (i : ℕ) (A B : ℝ), 1 ≤ A → 1 ≤ B → ∀ (t s : ℝ),
    t ∈ onScaleInterval (i+1) A → s ∈ onScaleInterval (i+1) A → t ≤ s →
    μ ({L | onePairAllowance i A B (s-t) ≤ |L i s - L i t|} ∩
      mediumEvent i (-B*onScaleTime (i+1)^2) (B*onScaleTime (i+1)^2)
        (Icc (t-onScaleTime (i+1)) (s+onScaleTime (i+1)))) ≤
      ENNReal.ofReal (C * Real.exp (-(Real.log (i+1 : ℕ))^3))

def CenteredBottomBridgeTailBound (C : ℝ) : Prop :=
  ∀ (i : ℕ) (a b : ℝ), a < b → ∀ (L : Ensemble),
    StrictlyOrdered L → L i a = 0 → L i b = 0 →
    0 < blockBridgeMeasure 1 a b 0 i L {Z | AcceptsBlock a b 0 i L Z} →
    ∀ w : UnitTime,
      (avoidanceBlockMeasure 1 a b 0 i L
        {Z | Z (Fin.last i) w ≤ -4 * Real.sqrt (((i : ℝ)+1)*(physicalTime a b w-a)) -
          ((i : ℝ)+1) ^ (-(50 : ℝ))} ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3))) ∧
      (avoidanceBlockMeasure 1 a b 0 i L
        {Z | Z (Fin.last i) w ≤ -4 * Real.sqrt (((i : ℝ)+1)*(b-physicalTime a b w)) -
          ((i : ℝ)+1) ^ (-(50 : ℝ))} ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)))

/-- The bottom-curve probability estimate after both endpoints of
the last bridge have been placed at zero. It is the output of the
watermelon comparison (Lemma 4.7 and the second part of Lemma 4.32). -/
def HasCenteredBottomBridgeTails : Prop :=
  ∃ C > 1, CenteredBottomBridgeTailBound C

def removeChordSlope (i : ℕ) (a b : ℝ) (L : Ensemble) : ℝ :=
  (L i a - L i b)/(b-a)

def removeChordIntercept (i : ℕ) (a b : ℝ) (L : Ensemble) : ℝ :=
  -L i a - removeChordSlope i a b L * a

def chordCentered (i : ℕ) (a b : ℝ) (L : Ensemble) : Ensemble :=
  affineShift (removeChordSlope i a b L) (removeChordIntercept i a b L) L

theorem chordCentered_eval (i j : ℕ) {a b : ℝ} (hab : a < b) (L : Ensemble) (t : ℝ) :
    chordCentered i a b L j t =
      L j t - (L i a + (t-a)/(b-a)*(L i b-L i a)) := by
  simp only [chordCentered, affineShift_apply, removeChordIntercept, removeChordSlope]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem chordCentered_apply (i : ℕ) {a b : ℝ} (hab : a < b) (L : Ensemble) (t : ℝ) :
    chordCentered i a b L i t =
      L i t - (L i a + (t-a)/(b-a)*(L i b-L i a)) :=
  chordCentered_eval i i hab L t

theorem chordCentered_endpoints (i : ℕ) {a b : ℝ} (hab : a < b) (L : Ensemble) :
    chordCentered i a b L i a = 0 ∧ chordCentered i a b L i b = 0 := by
  simp [chordCentered_apply i hab, sub_ne_zero.mpr hab.ne']

theorem physicalTime_unitTimeOfInterval {a b : ℝ} (hab : a < b) (t : CompactTime a b) :
    physicalTime a b (unitTimeOfInterval a b hab t) = (t : ℝ) := by
  rw [physicalTime_apply, unitTimeOfInterval_val]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

private theorem chordCentered_bottom_tail {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {C : ℝ}
    (h : CenteredBottomBridgeTailBound C)
    (i : ℕ) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (right : Bool) :
    μ {L | chordCentered i a b L i t ≤ -4 * Real.sqrt (((i : ℝ)+1)*(if right then b-t else t-a)) -
      ((i : ℝ)+1) ^ (-(50 : ℝ))} ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
  let w := unitTimeOfInterval a b hab ⟨t,ht⟩
  have hw : physicalTime a b w = t := physicalTime_unitTimeOfInterval hab ⟨t,ht⟩
  let p := removeChordSlope i a b
  let q := removeChordIntercept i a b
  have hp : Measurable[exteriorSigma 0 i a b] p :=
    ((measurable_eval_exterior 0 i i a b a (by simp)).sub
      (measurable_eval_exterior 0 i i a b b (by simp))).div_const _
  have hq : Measurable[exteriorSigma 0 i a b] q :=
    (measurable_eval_exterior 0 i i a b a (by simp)).neg.sub (hp.mul_const a)
  let x := -4 * Real.sqrt (((i : ℝ)+1)*(if right then b-t else t-a)) - ((i : ℝ)+1)^(-(50 : ℝ))
  let F : Set (Block i) := {Z | Z (Fin.last i) w ≤ x}
  have hF : MeasurableSet F := measurableSet_le
    ((continuous_eval_const w).measurable.comp (measurable_pi_apply _)) measurable_const
  have hL := (hG.conditional_affineShift hab 0 i hp hq hF).2 univ MeasurableSet.univ
  rw [univ_inter, Measure.restrict_univ] at hL
  have hSet : (fun L => extractBlock a b 0 i (affineShift (p L) (q L) L)) ⁻¹' F =
      {L | chordCentered i a b L i t ≤ x} := by
    ext L
    simp [F, extractBlock, hw, chordCentered, p, q]
  rw [hSet] at hL
  change μ {L | chordCentered i a b L i t ≤ x} ≤ _
  rw [hL]
  have hPos := (hG.2.2 a b 0 i hab).1
  have hTail : ∀ᵐ L ∂μ, avoidanceBlockMeasure 1 a b 0 i (affineShift (p L) (q L) L) F ≤
      ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
    filter_upwards [hPos,hG.2.1] with L hP hO
    obtain ⟨ha,hb⟩ := chordCentered_endpoints i hab L
    have hR : StrictlyOrdered (chordCentered i a b L) := fun j s => by
      simpa only [chordCentered, affineShift_apply, add_lt_add_iff_right] using hO j s
    have hA : 0 < blockBridgeMeasure 1 a b 0 i (chordCentered i a b L)
        {Z | AcceptsBlock a b 0 i (chordCentered i a b L) Z} := by
      simpa only [chordCentered, blockBridgeMeasure_acceptance_affineShift] using hP
    obtain ⟨hl,hr⟩ := h i a b hab (chordCentered i a b L) hR ha hb hA w
    cases right
    · simpa only [F,x,Bool.false_eq_true,if_false,hw,chordCentered,p,q] using hl
    · simpa only [F,x,if_true,hw,chordCentered,p,q] using hr
  exact (lintegral_mono_ae hTail).trans_eq (by simp)

theorem medium_residual_bound {m : ℕ} {D : Set ℝ} {R : ℝ} {L : Ensemble}
    (h : L ∈ mediumEvent m (-R) R D) {t : ℝ} (ht : t ∈ D) :
    |L m t + t^2 / Real.sqrt 2| ≤ R := by
  have ht' := h t ht
  change -R ≤ -L m t - t^2/Real.sqrt 2 ∧ -L m t - t^2/Real.sqrt 2 ≤ R at ht'
  exact abs_le.mpr ⟨by linarith [ht'.2], by linarith [ht'.1]⟩

theorem interval_abs_le {k : ℕ} {A t : ℝ} (ht : t ∈ onScaleInterval k A) :
    |t| ≤ A*onScaleTime k := abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩

private theorem increment_of_medium_residual {m : ℕ} {L : Ensemble} {a b A R S : ℝ}
    (hab : a < b)
    (hA : |a| + |b| ≤ 3*A*S)
    (ha : |L m a + a^2/Real.sqrt 2| ≤ R) (hb : |L m b + b^2/Real.sqrt 2| ≤ R) :
    |L m b - L m a| ≤ 2*R + 3*A*S*(b-a) := by
  have hOne : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt (by norm_num) (by norm_num) |>.2 (by norm_num)
  have hPara : |(b^2-a^2)/Real.sqrt 2| ≤ 3*A*S*(b-a) := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), show b^2-a^2 = (b-a)*(b+a) by ring, abs_mul,
      abs_of_pos (sub_pos.mpr hab)]
    calc
      _ ≤ (b-a)*|b+a| := div_le_self (mul_nonneg (sub_nonneg.mpr hab.le) (abs_nonneg _)) hOne
      _ ≤ (b-a)*(|a|+|b|) := mul_le_mul_of_nonneg_left (by
        simpa only [add_comm] using abs_add_le b a) (sub_nonneg.mpr hab.le)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hab.le)
        simpa only [mul_comm (b-a)] using h
  have hDecomp : L m b - L m a = (L m b + b^2/Real.sqrt 2) -
      (L m a + a^2/Real.sqrt 2) - (b^2-a^2)/Real.sqrt 2 := by ring
  rw [hDecomp]
  exact (abs_sub _ _).trans (by
    have h := (abs_sub (L m b + b^2/Real.sqrt 2) (L m a+a^2/Real.sqrt 2)).trans (add_le_add hb ha)
    linarith only [h,hPara])

private theorem chord_allowance_of_medium {m : ℕ} {L : Ensemble} {a b A B S d : ℝ}
    (hab : a < b) (hS : 0 < S) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hL : S ≤ b-a) (hTime : |a|+|b| ≤ 3*A*S)
    (ha : |L m a+a^2/Real.sqrt 2| ≤ B*S^2)
    (hb : |L m b+b^2/Real.sqrt 2| ≤ B*S^2) :
    |(d/(b-a))*(L m b-L m a)| ≤ 3*(A+B)*S*d := by
  have hInc := increment_of_medium_residual (S := S) hab hTime ha hb
  rw [abs_mul, abs_of_nonneg (div_nonneg hd (sub_nonneg.mpr hab.le))]
  have hBTerm := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 2*B*S by positivity)
  have hInc' : |L m b-L m a| ≤ (3*(A+B)*S)*(b-a) := by
    have hDiff : 0 ≤ B*S*(b-a) := mul_nonneg (mul_nonneg hB hS.le) (sub_nonneg.mpr hab.le)
    nlinarith only [hInc,hBTerm,hDiff]
  apply (mul_le_mul_of_nonneg_left hInc' (div_nonneg hd (sub_nonneg.mpr hab.le))).trans_eq
  field_simp [sub_ne_zero.mpr hab.ne']

set_option maxHeartbeats 1200000 in
/-- Lemma 7.3 follows from the centered bottom-curve comparison. -/
theorem hasOnePairRegularity_of_bottomBridgeTails
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hTail : HasCenteredBottomBridgeTails) : HasOnePairRegularity μ := by
  obtain ⟨C,hC,hBound⟩ := hTail
  refine ⟨2*C, by linarith, fun i A B hA hB t s ht hs hts => ?_⟩
  let S := onScaleTime (i+1)
  let d := s-t
  let z := 4 * Real.sqrt (((i : ℝ)+1)*d) + ((i : ℝ)+1) ^ (-(50 : ℝ))
  let E := mediumEvent i (-B*S^2) (B*S^2) (Icc (t-S) (s+S))
  let V := {L : Ensemble | onePairAllowance i A B d ≤ |L i s-L i t|}
  let G₁ := {L | chordCentered i t (s+S) L i s ≤ -z}
  let G₂ := {L | chordCentered i (t-S) s L i t ≤ -z}
  have hS : 0 < S := onScaleTime_pos (by omega)
  have hd : 0 ≤ d := sub_nonneg.mpr hts
  have hLeft : t < s+S := by linarith
  have hRight : t-S < s := by linarith
  have hSub : V ∩ E ⊆ G₁ ∪ G₂ := by
    rintro L ⟨hV,hE⟩
    have hMed : L ∈ mediumEvent i (-(B*S^2)) (B*S^2) (Icc (t-S) (s+S)) := by
      change L ∈ mediumEvent i (-B*S^2) (B*S^2) (Icc (t-S) (s+S)) at hE
      simpa only [neg_mul] using hE
    have hZ : onePairAllowance i A B d = z + 3*(A+B)*S*d := by simp [onePairAllowance,z,S]; ring
    have hAbs : z + 3*(A+B)*S*d ≤ |L i s-L i t| := by
      change onePairAllowance i A B d ≤ _ at hV
      rwa [hZ] at hV
    have hTb : |t| ≤ A*S := interval_abs_le ht
    have hSb : |s| ≤ A*S := interval_abs_le hs
    have hB' : 0 ≤ B := by linarith
    have htIn : t ∈ Icc (t-S) (s+S) := ⟨by linarith, hLeft.le⟩
    have hsIn : s ∈ Icc (t-S) (s+S) := ⟨hRight.le, by linarith⟩
    have hLeftIn : t-S ∈ Icc (t-S) (s+S) := ⟨le_rfl, by linarith⟩
    have hRightIn : s+S ∈ Icc (t-S) (s+S) := ⟨by linarith, le_rfl⟩
    have hSplit : L i s-L i t ≤ -(z + 3*(A+B)*S*d) ∨
        z + 3*(A+B)*S*d ≤ L i s-L i t := by
      by_cases hsign : 0 ≤ L i s-L i t
      · exact Or.inr (by rwa [abs_of_nonneg hsign] at hAbs)
      · rw [abs_of_neg (not_le.mp hsign)] at hAbs
        exact Or.inl (by linarith only [hAbs])
    rcases hSplit with hDown | hUp
    · left
      have hTime : |t|+|s+S| ≤ 3*A*S := by
        have h := abs_add_le s S
        rw [abs_of_pos hS] at h
        nlinarith only [h,hTb,hSb,mul_nonneg (sub_nonneg.mpr hA) hS.le]
      have hC := chord_allowance_of_medium hLeft hS hB' hd (by linarith) hTime
        (medium_residual_bound hMed htIn) (medium_residual_bound hMed hRightIn)
      have hh := (abs_le.mp hC).1
      change chordCentered i t (s+S) L i s ≤ _
      rw [chordCentered_apply i hLeft]
      change L i s - (L i t + d / (s+S-t)*(L i (s+S)-L i t)) ≤ -z
      exact by linarith only [hh,hDown]
    · right
      have hTime : |t-S|+|s| ≤ 3*A*S := by
        have h := abs_sub t S
        rw [abs_of_pos hS] at h
        nlinarith only [h,hTb,hSb,mul_nonneg (sub_nonneg.mpr hA) hS.le]
      have hC := chord_allowance_of_medium hRight hS hB' hd (by linarith) hTime
        (medium_residual_bound hMed hLeftIn) (medium_residual_bound hMed hsIn)
      have hh := (abs_le.mp hC).2
      change chordCentered i (t-S) s L i t ≤ _
      rw [chordCentered_apply i hRight]
      have hRearrange :
          L i t - (L i (t-S) + (t-(t-S))/(s-(t-S))*(L i s-L i (t-S))) =
          L i t-L i s + (d/(s-(t-S)))*(L i s-L i (t-S)) := by
        dsimp [d]
        field_simp [sub_ne_zero.mpr hRight.ne']
        ring
      rw [hRearrange]
      exact by linarith only [hh,hUp]
  have hz : -z = -4 * Real.sqrt (((i : ℝ)+1)*(s-t)) - ((i : ℝ)+1) ^ (-(50 : ℝ)) := by
    dsimp [z,d]
    ring
  have h1 : μ G₁ ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
    have h := chordCentered_bottom_tail hG hBound i hLeft (t := s) ⟨hts, by linarith⟩ false
    simpa only [G₁,hz,Bool.false_eq_true,if_false] using h
  have h2 : μ G₂ ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
    have h := chordCentered_bottom_tail hG hBound i hRight (t := t) ⟨by linarith,hts⟩ true
    simpa only [G₂,hz,if_true] using h
  apply ((measure_mono hSub).trans (measure_union_le _ _)).trans
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end

end AggarwalHuang
