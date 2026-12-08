import AggarwalHuang.TallRectangleDensityRegularity
import AggarwalHuang.TallRectanglePreliminaryReduction

/-!
# The six Hölder improvements in Section 14.1

The count at every step uses the same cofinal aspects as the boundary
removal argument. Taking the common lower bound on the shrinkage
exponent makes all intermediate dimensions exact.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def tallHolderShrink : ℝ := (2:ℝ)^(-(1/7:ℝ))

def tallHolderTime (r : ℕ) : ℝ := 4*tallHolderShrink^(r+1)

def tallHolderExponent (r : ℕ) : ℝ := 3/4-(r:ℝ)/16

def tallHolderCutoff (r : ℕ) : ℝ := (4:ℝ)^(r+1)

def tallHolderAspectRoot (q r : ℕ) : ℕ := q^((2:ℕ)^(4000-250*r))

def tallHolderRank (q r k : ℕ) : ℕ := (tallHolderAspectRoot q r)^3*k

theorem tallHolderShrink_bounds : tallHolderShrink ∈ Ioo (3/4:ℝ) 1 := by
  have hP : tallHolderShrink^7 = 1/2 := by
    unfold tallHolderShrink
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num [Real.rpow_neg_one]
  have hA : 0 ≤ tallHolderShrink := Real.rpow_nonneg (by norm_num) _
  constructor
  · by_contra! h
    have h := pow_le_pow_left₀ hA h 7
    rw [hP] at h
    norm_num at h
  · by_contra! h
    have h := one_le_pow₀ h (n := 7)
    rw [hP] at h
    norm_num at h

theorem tallHolderTime_step (r : ℕ) : tallHolderTime (r+1) = tallHolderShrink*tallHolderTime r := by
  unfold tallHolderTime
  rw [pow_succ]
  ring

theorem tallHolderTime_last : tallHolderTime 6 = 2 := by
  unfold tallHolderTime tallHolderShrink
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  norm_num [Real.rpow_neg_one]

theorem tallHolderTime_bounds {r : ℕ} (hr : r ≤ 6) : tallHolderTime r ∈ Ico (2:ℝ) 4 := by
  have h := tallHolderShrink_bounds
  have hA : 0 ≤ tallHolderShrink := (show (0:ℝ) ≤ 3/4 by norm_num).trans h.1.le
  refine ⟨?_,?_⟩
  · rw [← tallHolderTime_last]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_iff_right_of_lt_one₀ ((show (0:ℝ)<3/4 by norm_num).trans h.1) h.2).mpr (by omega)) (by norm_num)
  · unfold tallHolderTime
    have hP : tallHolderShrink^(r+1) < 1 := pow_lt_one₀ hA h.2 (by omega)
    linarith only [hP]

theorem tallHolderExponent_step (r : ℕ) :
    (2*tallHolderExponent r-7/8)/2+3/8 = tallHolderExponent (r+1) := by
  simp only [tallHolderExponent,Nat.cast_add,Nat.cast_one]
  ring

theorem tallHolderExponent_density_bounds {r : ℕ} (hr : r < 6) :
    2*tallHolderExponent r-7/8 ∈ Icc (0:ℝ) (3/4) := by
  have hr' : (r:ℝ) ≤ 5 := by exact_mod_cast (Nat.le_of_lt_succ hr)
  unfold tallHolderExponent
  constructor <;> linarith only [hr',Nat.cast_nonneg (α := ℝ) r]

theorem tallHolderRank_first (q k : ℕ) :
    tallHolderRank q 0 k = (tallExactAspectRoot q)^3*k := by
  simp only [tallHolderRank,tallHolderAspectRoot,tallExactAspectRoot,mul_zero,Nat.sub_zero]
  with_unfolding_all rfl

private theorem nat_two_pow_le_three_mul_of_le {r s : ℕ} (h : r ≤ s) :
    (2:ℕ)^r ≤ 2^s*3 :=
  (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) h).trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))

theorem tallHolderRank_last_le {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ⌈(tallExactAspect q)^((2:ℝ)^(-(2000:ℤ)))*(k:ℝ)⌉₊ ≤ tallHolderRank q 6 k := by
  rw [tallExactAspect_holderCount,tallHolderRank,tallHolderAspectRoot,← pow_mul,
    show 4000-250*6 = 2500 by decide]
  apply Nat.mul_le_mul_right
  apply pow_le_pow_right₀ hq
  exact nat_two_pow_le_three_mul_of_le (by decide : (2001:ℕ) ≤ 2500)

/-- A log-squared failure bound on a family of exact outer rectangles. -/
def TallHolderRate (μ : Measure Ensemble) (B : ℝ) (F : ℕ → ℕ → Set Ensemble) : Prop :=
  ∃ C > 1, ∃ M > 0, ∃ c > 0,
    ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q → ∀ᶠ k : ℕ in atTop,
      μ (boundaryTallRectangleEvent ((tallExactAspectRoot q)^3*k) k 4 B (tallExactAspect q) \ F q k) ≤
        ENNReal.ofReal (M*Real.exp (-c*(Real.log (k:ℝ))^2))

/-- A relative estimate on the event supporting the improvement. -/
def TallHolderRelativeRate (μ : Measure Ensemble) (B : ℝ)
    (F G : ℕ → ℕ → Set Ensemble) : Prop :=
  ∃ C > 1, ∃ M > 0, ∃ c > 0,
    ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q → ∀ᶠ k : ℕ in atTop,
      μ ((boundaryTallRectangleEvent ((tallExactAspectRoot q)^3*k) k 4 B (tallExactAspect q) ∩
        F q k) \ G q k) ≤ ENNReal.ofReal (M*Real.exp (-c*(Real.log (k:ℝ))^2))

theorem tallHolderRate_of_relative {μ : Measure Ensemble} {B : ℝ}
    {F G : ℕ → ℕ → Set Ensemble} (hF : TallHolderRate μ B F)
    (hG : TallHolderRelativeRate μ B F G) : TallHolderRate μ B G := by
  obtain ⟨C₁,hC₁,M₁,hM₁,c₁,hc₁,hF⟩ := hF
  obtain ⟨C₂,hC₂,M₂,hM₂,c₂,hc₂,hG⟩ := hG
  let c := min c₁ c₂
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left ..),M₁+M₂,add_pos hM₁ hM₂,c,lt_min hc₁ hc₂,?_⟩
  intro q hq hC
  filter_upwards [hF q hq ((le_max_left ..).trans hC),hG q hq ((le_max_right ..).trans hC)]
    with k h₁ h₂
  let E := boundaryTallRectangleEvent ((tallExactAspectRoot q)^3*k) k 4 B (tallExactAspect q)
  have hSub : E \ G q k ⊆ (E \ F q k) ∪ ((E ∩ F q k) \ G q k) := by
    rintro X ⟨hE,hG⟩
    by_cases hF : X ∈ F q k
    · exact Or.inr ⟨⟨hE,hF⟩,hG⟩
    · exact Or.inl ⟨hE,hF⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hRate (e : ℝ) (he : c ≤ e) :
      Real.exp (-e*(Real.log (k:ℝ))^2) ≤ Real.exp (-c*(Real.log (k:ℝ))^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hRate c₁ (min_le_left ..)) hM₁.le)
    (mul_le_mul_of_nonneg_left (hRate c₂ (min_le_right ..)) hM₂.le)

def tallHolderIterationEvent (q k r : ℕ) (R : ℝ) : Set Ensemble :=
  tallImprovedHolderEvent k (tallHolderRank q r k) (tallExactAspect q) 1
    (tallHolderTime r) (tallHolderExponent r) R (tallHolderCutoff r)

def tallHolderDensityStepEvent (q k r : ℕ) (R : ℝ) : Set Ensemble :=
  tallDensityEvent k ((tallExactAspectRoot q)^3*k) (tallHolderRank q (r+1) k) (tallExactAspect q)
    (tallHolderTime (r+1)) (2*tallHolderExponent r-7/8) R (tallHolderCutoff (r+1))

/-- The (A=4), (D=1) specialization of Lemma 14.1 that starts the iteration. -/
def HasTallFirstHolderEstimate (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, TallHolderRate μ B fun q k =>
    tallFirstHolderEvent k ((tallExactAspectRoot q)^3*k) (tallExactAspect q) 1 (tallHolderTime 0)

/-- The applications of Proposition 14.6 followed by restricting to the
ranks corresponding to exponent (2^{-250}). -/
def HasTallHolderToDensity (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∀ r < 6, ∀ R ≥ 4, TallHolderRate μ B (fun q k => tallHolderIterationEvent q k r R) →
    ∃ R' ≥ 1, TallHolderRate μ B (fun q k => tallHolderDensityStepEvent q k r R')

/-- The applications of Proposition 14.5 at the density exponent
`2*tallHolderExponent r - 7/8`. -/
def HasTallDensityToHolder (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∀ r < 6, ∀ R ≥ 1, ∃ R' ≥ 4,
    TallHolderRelativeRate μ B (fun q k => tallHolderDensityStepEvent q k r R)
      (fun q k => tallHolderIterationEvent q k (r+1) R')

/-- Proposition 12.13 from the base probability and the two
quantitative implications in Chapter 14. -/
theorem hasTallImprovedHolderEstimate_of_density_steps {μ : Measure Ensemble}
    (hFirst : HasTallFirstHolderEstimate μ)
    (hHD : HasTallHolderToDensity μ) (hDH : HasTallDensityToHolder μ) :
    HasTallImprovedHolderEstimate μ := by
  intro B hB
  have hAll (r : ℕ) (hr : r ≤ 6) :
      ∃ R ≥ 4, TallHolderRate μ B (fun q k => tallHolderIterationEvent q k r R) := by
    induction r with
    | zero =>
      refine ⟨8,by norm_num,?_⟩
      obtain ⟨C,hC,M,hM,c,hc,hFirst⟩ := hFirst B hB
      refine ⟨C,hC,M,hM,c,hc,?_⟩
      intro q hq hqC
      filter_upwards [hFirst q hq hqC,eventually_gt_atTop (0:ℕ)] with k hk hK
      have hR : 4+Real.sqrt (2*tallHolderTime 0) ≤ 8 := by
        have hA := (tallHolderTime_bounds (r := 0) (by decide)).2
        have hS : Real.sqrt (2*tallHolderTime 0) ≤ 4 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hA]⟩
        linarith only [hS]
      have hEq := tallImprovedHolderEvent_eq_first_at_threeQuarters (n := tallHolderRank q 0 k)
        (D := 1) hK (tallExactAspect_one_le hq) (S := tallHolderCutoff 0) (by norm_num [tallHolderCutoff]) hR
      change _ ≤ _
      unfold tallHolderIterationEvent
      rw [show tallHolderExponent 0 = (3/4:ℝ) by norm_num [tallHolderExponent],hEq,
        tallHolderRank_first]
      exact hk
    | succ r ih =>
      obtain ⟨R,hR,hIHR⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨D,hD,hDEN⟩ := hHD B hB r (Nat.lt_of_succ_le hr) R hR hIHR
      obtain ⟨R',hR',hFinal⟩ := hDH B hB r (Nat.lt_of_succ_le hr) D hD
      exact ⟨R',hR',tallHolderRate_of_relative hDEN hFinal⟩
  obtain ⟨R,hR,C,hC,M,hM,c,hc,h⟩ := hAll 6 le_rfl
  refine ⟨R,hR,C,hC,M,hM,c,hc,?_⟩
  intro q hq hqC
  filter_upwards [h q hq hqC] with k hk
  refine (measure_mono (diff_subset_diff_right ?_)).trans hk
  unfold tallHolderIterationEvent
  rw [tallHolderTime_last,show tallHolderExponent 6 = (3/8:ℝ) by norm_num [tallHolderExponent],
    show tallHolderCutoff 6 = (2:ℝ)^14 by norm_num [tallHolderCutoff]]
  exact tallImprovedHolderEvent_mono_rank (tallHolderRank_last_le hq k)

end
end AggarwalHuang
