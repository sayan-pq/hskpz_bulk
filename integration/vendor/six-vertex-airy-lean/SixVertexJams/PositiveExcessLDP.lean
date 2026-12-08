import SixVertexJams.FixedRowSaturation

/-!
# The large-deviation principle for the positive excess

The open-set lower and closed-set upper bounds are written as eventual
exponential inequalities for every strict test exponent. This also handles
sets disjoint from the deterministic compact interval of possible excesses.
-/

namespace SixVertexJams.Probe

open Filter Set Spectral
open scoped Topology BigOperators

noncomputable section

/-- The compact interval supporting the positive excess. -/
def excessSupport (P : Parameters) (y : ℝ) : Set ℝ := Icc 0 (1 - arcticGraph P y)

def excessRate (P : Parameters) (y : ℝ) (w : ℝ) : EReal :=
  open Classical in
  if w ∈ excessSupport P y then (closedArcticRate P y (arcticGraph P y + w) : EReal) else ⊤

/-- The excess above the limiting arctic graph, with negative values truncated to zero. -/
def positiveExcess {n : ℕ} (P : Parameters) (y : ℝ) (r : Fin (n + 1)) (σ : Configuration (n + 1)) : ℝ :=
  max 0 ((exitPosition σ r : ℝ) / (n + 1 : ℝ) - arcticGraph P y)

def positiveExcessMass {n : ℕ} (P : Parameters) (y : ℝ) (r : Fin (n + 1)) (A : Set ℝ) : ℝ :=
  open Classical in
  ∑ σ : Configuration (n + 1), if positiveExcess P y r σ ∈ A then σ.probability P.weights else 0

theorem positiveExcess_mem_support {n : ℕ} (P : Parameters) {y : ℝ}
    (hy : y ∈ arcticHeightRange P) (r : Fin (n + 1)) (σ : Configuration (n + 1)) :
    positiveExcess P y r σ ∈ excessSupport P y := by
  refine ⟨le_max_left _ _, ?_⟩
  apply max_le (sub_nonneg.mpr (arcticGraph_lt_one P hy).le)
  apply sub_le_sub_right
  apply (div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mpr
  rw [one_mul]
  exact_mod_cast (exitPosition_bounds σ r).2

private theorem positiveExcessMass_nonneg {n : ℕ} (P : Parameters) (y : ℝ) (r : Fin (n + 1)) (A : Set ℝ) :
    0 ≤ positiveExcessMass P y r A := by
  classical
  exact Finset.sum_nonneg fun σ _ => by
    split_ifs <;> simp only [le_refl, (σ.probability_pos P.weights).le]

private theorem positiveExcessMass_le_one {n : ℕ} (P : Parameters) (y : ℝ) (r : Fin (n + 1)) (A : Set ℝ) :
    positiveExcessMass P y r A ≤ 1 := by
  classical
  rw [← Configuration.sum_probability (n + 1) P.weights]
  exact Finset.sum_le_sum fun σ _ => by
    split_ifs <;> simp only [le_refl, (σ.probability_pos P.weights).le]

private theorem threshold_iff_excess {n : ℕ} (P : Parameters) (y : ℝ) {t : ℝ}
    (ht : arcticGraph P y < t) (r : Fin (n + 1)) (σ : Configuration (n + 1)) :
    t * (n + 1 : ℝ) ≤ (exitPosition σ r : ℝ) ↔ t - arcticGraph P y ≤ positiveExcess P y r σ := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  rw [← le_div_iff₀ hn, positiveExcess, le_max_iff, sub_le_sub_iff_right]
  simp only [(sub_pos.mpr ht).not_ge, false_or]

private theorem positiveExcessMass_Ici {n : ℕ} (P : Parameters) (y : ℝ) {t : ℝ}
    (ht : arcticGraph P y < t) (r : Fin (n + 1)) :
    positiveExcessMass P y r (Ici (t - arcticGraph P y)) =
      upperTailProbability P.weights r (t * (n + 1 : ℝ)) := by
  classical
  unfold positiveExcessMass upperTailProbability
  apply Finset.sum_congr rfl
  intro σ _
  simp only [mem_Ici, ← threshold_iff_excess P y ht r σ]

private theorem positiveExcessMass_mono {n : ℕ} (P : Parameters) (y : ℝ) (r : Fin (n + 1)) :
    Monotone (positiveExcessMass P y r) := by
  classical
  intro A B hAB
  unfold positiveExcessMass
  apply Finset.sum_le_sum
  intro σ _
  by_cases h : positiveExcess P y r σ ∈ A
  · simp only [h, hAB h, if_true, le_refl]
  · simp only [h, if_false]
    split_ifs <;> simp only [le_refl, (σ.probability_pos P.weights).le]

private theorem positiveExcessMass_Ico {n : ℕ} (P : Parameters) (y : ℝ) {a b : ℝ} (hab : a ≤ b)
    (r : Fin (n + 1)) :
    positiveExcessMass P y r (Ico a b) = positiveExcessMass P y r (Ici a) - positiveExcessMass P y r (Ici b) := by
  classical
  unfold positiveExcessMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [mem_Ico, mem_Ici]
  by_cases hb : b ≤ positiveExcess P y r σ
  · simp [hb, hab.trans hb, hb.not_gt]
  · simp [hb, lt_of_not_ge hb]

private theorem positiveExcessMass_Iio {n : ℕ} (P : Parameters) (y : ℝ) (t : ℝ) (r : Fin (n + 1)) :
    positiveExcessMass P y r (Iio t) = 1 - positiveExcessMass P y r (Ici t) := by
  classical
  unfold positiveExcessMass
  rw [← Configuration.sum_probability (n + 1) P.weights, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [mem_Ici, mem_Iio]
  by_cases h : t ≤ positiveExcess P y r σ
  · simp [h, h.not_gt]
  · simp [h, lt_of_not_ge h]

private theorem positiveExcessMass_le_sum {n : ℕ} (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P)
    (r : Fin (n + 1)) {A : Set ℝ} {ι : Type*} (U : ι → Set ℝ) (s : Finset ι)
    (hCover : A ∩ excessSupport P y ⊆ ⋃ i ∈ s, U i) :
    positiveExcessMass P y r A ≤ ∑ i ∈ s, positiveExcessMass P y r (U i) := by
  classical
  unfold positiveExcessMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro σ _
  by_cases h : positiveExcess P y r σ ∈ A
  · obtain ⟨i, hi, hU⟩ := mem_iUnion₂.mp (hCover ⟨h, positiveExcess_mem_support P hy r σ⟩)
    rw [if_pos h]
    calc
      _ = (if positiveExcess P y r σ ∈ U i then σ.probability P.weights else 0) := by rw [if_pos hU]
      _ ≤ _ := Finset.single_le_sum
        (f := fun j : ι => if positiveExcess P y r σ ∈ U j then σ.probability P.weights else 0)
        (fun j _ => by
          change 0 ≤ if positiveExcess P y r σ ∈ U j then σ.probability P.weights else 0
          split_ifs
          · exact (σ.probability_pos P.weights).le
          · exact le_rfl) hi
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp only [le_refl, (σ.probability_pos P.weights).le]

private theorem tendsto_constantThreshold (t : ℝ) :
    Tendsto (fun n : ℕ => t * (n + 1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr fun n => ?_
  exact (mul_div_cancel_right₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)).symm

private theorem tendsto_logTail_of_gt_edge (P : Parameters) {y t : ℝ} (hy : y ∈ arcticHeightRange P)
    (ht : t ∈ Ioc (arcticGraph P y) 1) (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => fixedRowLogTail P (r n) (t * (n + 1 : ℝ))) atTop
      (𝓝 (-closedArcticRate P y t)) := by
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    rw [closedArcticRate_of_ge_wall P hy le_rfl]
    apply tendsto_fixedRowLogTail_wall P hy r _ _ (tendsto_constantThreshold 1) hr
    exact Eventually.of_forall fun n => by simp
  · rw [closedArcticRate_of_mem P ⟨ht.1, hlt⟩]
    have hz : (t, y) ∈ largeDeviationDomain P := ⟨hy, ht.1, hlt⟩
    exact tendsto_fixedRowLogTail_arcticRate P hz r (fun n => t * (n + 1 : ℝ)) (tendsto_constantThreshold t) hr

private theorem closedArcticRate_lt_wall (P : Parameters) {y t : ℝ} (hy : y ∈ arcticHeightRange P)
    (ht : t ∈ Ioo (arcticGraph P y) 1) : closedArcticRate P y t < wallRate P y := by
  obtain ⟨s, hts, hs⟩ := exists_between ht.2
  rw [closedArcticRate_of_mem P ht]
  have hS : s ∈ Ioo (arcticGraph P y) 1 := ⟨ht.1.trans hts, hs⟩
  refine (arcticRate_strictMonoOn P hy ht hS hts).trans_le ?_
  apply ge_of_tendsto (tendsto_arcticRate_wall P hy)
  have hNear : ∀ᶠ x in 𝓝[<] (1 : ℝ), s < x := nhdsWithin_le_nhds (Ioi_mem_nhds hs)
  filter_upwards [hNear, eventually_mem_largeDeviationDomain_wall P hy] with x hx hDom
  exact (arcticRate_strictMonoOn P hy hS ⟨hDom.2.1, hDom.2.2⟩ hx).le

private theorem closedArcticRate_pos (P : Parameters) {y t : ℝ} (hy : y ∈ arcticHeightRange P)
    (ht : t ∈ Ioc (arcticGraph P y) 1) : 0 < closedArcticRate P y t := by
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    rw [closedArcticRate_of_ge_wall P hy le_rfl]
    obtain ⟨s, hgs, hs⟩ := exists_between ht.1
    have hS : s ∈ Ioo (arcticGraph P y) 1 := ⟨hgs, hs⟩
    have h := arcticRate_pos P (z := (s, y)) ⟨hy, hgs, hs⟩
    rw [← closedArcticRate_of_mem P hS] at h
    exact h.trans (closedArcticRate_lt_wall P hy hS)
  · rw [closedArcticRate_of_mem P ⟨ht.1, hlt⟩]
    exact arcticRate_pos P ⟨hy, ht.1, hlt⟩

private theorem eventual_exp_le_tail (P : Parameters) {y t a : ℝ} (hy : y ∈ arcticHeightRange P)
    (ht : t ∈ Ioc (arcticGraph P y) 1) (ha : closedArcticRate P y t < a)
    (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n + 1 : ℝ) * a) ≤
      upperTailProbability P.weights (r n) (t * (n + 1 : ℝ)) := by
  have h := tendsto_logTail_of_gt_edge P hy ht r hr
  filter_upwards [h.eventually_const_lt (neg_lt_neg ha),
    h.eventually_lt_const (neg_neg_of_pos (closedArcticRate_pos P hy ht))] with n hn hNeg
  let p := upperTailProbability P.weights (r n) (t * (n + 1 : ℝ))
  have hp : 0 < p := lt_of_le_of_ne (upperTailProbability_nonneg P.weights (r n) _) (by
    intro h0
    change Real.log p / (n + 1 : ℝ) < 0 at hNeg
    simp [← h0] at hNeg)
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hLog : -a < Real.log p / (n + 1 : ℝ) := hn
  change _ ≤ p
  rw [← Real.exp_log hp]
  exact Real.exp_le_exp.mpr (by simpa only [neg_mul, mul_comm a] using ((lt_div_iff₀ hN).mp hLog).le)

private theorem eventual_tail_le_exp (P : Parameters) {y t b : ℝ} (hy : y ∈ arcticHeightRange P)
    (ht : t ∈ Ioc (arcticGraph P y) 1) (hb : b < closedArcticRate P y t)
    (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop, upperTailProbability P.weights (r n) (t * (n + 1 : ℝ)) ≤ Real.exp (-(n + 1 : ℝ) * b) := by
  have h := tendsto_logTail_of_gt_edge P hy ht r hr
  filter_upwards [h.eventually_lt_const (neg_lt_neg hb)] with n hn
  let p := upperTailProbability P.weights (r n) (t * (n + 1 : ℝ))
  have hp := upperTailProbability_nonneg P.weights (r n) (t * (n + 1 : ℝ))
  change 0 ≤ p at hp
  rcases hp.eq_or_lt with h0 | hp
  · change p ≤ _
    rw [← h0]
    exact Real.exp_nonneg _
  · change Real.log p / (n + 1 : ℝ) < -b at hn
    change p ≤ _
    rw [← Real.exp_log hp]
    apply Real.exp_le_exp.mpr
    have hN : 0 < (n + 1 : ℝ) := by positivity
    simpa only [neg_mul, mul_comm b] using ((div_lt_iff₀ hN).mp hn).le

private theorem tendsto_exp_neg_size_mul {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.exp (-(n + 1 : ℝ) * d)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.atTop_mul_const hd)

private theorem mul_exp_gap (n : ℕ) (a b : ℝ) :
    Real.exp (-(n + 1 : ℝ) * a) * Real.exp (-(n + 1 : ℝ) * (b - a)) = Real.exp (-(n + 1 : ℝ) * b) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The lower bound for every open set and every strict test exponent above the rate of a point in it. -/
theorem positiveExcess_open_lower (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P)
    (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y))
    {G : Set ℝ} (hG : IsOpen G) {w a : ℝ} (hw : w ∈ G) (ha : excessRate P y w < (a : EReal)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n + 1 : ℝ) * a) ≤ positiveExcessMass P y (r n) G := by
  let g := arcticGraph P y
  have hS : w ∈ excessSupport P y := by
    by_contra h
    simp [excessRate, h] at ha
  have ha' : closedArcticRate P y (g + w) < a := by
    simpa only [excessRate, if_pos hS, EReal.coe_lt_coe_iff] using ha
  rcases hS.1.eq_or_lt with he | hw0
  · subst w
    have ha0 : 0 < a := by
      simpa only [add_zero, closedArcticRate_of_le_edge P (le_refl g)] using ha'
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hG 0 hw
    obtain ⟨t, hgt, ht⟩ := exists_between (lt_min (arcticGraph_lt_one P hy) (lt_add_of_pos_right g hδ))
    have ht1 : t < 1 := ht.trans_le (min_le_left _ _)
    have hTd : t - g < δ := by linarith only [ht.trans_le (min_le_right (1 : ℝ) (g + δ))]
    let b := closedArcticRate P y t / 2
    have hb : 0 < b := div_pos (closedArcticRate_pos P hy ⟨hgt, ht1.le⟩) (by norm_num)
    have hb' : b < closedArcticRate P y t := by dsimp only [b] at hb ⊢; linarith
    have hB := eventual_tail_le_exp P hy ⟨hgt, ht1.le⟩ hb' r hr
    have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
    filter_upwards [hB, (tendsto_exp_neg_size_mul hb).eventually_lt_const hHalf,
      (tendsto_exp_neg_size_mul ha0).eventually_lt_const hHalf] with n hn hnB hnA
    have hCover : Iio (t - g) ∩ excessSupport P y ⊆ G := by
      intro z hz
      apply hsub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.2.1]
      exact hz.1.trans hTd
    have hMass : positiveExcessMass P y (r n) (Iio (t - g)) ≤ positiveExcessMass P y (r n) G := by
      have hCov : Iio (t - g) ∩ excessSupport P y ⊆ ⋃ i ∈ ({()} : Finset Unit), (fun _ : Unit => G) i := by
        intro z hz
        exact mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self _, hCover hz⟩
      simpa using (positiveExcessMass_le_sum P hy (r n) (fun _ : Unit => G) {()} hCov)
    rw [positiveExcessMass_Iio, positiveExcessMass_Ici P y hgt] at hMass
    linarith only [hn, hnB, hnA, hMass]
  · let t := g + w
    have hgt : g < t := lt_add_of_pos_right _ hw0
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hS.2]
    rcases ht1.eq_or_lt with htEq | ht1
    · have hSub : Ici (t - g) ∩ excessSupport P y ⊆ G := by
        intro z hz
        have hz' : z = w := by simp only [t, add_sub_cancel_left] at hz; exact le_antisymm (by linarith only [hz.2.2, htEq]) hz.1
        exact hz' ▸ hw
      filter_upwards [eventual_exp_le_tail P hy ⟨hgt, htEq.le⟩ ha' r hr] with n hn
      have hCov : Ici (t - g) ∩ excessSupport P y ⊆ ⋃ i ∈ ({()} : Finset Unit), (fun _ : Unit => G) i := by
        intro z hz
        exact mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self _, hSub hz⟩
      have hMass := positiveExcessMass_le_sum P hy (r n) (fun _ : Unit => G) {()} hCov
      rw [positiveExcessMass_Ici P y hgt, Finset.sum_singleton] at hMass
      exact hn.trans hMass
    · obtain ⟨δ, hδ, hSub⟩ := Metric.isOpen_iff.mp hG w hw
      obtain ⟨s, hts, hs⟩ := exists_between (lt_min ht1 (lt_add_of_pos_right t hδ))
      have hs1 : s < 1 := hs.trans_le (min_le_left _ _)
      have hgs := hgt.trans hts
      have hSδ : s < t + δ := hs.trans_le (min_le_right _ _)
      have hRate : closedArcticRate P y t < closedArcticRate P y s := by
        rw [closedArcticRate_of_mem P ⟨hgt, ht1⟩, closedArcticRate_of_mem P ⟨hgs, hs1⟩]
        exact arcticRate_strictMonoOn P hy ⟨hgt, ht1⟩ ⟨hgs, hs1⟩ hts
      obtain ⟨d, hd, hda⟩ := exists_between (lt_min ha' hRate)
      obtain ⟨b, hdb, hb⟩ := exists_between (hda.trans_le (min_le_right _ _))
      have hGap : 0 < b - d := sub_pos.mpr hdb
      have haGap : 0 < a - d := sub_pos.mpr (hda.trans_le (min_le_left _ _))
      have hCover : Ico (t - g) (s - g) ⊆ G := by
        intro z hz
        apply hSub
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith only [hz.1] : 0 ≤ z - w)]
        linarith only [hz.2, hSδ]
      have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
      filter_upwards [eventual_exp_le_tail P hy ⟨hgt, ht1.le⟩ hd r hr,
        eventual_tail_le_exp P hy ⟨hgs, hs1.le⟩ hb r hr,
        (tendsto_exp_neg_size_mul hGap).eventually_lt_const hHalf,
        (tendsto_exp_neg_size_mul haGap).eventually_lt_const hHalf] with n hLn hUn hGapn hAn
      have hMass := positiveExcessMass_mono P y (r n) hCover
      rw [positiveExcessMass_Ico P y (sub_le_sub_right hts.le _), positiveExcessMass_Ici P y hgt,
        positiveExcessMass_Ici P y hgs] at hMass
      have hU : Real.exp (-(n + 1 : ℝ) * b) ≤ Real.exp (-(n + 1 : ℝ) * d) * (1 / 2) := by
        rw [← mul_exp_gap n d b]
        exact mul_le_mul_of_nonneg_left hGapn.le (Real.exp_nonneg _)
      have hA : Real.exp (-(n + 1 : ℝ) * a) ≤ Real.exp (-(n + 1 : ℝ) * d) * (1 / 2) := by
        rw [← mul_exp_gap n d a]
        exact mul_le_mul_of_nonneg_left hAn.le (Real.exp_nonneg _)
      linarith only [hMass, hU, hA, hLn, hUn]

private theorem positiveExcess_local_upper (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P)
    (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y))
    {w b : ℝ} (hw : w ∈ excessSupport P y) (hb : b < closedArcticRate P y (arcticGraph P y + w)) :
    ∃ U : Set ℝ, IsOpen U ∧ w ∈ U ∧
      ∀ᶠ n : ℕ in atTop, positiveExcessMass P y (r n) U ≤ Real.exp (-(n + 1 : ℝ) * b) := by
  let g := arcticGraph P y
  rcases hw.1.eq_or_lt with he | hw0
  · subst w
    have hb0 : b < 0 := by
      rwa [add_zero, closedArcticRate_of_le_edge P (le_refl (arcticGraph P y))] at hb
    refine ⟨univ, isOpen_univ, mem_univ _, Eventually.of_forall fun n => ?_⟩
    exact (positiveExcessMass_le_one P y (r n) univ).trans (Real.one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hb0.le))
  · let t := g + w
    have hgt : g < t := lt_add_of_pos_right _ hw0
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hw.2]
    have hNear : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    have hG : ∀ᶠ s in 𝓝[<] t, g < s := nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
    have hC : ∀ᶠ s in 𝓝[<] t, b < closedArcticRate P y s :=
      ((continuous_closedArcticRate P hy).continuousAt.tendsto.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hst, hgs, hsB⟩ := (hNear.and (hG.and hC)).exists
    refine ⟨Ioi (s - g), isOpen_Ioi, ?_, ?_⟩
    · change s - g < w
      linarith only [hst]
    filter_upwards [eventual_tail_le_exp P hy ⟨hgs, hst.le.trans ht1⟩ hsB r hr] with n hn
    have h := positiveExcessMass_mono P y (r n) (Ioi_subset_Ici_self (a := s - g))
    rw [positiveExcessMass_Ici P y hgs] at h
    exact h.trans hn

/-- The upper bound for every closed set and every strict test exponent below its infimal rate. -/
theorem positiveExcess_closed_upper (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P)
    (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y))
    {C : Set ℝ} (hC : IsClosed C) {a : ℝ} (ha : (a : EReal) < sInf (excessRate P y '' C)) :
    ∀ᶠ n : ℕ in atTop, positiveExcessMass P y (r n) C ≤ Real.exp (-(n + 1 : ℝ) * a) := by
  classical
  obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real ha
  let S := C ∩ excessSupport P y
  have hS : IsCompact S := isCompact_Icc.inter_left hC
  have hLoc (w : S) : ∃ U : Set ℝ, IsOpen U ∧ (w : ℝ) ∈ U ∧
      ∀ᶠ n : ℕ in atTop, positiveExcessMass P y (r n) U ≤ Real.exp (-(n + 1 : ℝ) * b) := by
    apply positiveExcess_local_upper P hy r hr w.property.2
    have hR : sInf (excessRate P y '' C) ≤ excessRate P y w := sInf_le ⟨w, w.property.1, rfl⟩
    have h := hb.trans_le hR
    simpa only [excessRate, if_pos w.property.2, EReal.coe_lt_coe_iff] using h
  choose U hOpen hMem hBound using hLoc
  obtain ⟨s, hCov⟩ := hS.elim_finite_subcover U hOpen (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, hMem ⟨w, hw⟩⟩)
  have hF : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, positiveExcessMass P y (r n) (U i) ≤ Real.exp (-(n + 1 : ℝ) * b) :=
    (eventually_all_finset s).mpr fun i _ => hBound i
  have hGap : 0 < b - a := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab)
  have hN := (tendsto_exp_neg_size_mul hGap).const_mul (s.card : ℝ)
  rw [mul_zero] at hN
  filter_upwards [hF, hN.eventually_lt_const zero_lt_one] with n hn hGapn
  calc
    _ ≤ ∑ i ∈ s, positiveExcessMass P y (r n) (U i) := positiveExcessMass_le_sum P hy (r n) U s hCov
    _ ≤ ∑ _i ∈ s, Real.exp (-(n + 1 : ℝ) * b) := Finset.sum_le_sum hn
    _ = (s.card : ℝ) * Real.exp (-(n + 1 : ℝ) * b) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_exp_gap n a b, mul_left_comm]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) hGapn.le

/-- The rate in (4.8) has compact sublevel sets. -/
theorem excessRate_isCompact_sublevel (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) (a : ℝ) :
    IsCompact {w | excessRate P y w ≤ (a : EReal)} := by
  have hC : IsClosed {w | closedArcticRate P y (arcticGraph P y + w) ≤ a} :=
    isClosed_le ((continuous_closedArcticRate P hy).comp (continuous_const.add continuous_id)) continuous_const
  have hS : IsCompact (excessSupport P y) := isCompact_Icc
  have hEq : {w | excessRate P y w ≤ (a : EReal)} =
      excessSupport P y ∩ {w | closedArcticRate P y (arcticGraph P y + w) ≤ a} := by
    ext w
    by_cases hw : w ∈ excessSupport P y
    · simp only [mem_setOf_eq, excessRate, hw, if_true, EReal.coe_le_coe_iff, mem_inter_iff, true_and]
    · simp [excessRate, hw]
  rw [hEq]
  exact hS.inter_right hC

theorem excessRate_nonneg (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) (w : ℝ) :
    0 ≤ excessRate P y w := by
  by_cases hw : w ∈ excessSupport P y
  · rw [excessRate, if_pos hw]
    apply EReal.coe_nonneg.mpr
    rcases hw.1.eq_or_lt with he | hp
    · subst w
      rw [add_zero, closedArcticRate_of_le_edge P (le_refl (arcticGraph P y))]
    · have hL : arcticGraph P y < arcticGraph P y + w := lt_add_of_pos_right _ hp
      have hR : arcticGraph P y + w ≤ 1 := by linarith only [hw.2]
      exact (closedArcticRate_pos P hy ⟨hL, hR⟩).le
  · simp [excessRate, hw]

theorem positiveExcess_open_lower_inf (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P)
    (r : (n : ℕ) → Fin (n + 1))
    (hr : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y))
    {G : Set ℝ} (hG : IsOpen G) {a : ℝ} (ha : sInf (excessRate P y '' G) < (a : EReal)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n + 1 : ℝ) * a) ≤ positiveExcessMass P y (r n) G := by
  have hExists : ∃ w ∈ G, excessRate P y w < (a : EReal) := by
    by_contra! h
    apply ha.not_ge
    apply le_sInf
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  obtain ⟨w, hw, ha'⟩ := hExists
  exact positiveExcess_open_lower P hy r hr hG hw ha'

end

end SixVertexJams.Probe
