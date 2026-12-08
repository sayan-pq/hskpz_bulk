import AggarwalHuang.DysonHeightMassConvergence
import AggarwalHuang.DysonSaddle

/-!
# The positive height graph between the two exterior saddles
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem dysonHeightMass_zero {n : ℕ} (x : Fin n → ℝ) (s : ℝ) :
    dysonHeightMass x s 0 = finiteDysonReciprocalMoment x s 2 := by
  simp [dysonHeightMass,dysonDistanceSq,finiteDysonReciprocalMoment]

private theorem continuousAt_dysonHeightMass_zero {n : ℕ} (x : Fin n → ℝ) (s : ℝ)
    (hs : ∀ i, s ≠ x i) : ContinuousAt (dysonHeightMass x s) 0 := by
  unfold dysonHeightMass dysonDistanceSq
  apply tendsto_finsetSum
  intro i _
  exact (continuousAt_const.add (continuousAt_id.pow 2)).inv₀
    (by
      change (s - x i)^2 + (0:ℝ)^2 ≠ 0
      rw [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
      exact pow_ne_zero 2 (sub_ne_zero.mpr (hs i)))

private theorem dysonHeightMass_lt_zero_height {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {s h : ℝ} (hs : ∀ i, s ≠ x i) (hh : 0 < h) :
    dysonHeightMass x s h < dysonHeightMass x s 0 := by
  unfold dysonHeightMass dysonDistanceSq
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    inv_strictAnti₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr (hs i)))
      (lt_add_of_pos_right _ (sq_pos_of_pos hh))

private theorem existsUnique_dysonHeightMass_eq_of_zero_lt {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {s t : ℝ} (ht : 0 < t) (hs : ∀ i, s ≠ x i)
    (hMass : t⁻¹ < dysonHeightMass x s 0) :
    ∃! v : ℝ, 0 < v ∧ dysonHeightMass x s v = t⁻¹ := by
  have hNear := (continuousAt_dysonHeightMass_zero x s hs).tendsto.eventually (Ioi_mem_nhds hMass)
  have hPos : ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨r,hr,hR⟩ := (hPos.and (hNear.filter_mono nhdsWithin_le_nhds)).exists
  exact existsUnique_dysonHeightMass_eq x s ht hr (show t⁻¹ < dysonHeightMass x s r from hR).le

private theorem continuousAt_zero_height_of_mass_constant {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (t : ℝ) {s : ℝ} {v : ℝ → ℝ}
    (hs : ∀ i, s ≠ x i) (hv : v s = 0) (hMass0 : dysonHeightMass x s 0 = t⁻¹)
    (hMass : ∀ᶠ r in 𝓝 s, v r = 0 ∨ (0 < v r ∧ dysonHeightMass x r (v r) = t⁻¹)) :
    ContinuousAt v s := by
  rw [ContinuousAt,hv,Metric.tendsto_nhds]
  intro ε hε
  have hLess := dysonHeightMass_lt_zero_height x hs hε
  rw [hMass0] at hLess
  have hNear := (continuous_dysonHeightMass_position x _ hε).continuousAt.tendsto.eventually
    (Iio_mem_nhds hLess)
  filter_upwards [hMass,hNear] with r hr hR
  rw [Real.dist_eq,sub_zero]
  rcases hr with hr | hr
  · rwa [hr,abs_zero]
  · rw [abs_of_pos hr.1]
    by_contra! hV
    have hBound := (strictAntiOn_dysonHeightMass_height x r).antitoneOn hε hr.1 hV
    rw [hr.2] at hBound
    exact hR.not_ge hBound

/-- The empirical support lies between p and q. The positive-height
mass bound on that interval joins the two exterior critical points. -/
theorem exists_dysonHeightGraph_between {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ)
    {a b p q h t : ℝ} (ht : 0 < t) (hh : 0 < h) (hap : a < p) (hqb : q < b)
    (hx : ∀ i, x i ∈ Icc p q)
    (hLeft : finiteDysonReciprocalMoment x a 2 = t⁻¹)
    (hRight : finiteDysonReciprocalMoment x b 2 = t⁻¹)
    (hMiddle : ∀ s ∈ Icc p q, t⁻¹ ≤ dysonHeightMass x s h) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v a = 0 ∧ v b = 0 ∧
      ∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹ := by
  classical
  have hExist (s : ℝ) (hs : s ∈ Ioo a b) :
      ∃! v : ℝ, 0 < v ∧ dysonHeightMass x s v = t⁻¹ := by
    by_cases hP : s < p
    · refine existsUnique_dysonHeightMass_eq_of_zero_lt x ht
        (fun i => (hP.trans_le (hx i).1).ne) ?_
      rw [dysonHeightMass_zero,← hLeft]
      unfold finiteDysonReciprocalMoment
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      rw [show (a-x i)^2 = (x i-a)^2 by ring,
        show (s-x i)^2 = (x i-s)^2 by ring]
      exact inv_strictAnti₀ (sq_pos_of_pos (sub_pos.mpr (hP.trans_le (hx i).1)))
        (pow_lt_pow_left₀ (sub_lt_sub_left hs.1 _) (sub_nonneg.mpr (hP.le.trans (hx i).1))
          (by decide))
    · by_cases hQ : q < s
      · refine existsUnique_dysonHeightMass_eq_of_zero_lt x ht
          (fun i => (lt_of_le_of_lt (hx i).2 hQ).ne') ?_
        rw [dysonHeightMass_zero,← hRight]
        exact (strictAntiOn_finiteDysonReciprocalMoment x (k := 2) (by decide))
          (fun i => (hx i).2.trans_lt hQ) (fun i => (hx i).2.trans_lt hqb) hs.2
      · exact existsUnique_dysonHeightMass_eq x s ht hh (hMiddle s ⟨le_of_not_gt hP,le_of_not_gt hQ⟩)
  let v (s : ℝ) := if hs : s ∈ Ioo a b then (hExist s hs).exists.choose else 0
  have hSpec (s : ℝ) (hs : s ∈ Ioo a b) : 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹ := by
    rw [show v s = (hExist s hs).exists.choose from dif_pos hs]
    exact (hExist s hs).exists.choose_spec
  have hZero (s : ℝ) (hs : s ∉ Ioo a b) : v s = 0 := dif_neg hs
  have hv (s : ℝ) : v s = 0 ∨ (0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹) := by
    by_cases hs : s ∈ Ioo a b
    · exact Or.inr (hSpec s hs)
    · exact Or.inl (hZero s hs)
  have hEndL : v a = 0 := hZero _ (by simp)
  have hEndR : v b = 0 := hZero _ (by simp)
  refine ⟨v,continuous_iff_continuousAt.mpr fun s => ?_,hEndL,hEndR,hSpec⟩
  rcases lt_trichotomy s a with hsa | rfl | has
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hsa] with r hr
    exact hZero r (fun hx => (hx.1.trans hr).false)
  · exact continuousAt_zero_height_of_mass_constant x t
      (fun i => (hap.trans_le (hx i).1).ne) hEndL ((dysonHeightMass_zero _ _).trans hLeft)
      (Eventually.of_forall hv)
  rcases lt_trichotomy s b with hsb | rfl | hbs
  · apply continuousAt_dysonHeightGraph_of_mass_constant x t
    filter_upwards [Ioo_mem_nhds has hsb] with r hr
    exact hSpec r hr
  · exact continuousAt_zero_height_of_mass_constant x t
      (fun i => ((hx i).2.trans_lt hqb).ne') hEndR ((dysonHeightMass_zero _ _).trans hRight)
      (Eventually.of_forall hv)
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hbs] with r hr
    exact hZero r (fun hx => (hr.trans hx.2).false)

theorem finiteDysonReciprocalMoment_neg_two {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    finiteDysonReciprocalMoment (fun i => -x i) (-a) 2 =
      finiteDysonReciprocalMoment x a 2 := by
  unfold finiteDysonReciprocalMoment
  apply Finset.sum_congr rfl
  intro i _
  rw [show -a - -x i = -(a-x i) by ring,neg_sq]

theorem eventually_exists_squareRootDysonHeightGraph
    {m : ℕ → ℕ} {η : ℕ → ℝ} (x : ∀ j, Fin (m j+1) → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {t : ℝ} (ht : 0 < t) :
    ∃ h > 0, ∃ δ > 0, ∀ᶠ j in atTop,
      let N := criticalCount (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let p := -dysonSquareRootCutoff-δ/2
      let q := δ/2
      let T := t/N
      ∃ (a b : ℝ) (v : ℝ → ℝ),
        a < p ∧ q < b ∧ (∀ i, z i ∈ Ioo p q) ∧
        finiteDysonReciprocalMoment z a 2 = T⁻¹ ∧ finiteDysonReciprocalMoment z b 2 = T⁻¹ ∧
        Continuous v ∧ v a = 0 ∧ v b = 0 ∧
        (∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass z s (v s) = T⁻¹) ∧
        ∀ s ∈ Icc p q, h < v s := by
  obtain ⟨h,hh,δ,hδ,hMass⟩ := eventually_squareRootDysonHeightMass_gt_near_support x hη hx ht
  let p := -dysonSquareRootCutoff-δ/2
  let q := δ/2
  refine ⟨h,hh,δ,hδ,?_⟩
  filter_upwards [hMass,hη.eventually_lt_const (half_pos hδ)] with j hj hJ
  let N := criticalCount (m j)
  let z (i : Fin (m j+1)) := x j i/N
  let T := t/N
  have hN : 0 < N := criticalCount_pos _
  have hT : 0 < T := div_pos ht hN
  have hPQ : p < q := by dsimp [p,q]; linarith [dysonSquareRootCutoff_pos]
  have hZ (i : Fin (m j+1)) : z i ∈ Ioo p q := by
    obtain ⟨y,hy,he⟩ := (hx j).1 i
    rw [squareRootEdgeMeasure_support] at hy
    change |z i-y| ≤ η j at he
    constructor <;> dsimp only [p,q] <;> linarith [hy.1,hy.2,(abs_le.mp he).1,(abs_le.mp he).2]
  have hMiddle (s : ℝ) (hs : s ∈ Icc p q) : T⁻¹ < dysonHeightMass z s h := by
    let y := min 0 (max (-dysonSquareRootCutoff) s)
    have hY : y ∈ squareRootEdgeMeasure.support := by
      rw [squareRootEdgeMeasure_support]
      exact ⟨le_min (neg_nonpos.mpr dysonSquareRootCutoff_pos.le) (le_max_left _ _),min_le_left _ _⟩
    have hYS : |s-y| ≤ δ := by
      have hl := hs.1
      have hu := hs.2
      change -dysonSquareRootCutoff-δ/2 ≤ s at hl
      change s ≤ δ/2 at hu
      unfold y
      by_cases hS : s ≤ 0
      · rw [min_eq_right (max_le (neg_nonpos.mpr dysonSquareRootCutoff_pos.le) hS)]
        by_cases hD : s ≤ -dysonSquareRootCutoff
        · rw [max_eq_left hD,abs_of_nonpos (sub_nonpos.mpr hD)]
          linarith
        · rw [max_eq_right (le_of_not_ge hD),sub_self,abs_zero]
          exact hδ.le
      · rw [min_eq_left ((lt_of_not_ge hS).le.trans (le_max_right _ _)),sub_zero,
          abs_of_pos (lt_of_not_ge hS)]
        linarith
    have hJ' : t⁻¹ < dysonHeightMass z s h/N := hj s ⟨y,hY,hYS⟩
    rw [lt_div_iff₀ hN,inv_mul_eq_div] at hJ'
    change (t/N)⁻¹ < dysonHeightMass z s h
    rwa [inv_div]
  obtain ⟨b,hb,-⟩ := existsUnique_finiteDysonSaddle z ht
  obtain ⟨c,hc,-⟩ := existsUnique_finiteDysonSaddle (fun i => -z i) ht
  let a := -c
  have hScale : N/t = T⁻¹ := by dsimp only [T]; rw [inv_div]
  have hC : finiteDysonReciprocalMoment (fun i => -z i) c 2 = T⁻¹ := hc.2.trans hScale
  have hL : finiteDysonReciprocalMoment z a 2 = T⁻¹ := by
    rw [← finiteDysonReciprocalMoment_neg_two,show -a=c by simp [a],hC]
  have hR : finiteDysonReciprocalMoment z b 2 = T⁻¹ := hb.2.trans hScale
  have hLeft : a < p := by
    by_contra! hn
    have hP : T⁻¹ < finiteDysonReciprocalMoment z p 2 := by
      rw [← dysonHeightMass_zero]
      exact (hMiddle p (left_mem_Icc.mpr hPQ.le)).trans
        (dysonHeightMass_lt_zero_height z (fun i => (hZ i).1.ne) hh)
    rw [← finiteDysonReciprocalMoment_neg_two] at hP
    have hAnti := (strictAntiOn_finiteDysonReciprocalMoment (fun i => -z i)
      (k := 2) (by decide)).antitoneOn
    have hOrder : c ≤ -p := by dsimp only [a] at hn; linarith
    have hBound := hAnti hc.1 (fun i => neg_lt_neg (hZ i).1) hOrder
    change finiteDysonReciprocalMoment (fun i => -z i) (-p) 2 ≤
      finiteDysonReciprocalMoment (fun i => -z i) c 2 at hBound
    rw [hC] at hBound
    exact hP.not_ge hBound
  have hRight : q < b := by
    by_contra! hn
    have hQ : T⁻¹ < finiteDysonReciprocalMoment z q 2 := by
      rw [← dysonHeightMass_zero]
      exact (hMiddle q (right_mem_Icc.mpr hPQ.le)).trans
        (dysonHeightMass_lt_zero_height z (fun i => (hZ i).2.ne') hh)
    have hAnti := (strictAntiOn_finiteDysonReciprocalMoment z (k := 2) (by decide)).antitoneOn
    have hBound := hAnti hb.1 (fun i => (hZ i).2) hn
    change finiteDysonReciprocalMoment z q 2 ≤ finiteDysonReciprocalMoment z b 2 at hBound
    rw [hR] at hBound
    exact hQ.not_ge hBound
  obtain ⟨v,hV,hA,hB,hS⟩ := exists_dysonHeightGraph_between z hT hh hLeft hRight
    (fun i => Ioo_subset_Icc_self (hZ i)) hL hR (fun s hs => (hMiddle s hs).le)
  refine ⟨a,b,v,hLeft,hRight,hZ,hL,hR,hV,hA,hB,hS,?_⟩
  intro r hr
  have h := hS r ⟨hLeft.trans_le hr.1,hr.2.trans_lt hRight⟩
  by_contra! hhV
  have hAnti := (strictAntiOn_dysonHeightMass_height z r).antitoneOn h.1 hh hhV
  rw [h.2] at hAnti
  exact (hMiddle r hr).not_ge hAnti

end

end AggarwalHuang
