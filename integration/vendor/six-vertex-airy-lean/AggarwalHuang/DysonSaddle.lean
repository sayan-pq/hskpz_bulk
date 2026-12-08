import AggarwalHuang.DysonEdgeMoments

/-!
# The real saddle at the right Dyson edge
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem regularizedMoment_le_twice_squareRootDysonReciprocalMoment
    {a : ℝ} (ha : 0 < a) :
    squareRootEdgeRegularizedMoment 0 a ≤
      ENNReal.ofReal (2*squareRootDysonReciprocalMoment a 2) := by
  have hSup := Measure.support_mem_ae (μ := squareRootEdgeMeasure)
  rw [squareRootEdgeMeasure_support] at hSup
  have hPos : ∀ᵐ y ∂squareRootEdgeMeasure, 0 ≤ 2*(((a-y)^2)⁻¹) :=
    ae_of_all _ fun _ => by positivity
  rw [squareRootEdgeRegularizedMoment,squareRootDysonReciprocalMoment,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((integrable_squareRootDysonReciprocalPower ha 2).const_mul 2)
      hPos]
  apply lintegral_mono_ae
  filter_upwards [hSup] with y hy
  apply ENNReal.ofReal_le_ofReal
  have hD : 0 < (a-y)^2 := pow_pos (sub_pos.mpr (hy.2.trans_lt ha)) _
  have hR : 0 < (0-y)^2+a^2 := by positivity
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ hR hD]
  nlinarith only [sq_nonneg (a+y)]

theorem existsUnique_squareRootDysonSaddle {t : ℝ} (ht : 0 < t) :
    ∃! a : ℝ, 0 < a ∧ squareRootDysonReciprocalMoment a 2 = t⁻¹ := by
  have hSupp : (0:ℝ) ∈ squareRootEdgeMeasure.support := by
    rw [squareRootEdgeMeasure_support]
    exact ⟨neg_nonpos.mpr dysonSquareRootCutoff_pos.le,le_rfl⟩
  have hLarge : ∀ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (2*t⁻¹) < squareRootEdgeRegularizedMoment 0 r :=
    (tendsto_squareRootEdgeRegularizedMoment hSupp).eventually
      (Ioi_mem_nhds ENNReal.ofReal_lt_top)
  have hPositive : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨a,ha,hA⟩ := (hPositive.and hLarge).exists
  have ha0 : 0 < a := ha
  have hLo : t⁻¹ < squareRootDysonReciprocalMoment a 2 := by
    have hh := hA.trans_le (regularizedMoment_le_twice_squareRootDysonReciprocalMoment ha0)
    have hd := (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (by norm_num) (squareRootDysonReciprocalMoment_pos ha0 2))).mp hh
    linarith only [hd]
  let b := a+t+1
  have hab : a ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := ha0.trans_le hab
  have hHi : squareRootDysonReciprocalMoment b 2 ≤ t⁻¹ := by
    refine (squareRootDysonReciprocalMoment_le hb 2).trans (inv_anti₀ ht ?_)
    dsimp [b]
    nlinarith [sq_nonneg a,sq_nonneg t,mul_pos ha0 ht]
  have hCont : ContinuousOn (fun r => squareRootDysonReciprocalMoment r 2) (Icc a b) :=
    (continuousOn_squareRootDysonReciprocalMoment 2).mono fun _ hy => ha0.trans_le hy.1
  obtain ⟨c,hc,hcEq⟩ := intermediate_value_Icc' hab hCont ⟨hHi,hLo.le⟩
  refine ⟨c,⟨ha0.trans_le hc.1,hcEq⟩,?_⟩
  intro d hd
  apply (strictAntiOn_squareRootDysonReciprocalMoment (k := 2) (by decide)).injOn
    hd.1 (ha0.trans_le hc.1)
  exact hd.2.trans hcEq.symm

theorem strictAntiOn_finiteDysonReciprocalMoment {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {k : ℕ} (hk : k ≠ 0) :
    StrictAntiOn (fun a => finiteDysonReciprocalMoment x a k) {a | ∀ i, x i < a} := by
  intro a ha b hb hab
  unfold finiteDysonReciprocalMoment
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact inv_strictAnti₀ (pow_pos (sub_pos.mpr (ha i)) _)
    (pow_lt_pow_left₀ (sub_lt_sub_right hab _) (sub_pos.mpr (ha i)).le hk)

private theorem continuousOn_finiteDysonReciprocalMoment {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    ContinuousOn (fun a => finiteDysonReciprocalMoment x a k) {a | ∀ i, x i < a} := by
  unfold finiteDysonReciprocalMoment
  apply continuousOn_finsetSum
  intro i _
  exact (((continuous_id.sub continuous_const).pow k).continuousOn).inv₀
    (fun a ha => pow_ne_zero _ (sub_pos.mpr (ha i)).ne')

/-- The finite normalized mass equation, with the observation variance
set to t divided by the number of particles. -/
theorem existsUnique_finiteDysonSaddle {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃! a : ℝ, (∀ i, x i < a) ∧
      finiteDysonReciprocalMoment x a 2 = criticalCount m/t := by
  obtain ⟨j,_,hMax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let T := t/criticalCount m
  have hT : 0 < T := div_pos ht (criticalCount_pos m)
  let δ := min 1 T/2
  have hδ : 0 < δ := half_pos (lt_min zero_lt_one hT)
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith [min_le_left (1:ℝ) T]
  have hδT : δ < T := by dsimp [δ]; linarith [min_le_right (1:ℝ) T]
  let a := x j+δ
  have ha (i : Fin (m+1)) : x i < a := (hMax i (Finset.mem_univ i)).trans_lt
    (lt_add_of_pos_right _ hδ)
  have hLo : criticalCount m/t ≤ finiteDysonReciprocalMoment x a 2 := by
    have h1 : ((a-x j)^2)⁻¹ ≤ finiteDysonReciprocalMoment x a 2 :=
      Finset.single_le_sum (f := fun i => ((a-x i)^2)⁻¹) (fun i _ => by positivity)
        (Finset.mem_univ j)
    refine le_trans ?_ h1
    have hsmall : δ^2 ≤ T := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
    rw [show a-x j = δ by dsimp [a]; ring,← inv_div]
    exact inv_anti₀ (pow_pos hδ 2) hsmall
  let b := a+t+1
  have hab : a ≤ b := by dsimp [b]; linarith
  have hb (i : Fin (m+1)) : x i < b := (ha i).trans_le hab
  have hHi : finiteDysonReciprocalMoment x b 2 ≤ criticalCount m/t := by
    calc
      finiteDysonReciprocalMoment x b 2 ≤ ∑ _i : Fin (m+1), t⁻¹ := by
        unfold finiteDysonReciprocalMoment
        apply Finset.sum_le_sum
        intro i _
        apply inv_anti₀ ht
        have hD : t+1 ≤ b-x i := by dsimp [b]; linarith [ha i]
        have hS := pow_le_pow_left₀ (by positivity : 0 ≤ t+1) hD 2
        nlinarith [sq_nonneg t]
      _ = criticalCount m/t := by simp [criticalCount,div_eq_mul_inv,nsmul_eq_mul]
  have hCont : ContinuousOn (fun r => finiteDysonReciprocalMoment x r 2) (Icc a b) :=
    (continuousOn_finiteDysonReciprocalMoment x 2).mono fun r hr i => (ha i).trans_le hr.1
  obtain ⟨c,hc,hcEq⟩ := intermediate_value_Icc' hab hCont ⟨hHi,hLo⟩
  have hc' (i : Fin (m+1)) : x i < c := (ha i).trans_le hc.1
  refine ⟨c,⟨hc',hcEq⟩,?_⟩
  intro d hd
  exact (strictAntiOn_finiteDysonReciprocalMoment x (k := 2) (by decide)).injOn hd.1 hc'
    (hd.2.trans hcEq.symm)

theorem eventually_squareRootDysonInitial_lt {m : ℕ → ℕ} {η : ℕ → ℝ}
    {x : ∀ j, Fin (m j+1) → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ i, x j i/criticalCount (m j) < b := by
  filter_upwards [hη.eventually_lt_const hb] with j hj i
  obtain ⟨y,hy,he⟩ := (hx j).1 i
  rw [squareRootEdgeMeasure_support] at hy
  linarith [hy.2,(abs_le.mp he).2]

theorem tendsto_finiteDysonSaddle {m : ℕ → ℕ} {η : ℕ → ℝ}
    {x : ∀ j, Fin (m j+1) → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hMass : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (s : ℕ → ℝ) (hs : ∀ j,
      (∀ i, x j i/criticalCount (m j) < s j) ∧
        finiteDysonReciprocalMoment (fun i => x j i/criticalCount (m j)) (s j) 2 =
          criticalCount (m j)/t) :
    Tendsto s atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let e := min (δ/2) (a/2)
  have he : 0 < e := lt_min (half_pos hδ) (half_pos ha)
  have heδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
  have hLeft : 0 < a-e := by linarith [min_le_right (δ/2) (a/2)]
  have hRight : 0 < a+e := add_pos ha he
  have hAnti := strictAntiOn_squareRootDysonReciprocalMoment (k := 2) (by decide)
  have hL : t⁻¹ < squareRootDysonReciprocalMoment (a-e) 2 := by
    rw [← hMass]
    exact hAnti hLeft ha (sub_lt_self _ he)
  have hR : squareRootDysonReciprocalMoment (a+e) 2 < t⁻¹ := by
    rw [← hMass]
    exact hAnti ha hRight (lt_add_of_pos_right _ he)
  have hG := eventually_squareRootDysonInitial_lt hη hx hLeft
  have hFL := (tendsto_squareRootDysonReciprocalMoment x hη hx hLeft 2).eventually (Ioi_mem_nhds hL)
  have hFR := (tendsto_squareRootDysonReciprocalMoment x hη hx hRight 2).eventually_lt_const hR
  filter_upwards [hG,hFL,hFR] with j hG hFL hFR
  let z (i : Fin (m j+1)) := x j i/criticalCount (m j)
  have hN := criticalCount_pos (m j)
  have hAt : finiteDysonReciprocalMoment z (s j) 2/criticalCount (m j) = t⁻¹ := by
    rw [(hs j).2]
    field_simp [hN.ne',ht.ne']
  have hMono := (strictAntiOn_finiteDysonReciprocalMoment z (k := 2) (by decide)).antitoneOn
  have hsL : a-e < s j := by
    by_contra! hh
    have hBad := div_le_div_of_nonneg_right (hMono (hs j).1 hG hh) hN.le
    rw [hAt] at hBad
    exact (not_le_of_gt hFL) hBad
  have hsR : s j < a+e := by
    by_contra! hh
    have hRightPoints (i : Fin (m j+1)) : z i < a+e := (hG i).trans (by linarith)
    have hBad := div_le_div_of_nonneg_right (hMono hRightPoints (hs j).1 hh) hN.le
    rw [hAt] at hBad
    exact (not_le_of_gt hFR) hBad
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem tendsto_finiteDysonReciprocalMoment_at_saddle {m : ℕ → ℕ} {η : ℕ → ℝ}
    {x : ∀ j, Fin (m j+1) → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {a : ℝ} (ha : 0 < a) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 a))
    {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun j => finiteDysonReciprocalMoment (fun i => x j i/criticalCount (m j)) (s j) k /
        criticalCount (m j)) atTop (𝓝 (squareRootDysonReciprocalMoment a k)) := by
  rw [Metric.tendsto_nhds] at hs ⊢
  intro δ hδ
  have hC := (continuousOn_squareRootDysonReciprocalMoment k).continuousAt (Ioi_mem_nhds ha)
  obtain ⟨r,hr,hR⟩ := Metric.continuousAt_iff.mp hC (δ/2) (half_pos hδ)
  let e := min (r/2) (a/2)
  have he : 0 < e := lt_min (half_pos hr) (half_pos ha)
  have her : e < r := (min_le_left _ _).trans_lt (by linarith)
  have hLeft : 0 < a-e := by linarith [min_le_right (r/2) (a/2)]
  have hRight : 0 < a+e := add_pos ha he
  have hL := hR (show dist (a-e) a < r by
    rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos he]; exact her)
  have hU := hR (show dist (a+e) a < r by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos he]; exact her)
  have hEL := Metric.tendsto_nhds.mp (tendsto_squareRootDysonReciprocalMoment x hη hx hLeft k)
    (δ/2) (half_pos hδ)
  have hEU := Metric.tendsto_nhds.mp (tendsto_squareRootDysonReciprocalMoment x hη hx hRight k)
    (δ/2) (half_pos hδ)
  filter_upwards [eventually_squareRootDysonInitial_lt hη hx hLeft,hs e he,hEL,hEU]
    with j hG hSj hLj hUj
  have hSj' := abs_lt.mp (show |s j-a| < e by simpa only [Real.dist_eq] using hSj)
  let z (i : Fin (m j+1)) := x j i/criticalCount (m j)
  have hMono := (strictAntiOn_finiteDysonReciprocalMoment z hk).antitoneOn
  have hsL : a-e ≤ s j := by linarith only [hSj'.1]
  have hsR : s j ≤ a+e := by linarith only [hSj'.2]
  have hSPoints (i : Fin (m j+1)) : z i < s j := (hG i).trans_le hsL
  have hRPoints (i : Fin (m j+1)) : z i < a+e := (hSPoints i).trans_le hsR
  have hDirL := div_le_div_of_nonneg_right (hMono hG hSPoints hsL) (criticalCount_pos (m j)).le
  have hDirU := div_le_div_of_nonneg_right (hMono hSPoints hRPoints hsR) (criticalCount_pos (m j)).le
  simp only [Real.dist_eq,abs_lt] at hL hU hLj hUj ⊢
  exact ⟨by linarith only [hDirU,hUj.1,hU.1],by linarith only [hDirL,hLj.2,hL.2]⟩

end

end AggarwalHuang
