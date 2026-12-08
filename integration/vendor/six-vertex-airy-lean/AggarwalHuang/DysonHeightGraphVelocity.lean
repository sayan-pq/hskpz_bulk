import AggarwalHuang.DysonHeightGraphPhase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrable velocity of the height graph
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def dysonHeightGraphVelocity {n : ℕ} (x : Fin n → ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -dysonHeightFirstSq x s (v s)/(v s*dysonHeightMassSq x s (v s))

theorem hasDerivAt_dysonHeightGraph {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ}
    {v : ℝ → ℝ} {a b t s : ℝ} (hs : s ∈ Ioo a b)
    (hMass : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = t⁻¹) :
    HasDerivAt v (dysonHeightGraphVelocity x v s) s := by
  have hN : ∀ᶠ r in 𝓝 s, r ∈ Ioo a b := Ioo_mem_nhds hs.1 hs.2
  exact hasDerivAt_dysonHeightGraph_of_mass_constant x t (hN.mono hMass)

private theorem continuousOn_dysonHeightGraphVelocity {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {v : ℝ → ℝ} (hv : Continuous v) {K : Set ℝ}
    (hV : ∀ s ∈ K, 0 < v s) :
    ContinuousOn (dysonHeightGraphVelocity x v) K := by
  have hD (i : Fin n) :
      ContinuousOn (fun r => (dysonDistanceSq (r-x i) (v r))^2) K :=
    ((((continuous_id.sub continuous_const).pow 2).add (hv.pow 2)).pow 2).continuousOn
  have hD₀ (i : Fin n) (r : ℝ) (hr : r ∈ K) :
      (dysonDistanceSq (r-x i) (v r))^2 ≠ 0 :=
    pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hV r hr))).ne'
  have hB : ContinuousOn (fun r => dysonHeightMassSq x r (v r)) K := by
    apply continuousOn_finsetSum
    exact fun i _ => (hD i).inv₀ (hD₀ i)
  have hC : ContinuousOn (fun r => dysonHeightFirstSq x r (v r)) K := by
    apply continuousOn_finsetSum
    intro i _
    exact (continuousOn_id.sub continuousOn_const).div (hD i) (hD₀ i)
  exact hC.neg.div (hv.continuousOn.mul hB) (fun r hr =>
    (mul_pos (hV r hr) (dysonHeightMassSq_pos x r (hV r hr))).ne')

private theorem dysonHeightGraphVelocity_nonneg_of_left {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {v : ℝ → ℝ} {s : ℝ} (hs : ∀ i, s ≤ x i) (hv : 0 < v s) :
    0 ≤ dysonHeightGraphVelocity x v s := by
  unfold dysonHeightGraphVelocity
  apply div_nonneg _ (mul_pos hv (dysonHeightMassSq_pos x s hv)).le
  rw [neg_nonneg]
  unfold dysonHeightFirstSq
  exact Finset.sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs i)) (sq_nonneg _)

private theorem dysonHeightGraphVelocity_nonpos_of_right {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {v : ℝ → ℝ} {s : ℝ} (hs : ∀ i, x i ≤ s) (hv : 0 < v s) :
    dysonHeightGraphVelocity x v s ≤ 0 := by
  unfold dysonHeightGraphVelocity
  apply div_nonpos_of_nonpos_of_nonneg _ (mul_pos hv (dysonHeightMassSq_pos x s hv)).le
  rw [neg_nonpos]
  unfold dysonHeightFirstSq
  exact Finset.sum_nonneg fun i _ => div_nonneg (sub_nonneg.mpr (hs i)) (sq_nonneg _)

theorem intervalIntegrable_dysonHeightGraphVelocity {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {a b p q t : ℝ} (hap : a < p) (hpq : p ≤ q) (hqb : q < b)
    (hx : ∀ i, x i ∈ Icc p q) {v : ℝ → ℝ} (hv : Continuous v)
    (hMass : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = t⁻¹) :
    IntervalIntegrable (dysonHeightGraphVelocity x v) volume a b := by
  let d := dysonHeightGraphVelocity x v
  have hNear (r : ℝ) (hr : r ∈ Icc p q) : r ∈ Ioo a b :=
    ⟨hap.trans_le hr.1,hr.2.trans_lt hqb⟩
  have hMid : IntervalIntegrable d volume p q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact continuousOn_dysonHeightGraphVelocity x hv fun s hs => (hMass s (hNear s hs)).1
  have hL : IntervalIntegrable d volume a p := by
    have hDer (u : ℝ) (hu : u ∈ Ioo a p) : HasDerivAt v (d u) u :=
      hasDerivAt_dysonHeightGraph ⟨hu.1,hu.2.trans_le (hpq.trans hqb.le)⟩ hMass
    have hPos (u : ℝ) (hu : u ∈ Ioo a p) : 0 ≤ d u :=
      dysonHeightGraphVelocity_nonneg_of_left x (fun i => hu.2.le.trans (hx i).1)
        (hMass u ⟨hu.1,hu.2.trans_le (hpq.trans hqb.le)⟩).1
    exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hv.continuousOn
      (by simpa only [min_eq_left hap.le,max_eq_right hap.le] using hDer)
      (by simpa only [min_eq_left hap.le,max_eq_right hap.le] using hPos)
  have hR : IntervalIntegrable d volume q b := by
    have hDer (u : ℝ) (hu : u ∈ Ioo q b) : HasDerivAt (fun s => -v s) (-d u) u :=
      (hasDerivAt_dysonHeightGraph ⟨(hap.le.trans hpq).trans_lt hu.1,hu.2⟩ hMass).neg
    have hPos (u : ℝ) (hu : u ∈ Ioo q b) : 0 ≤ -d u :=
      neg_nonneg.mpr (dysonHeightGraphVelocity_nonpos_of_right x
        (fun i => (hx i).2.trans hu.1.le) (hMass u ⟨(hap.le.trans hpq).trans_lt hu.1,hu.2⟩).1)
    have h := intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (a := q) (b := b) (g' := fun u => -d u) hv.neg.continuousOn
      (by
        rw [min_eq_left hqb.le, max_eq_right hqb.le]
        exact hDer)
      (by simpa only [min_eq_left hqb.le,max_eq_right hqb.le] using hPos)
    have hD : IntervalIntegrable (- -d) volume q b := h.neg
    simpa only [neg_neg] using hD
  exact (hL.trans hMid).trans hR

theorem dysonHeightMass_height_sq_le {n : ℕ} {x : Fin n → ℝ} {t s h : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hMass : dysonHeightMass x s h = t⁻¹) :
    h^2 ≤ (n:ℝ)*t := by
  have hM : dysonHeightMass x s h ≤ (n:ℝ)/h^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (h^2)⁻¹ := Finset.sum_le_sum fun i _ =>
        inv_anti₀ (sq_pos_of_pos hh) (le_add_of_nonneg_left (sq_nonneg (s-x i)))
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
  rw [hMass,← one_div,div_le_div_iff₀ ht (sq_pos_of_pos hh),one_mul] at hM
  exact hM

theorem dysonSaddle_dist_le_of_reciprocalMoment {n : ℕ} {x : Fin n → ℝ} {d s t : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, d ≤ |s-x i|)
    (hMass : finiteDysonReciprocalMoment x s 2 = t⁻¹) :
    d ≤ Real.sqrt ((n:ℝ)*t) := by
  have hM : finiteDysonReciprocalMoment x s 2 ≤ (n:ℝ)/d^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (d^2)⁻¹ := Finset.sum_le_sum fun i _ => by
        apply inv_anti₀ (sq_pos_of_pos hd)
        rw [← sq_abs (s-x i)]
        exact pow_le_pow_left₀ hd.le (hx i) 2
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
  rw [hMass,← one_div,div_le_div_iff₀ ht (sq_pos_of_pos hd),one_mul] at hM
  rw [← Real.sqrt_sq hd.le]
  exact Real.sqrt_le_sqrt hM

theorem dysonSaddles_width_le {n : ℕ} {x : Fin n → ℝ} {a b p q t : ℝ}
    (ht : 0 < t) (ha : a < p) (hb : q < b) (hx : ∀ i, x i ∈ Icc p q)
    (hL : finiteDysonReciprocalMoment x a 2 = t⁻¹)
    (hR : finiteDysonReciprocalMoment x b 2 = t⁻¹) :
    b-a ≤ q-p+2*Real.sqrt ((n:ℝ)*t) := by
  have hLow := dysonSaddle_dist_le_of_reciprocalMoment ht (sub_pos.mpr ha)
    (fun i => by rw [abs_of_neg (sub_neg.mpr (ha.trans_le (hx i).1))]; linarith [(hx i).1]) hL
  have hUp := dysonSaddle_dist_le_of_reciprocalMoment ht (sub_pos.mpr hb)
    (fun i => by rw [abs_of_pos (sub_pos.mpr ((hx i).2.trans_lt hb))]; linarith [(hx i).2]) hR
  linarith only [hLow,hUp]

theorem abs_dysonHeightGraphVelocity_le {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ)
    {v : ℝ → ℝ} {p q s h : ℝ} (hs : s ∈ Icc p q) (hx : ∀ i, x i ∈ Icc p q)
    (hh : 0 < h) (hv : h ≤ v s) :
    |dysonHeightGraphVelocity x v s| ≤ (q-p)/h := by
  have hv' := hh.trans_le hv
  let D (i : Fin n) := (dysonDistanceSq (s-x i) (v s))^2
  let B := dysonHeightMassSq x s (v s)
  have hB : 0 < B := dysonHeightMassSq_pos _ _ hv'
  let A := dysonHeightFirstSq x s (v s)
  have hA : |A| ≤ (q-p)*B := by
    unfold A B dysonHeightFirstSq dysonHeightMassSq
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    change |(s-x i)/D i| ≤ (q-p)*(D i)⁻¹
    have hD : 0 < D i := pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv')) _
    rw [abs_div,abs_of_pos hD,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (inv_nonneg.mpr hD.le)
    · linarith [hs.1,(hx i).2]
    · linarith [hs.2,(hx i).1]
  change |-A/(v s*B)| ≤ (q-p)/h
  rw [abs_div,abs_neg,abs_of_pos (mul_pos hv' hB)]
  refine (div_le_div_of_nonneg_right hA (mul_pos hv' hB).le).trans ?_
  have hCancel : (q-p)*B/(v s*B) = (q-p)/v s := by field_simp [hv'.ne',hB.ne']
  rw [hCancel]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hs.1.trans hs.2)) hh hv

/-- The two exterior portions of the height graph are monotone. Their
variation is bounded by the maximum height, and the middle derivative
is bounded on the fixed neighborhood of the support. -/
theorem integral_abs_dysonHeightGraphVelocity_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {a b p q t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (hap : a < p) (hpq : p ≤ q) (hqb : q < b) (hx : ∀ i, x i ∈ Icc p q)
    {v : ℝ → ℝ} (hv : Continuous v) (hA : v a = 0) (hB : v b = 0)
    (hMass : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = t⁻¹)
    (hHeight : ∀ s ∈ Icc p q, h ≤ v s) :
    (∫ s in a..b, |dysonHeightGraphVelocity x v s|) ≤
      2*Real.sqrt ((n:ℝ)*t)+(q-p)^2/h := by
  let d := dysonHeightGraphVelocity x v
  have hInt : IntervalIntegrable d volume a b :=
    intervalIntegrable_dysonHeightGraphVelocity x hap hpq hqb hx hv hMass
  have hAB : a ≤ b := (hap.le.trans hpq).trans hqb.le
  have hI (u w : ℝ) (hu : a ≤ u) (hw : w ≤ b) (huw : u ≤ w) :
      IntervalIntegrable d volume u w :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huw enorm_ne_top).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hAB enorm_ne_top).mp hInt).mono_set
        (Icc_subset_Icc hu hw))
  have hD (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt v (d s) s := hasDerivAt_dysonHeightGraph hs hMass
  have hMidP : p ∈ Ioo a b := ⟨hap,hpq.trans_lt hqb⟩
  have hMidQ : q ∈ Ioo a b := ⟨hap.trans_le hpq,hqb⟩
  have hMax (s : ℝ) (hs : s ∈ Ioo a b) : v s ≤ Real.sqrt ((n:ℝ)*t) := by
    have h := hMass s hs
    rw [← Real.sqrt_sq h.1.le]
    exact Real.sqrt_le_sqrt (dysonHeightMass_height_sq_le ht h.1 h.2)
  have hLeftEq : (∫ s in a..p, |d s|) = v p := by
    have hEq (s : ℝ) (hs : s ∈ Icc a p) : |d s| = d s := by
      apply abs_of_nonneg
      rcases hs.1.eq_or_lt with h | h
      · simp [d,← h,dysonHeightGraphVelocity,hA]
      · exact dysonHeightGraphVelocity_nonneg_of_left x (fun i => hs.2.trans (hx i).1)
          (hMass _ ⟨h,hs.2.trans_lt hMidP.2⟩).1
    rw [intervalIntegral.integral_congr (fun s hs => hEq s (by simpa only [uIcc_of_le hap.le] using hs))]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hap.le hv.continuousOn
      (fun s hs => hD s ⟨hs.1,hs.2.trans hMidP.2⟩) (hI a p le_rfl hMidP.2.le hap.le)
    simpa only [hA,sub_zero] using hFTC
  have hRightEq : (∫ s in q..b, |d s|) = v q := by
    have hEq (s : ℝ) (hs : s ∈ Icc q b) : |d s| = -d s := by
      apply abs_of_nonpos
      rcases hs.2.eq_or_lt with h | h
      · simp [d,h,dysonHeightGraphVelocity,hB]
      · exact dysonHeightGraphVelocity_nonpos_of_right x (fun i => (hx i).2.trans hs.1)
          (hMass _ ⟨hMidQ.1.trans_le hs.1,h⟩).1
    rw [intervalIntegral.integral_congr (fun s hs => hEq s (by simpa only [uIcc_of_le hqb.le] using hs))]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hqb.le hv.neg.continuousOn
      (fun s hs => (hD s ⟨hMidQ.1.trans hs.1,hs.2⟩).neg) (hI q b hMidQ.1.le le_rfl hqb.le).neg
    simpa only [Pi.neg_apply, hB, neg_zero, zero_sub, neg_neg] using hFTC
  have hMidBound : (∫ s in p..q, |d s|) ≤ (q-p)^2/h := by
    have h := intervalIntegral.integral_mono_on hpq (hI p q hap.le hqb.le hpq).abs
      (intervalIntegrable_const (c := (q-p)/h))
      (fun s hs => abs_dysonHeightGraphVelocity_le x hs hx hh (hHeight s hs))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    exact h.trans_eq (by ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI a q le_rfl hqb.le hMidQ.1.le).abs
    (hI q b hMidQ.1.le le_rfl hqb.le).abs,
    ← intervalIntegral.integral_add_adjacent_intervals (hI a p le_rfl hMidP.2.le hap.le).abs
      (hI p q hap.le hqb.le hpq).abs,hLeftEq,hRightEq]
  linarith only [hMidBound,hMax p hMidP,hMax q hMidQ]

end

end AggarwalHuang
