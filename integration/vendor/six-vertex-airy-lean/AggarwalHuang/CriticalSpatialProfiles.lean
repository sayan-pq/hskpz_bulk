import AggarwalHuang.CriticalExteriorGlobalLaw
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Spatial profile events for the conditioning in Section 3.6

Distance to the allowed profiles gives the measurable relaxation of PFL.
A strict enlargement of its tolerance recovers an actual witness and
does not require attainment in the highest derivative norm.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def spatialProfileClass (B : ℝ) (g : ℝ → ℝ) : Prop :=
  let D := Icc (0 : ℝ) 1
  ContDiffOn ℝ (50 : ℕ∞) g D ∧
    ∀ k : ℕ, k ≤ 50 → ∀ u ∈ D,
      |iteratedDerivWithin k (fun x => g x - g 0) D u| ≤ B

def spatialProfileVectors (m : ℕ) (B : ℝ) : Set (Fin (m+1) → ℝ) :=
  {v | ∃ g : ℝ → ℝ, spatialProfileClass B g ∧
    ∀ i : Fin (m+1), v i = g (((i.val:ℝ)+1)/((m:ℝ)+1))}

def spatialProfileEvent (m : ℕ) (B e : ℝ) : Set (Fin (m+1) → ℝ) :=
  {v | Metric.infDist v (spatialProfileVectors m B) ≤ e}

theorem isClosed_spatialProfileEvent (m : ℕ) (B e : ℝ) :
    IsClosed (spatialProfileEvent m B e) :=
  isClosed_le (Metric.continuous_infDist_pt _) continuous_const

theorem spatialProfileEvent_of_witness {m : ℕ} {B e : ℝ} {v : Fin (m+1) → ℝ}
    {g : ℝ → ℝ} (hg : spatialProfileClass B g)
    (h : ∀ i : Fin (m+1), |v i - g (((i.val:ℝ)+1)/((m:ℝ)+1))| ≤ e) :
    v ∈ spatialProfileEvent m B e := by
  let w (i : Fin (m+1)) := g (((i.val:ℝ)+1)/((m:ℝ)+1))
  have hw : w ∈ spatialProfileVectors m B := ⟨g,hg,fun _ => rfl⟩
  have he : 0 ≤ e := (abs_nonneg _).trans (h 0)
  exact (Metric.infDist_le_dist_of_mem hw).trans ((dist_pi_le_iff he).mpr (fun i => by
    simpa only [Real.dist_eq] using h i))

theorem spatialProfileEvent_exists_witness {m : ℕ} {B e E : ℝ} {v : Fin (m+1) → ℝ}
    (hP : (spatialProfileVectors m B).Nonempty) (he : e < E) (h : v ∈ spatialProfileEvent m B e) :
    ∃ g : ℝ → ℝ, spatialProfileClass B g ∧
      ∀ i : Fin (m+1), |v i - g (((i.val:ℝ)+1)/((m:ℝ)+1))| < E := by
  obtain ⟨w,⟨g,hg,hw⟩,hv⟩ := (Metric.infDist_lt_iff hP).mp (h.trans_lt he)
  refine ⟨g,hg,fun i => ?_⟩
  rw [← hw i, ← Real.dist_eq]
  exact (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hv)).mp hv i

/-- All normalized rows of a bridge family satisfy the spatial profile
test. The unit parameter follows exactly the physical Gibbs interval. -/
def spatialBridgeProfileEvent (m : ℕ) (B e : ℝ) : Set (Block m) :=
  {Z | ∀ t : UnitTime,
    (fun i : Fin (m+1) => ((m:ℝ)+1)^(-(2/3:ℝ)) * Z i t) ∈ spatialProfileEvent m B e}

theorem measurableSet_spatialBridgeProfileEvent (m : ℕ) (B e : ℝ) :
    MeasurableSet (spatialBridgeProfileEvent m B e) := by
  have h : spatialBridgeProfileEvent m B e = ⋂ t : UnitTime,
      (fun Z : Block m => fun i : Fin (m+1) => ((m:ℝ)+1)^(-(2/3:ℝ)) * Z i t) ⁻¹'
        spatialProfileEvent m B e := by
    ext Z
    simp only [spatialBridgeProfileEvent, mem_setOf, mem_iInter, mem_preimage]
  rw [h]
  apply IsClosed.measurableSet
  exact isClosed_iInter fun t => (isClosed_spatialProfileEvent m B e).preimage
    (continuous_pi fun i => continuous_const.mul ((continuous_eval_const _).comp (continuous_apply i)))

theorem eventually_log_rank_profileTolerance :
    ∀ᶠ m : ℕ in atTop, ((m:ℝ)+1)⁻¹ * (Real.log ((m:ℝ)+1)) ^ (7 : ℕ) <
      ((m:ℝ)+1) ^ (-(19/20:ℝ)) := by
  have hx : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hL := (isLittleO_log_rpow_rpow_atTop (s := 1/20) 7 (by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hx.eventually hL] with m hm
  let x := (m:ℝ)+1
  have hp : 0 < x := by unfold x; positivity
  have h1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hX : 0 < x^(1/20:ℝ) := Real.rpow_pos_of_pos hp _
  change ‖Real.log x ^ (7:ℝ)‖ ≤ (1/2)*‖x^(1/20:ℝ)‖ at hm
  rw [show Real.log x^(7:ℝ) = Real.log x^(7:ℕ) by rw [← Real.rpow_natCast (Real.log x) 7]; norm_num,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _), Real.norm_of_nonneg hX.le] at hm
  have hh : (1/2:ℝ) * x^(1/20:ℝ) < x^(1/20:ℝ) := by linarith only [hX]
  have h := mul_lt_mul_of_pos_left (hm.trans_lt hh) (inv_pos.mpr hp)
  rw [← Real.rpow_neg_one, ← Real.rpow_add hp] at h
  norm_num at h
  rwa [Real.rpow_neg_one] at h

/-- The profile tolerance from Theorem 3.14 fits the larger tolerance
needed by the curvature theorem, with an actual admissible witness. -/
theorem eventually_spatialBridgeProfileEvent_exists_witness {B : ℝ}
    (hP : ∀ m, (spatialProfileVectors m B).Nonempty) :
    ∀ᶠ m in atTop, ∀ Z ∈ spatialBridgeProfileEvent m B
      (((m:ℝ)+1)⁻¹ * (Real.log ((m:ℝ)+1))^(7:ℕ)), ∀ t : UnitTime,
        ∃ g : ℝ → ℝ, spatialProfileClass B g ∧ ∀ i : Fin (m+1),
          |((m:ℝ)+1)^(-(2/3:ℝ)) * Z i t - g (((i.val:ℝ)+1)/((m:ℝ)+1))| <
            ((m:ℝ)+1)^(-(19/20:ℝ)) := by
  filter_upwards [eventually_log_rank_profileTolerance] with m hm Z hZ t
  exact spatialProfileEvent_exists_witness (hP m) hm (hZ t)


/-- The top-control events used in the probability estimate of Theorem 3.14. -/
def spatialProfileTopControl (n : ℕ) (ω c B : ℝ) : Set Ensemble :=
  ⋂ j : Fin ⌊(ω^2)⁻¹⌋₊,
    let ξ := (n:ℝ) ^ (((j.val:ℝ)+1)*ω/3)
    topEvent (c*ξ^2) (Icc (-B*ξ) (B*ξ))

/-- Theorem 3.14 for the closed profile test. Its original witness event
implies this version at the same tolerance. -/
def HasSpatialRegularityEstimates (μ : Measure Ensemble) : Prop :=
  ∀ A > 1, ∃ ω ∈ Ioo (0:ℝ) (1/2), ∃ c ∈ Ioo (0:ℝ) 1, ∃ C > 1, ∀ᶠ m : ℕ in atTop,
    let n := m+1
    let T := A * onScaleTime n
    let F := spatialBridgeProfileEvent m C (((n:ℝ)⁻¹) * (Real.log (n:ℝ))^(7:ℕ))
    μ (spatialProfileTopControl n ω c C ∩ (extractBlock (-T) T n m ⁻¹' F)ᶜ) ≤
      ENNReal.ofReal (C*(n:ℝ)^(-(50:ℝ)))

/-- Corollary 3.4 extends to a real scale by rounding up its cube. -/
theorem eventually_topEvent_compl_le_real
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hParabolic : HasParabolicDecay μ) {B ϑ ρ : ℝ}
    (hϑ : 0 < ϑ) (hρ : 0 < ρ) :
    ∀ᶠ x : ℝ in atTop, μ (topEvent (ϑ*x^2) (Icc (-B*x) (B*x)))ᶜ ≤ ENNReal.ofReal ρ := by
  let K (x : ℝ) : ℕ := ⌈x^3⌉₊
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    have h := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).eventually_ge_atTop (k:ℝ)
    exact eventually_atTop.mp (h.mono fun x hx => Nat.cast_le.mp (hx.trans (Nat.le_ceil (x^3))))
  have h := eventually_topEvent_compl_le_of_gibbs hG hParabolic (B := B)
    (show 0 < ϑ/4 by positivity) hρ
  filter_upwards [hK.eventually h, eventually_ge_atTop (1:ℝ)] with x hx hx1
  let r := onScaleTime (K x)
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hK0 : 0 ≤ (K x : ℝ) := Nat.cast_nonneg _
  have hr : x ≤ r := by
    have h' := Real.rpow_le_rpow (pow_nonneg hx0 3) (Nat.le_ceil (x^3))
      (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0] at h'
    norm_num at h'
    exact h'
  have hr2 : r ≤ 2*x := by
    have h' : (K x:ℝ) ≤ (2*x)^3 := by
      refine (Nat.ceil_lt_add_one (pow_nonneg hx0 3)).le.trans ?_
      have hx3 : 1 ≤ x^3 := one_le_pow₀ hx1
      nlinarith only [hx3]
    have h := Real.rpow_le_rpow hK0 h' (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by norm_num) hx0)] at h
    norm_num at h
    exact h
  have hb : (ϑ/4)*r^2 ≤ ϑ*x^2 := by
    have hr0 := hx0.trans hr
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr2 2) (show 0 ≤ ϑ/4 by positivity)
    nlinarith only [h']
  have hsub : Icc (-B*x) (B*x) ⊆ Icc (-B*r) (B*r) := by
    intro t ht
    by_cases hB : 0 ≤ B
    · have h := mul_le_mul_of_nonneg_left hr hB
      exact ⟨by linarith only [ht.1,h], ht.2.trans h⟩
    · have hz := mul_neg_of_neg_of_pos (lt_of_not_ge hB) (zero_lt_one.trans_le hx1)
      exfalso
      have hh := ht.1.trans ht.2
      linarith only [hh,hz]
  exact (measure_mono (compl_subset_compl.mpr (topEvent_mono hb hsub))).trans hx

set_option maxHeartbeats 1100000 in
private theorem eventually_spatialProfileTopControl_high_probability
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hParabolic : HasParabolicDecay μ) {ω c B ε : ℝ} (hω : 0 < ω) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, μ (spatialProfileTopControl (m+1) ω c B)ᶜ ≤ ENNReal.ofReal ε := by
  let N := ⌊(ω^2)⁻¹⌋₊
  let b := ε / ((N:ℝ)+1)
  have hb : 0 < b := div_pos hε (by dsimp [N]; positivity)
  let ξ (m : ℕ) (j : Fin N) := ((m:ℝ)+1)^(((j.val:ℝ)+1)*ω/3)
  have hScale (j : Fin N) : Tendsto (fun m => ξ m j) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < ((j.val:ℝ)+1)*ω/3 from
      div_pos (mul_pos (by positivity) hω) (by norm_num))).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hp (j : Fin N) :
      ∀ᶠ m : ℕ in atTop, μ (topEvent (c*(ξ m j)^2) (Icc (-B*ξ m j) (B*ξ m j)))ᶜ ≤
        ENNReal.ofReal b := by
    exact (hScale j).eventually
      (eventually_topEvent_compl_le_real hG hParabolic (B := B) hc hb)
  filter_upwards [eventually_all.mpr hp] with m hm
  unfold spatialProfileTopControl
  push_cast
  change μ (⋂ j : Fin N, topEvent (c*(ξ m j)^2) (Icc (-B*ξ m j) (B*ξ m j)))ᶜ ≤ _
  rw [compl_iInter]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hm j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  unfold b
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr
    (by nlinarith only [hε])


private theorem measurableSet_spatialProfileTopControl_exterior (a b : ℝ) {m k n : ℕ}
    (hk : 0 < k) (ω c B : ℝ) :
    MeasurableSet[exteriorSigma k m a b] (spatialProfileTopControl n ω c B) := by
  let M := exteriorSigma k m a b
  letI : MeasurableSpace Ensemble := M
  apply MeasurableSet.iInter
  intro j
  let ξ := (n:ℝ)^(((j.val:ℝ)+1)*ω/3)
  let f (L : Ensemble) (t : ℝ) := |parabolicResidual 0 t L| - c*ξ^2
  have hF (L : Ensemble) : Continuous (f L) := by
    unfold f parabolicResidual
    fun_prop
  have hM (t : ℝ) : Measurable (fun L : Ensemble => f L t) := by
    have ht : Measurable[M] (fun L => L 0 t) := measurable_eval_exterior _ _ _ _ _ _
      (by simp [hk.ne'])
    unfold f parabolicResidual
    exact (((ht.add_const _).sub_const _).abs).sub_const _
  have he : topEvent (c*ξ^2) (Icc (-B*ξ) (B*ξ)) =
      {L | ∀ t ∈ Icc (-B*ξ) (B*ξ), f L t ≤ 0} := by
    ext L
    simpa only [f, sub_nonpos, mem_setOf_eq] using
      (mem_topEvent (L := L) (b := c*ξ^2) (D := Icc (-B*ξ) (B*ξ)))
  change MeasurableSet (topEvent (c*ξ^2) (Icc (-B*ξ) (B*ξ)))
  rw [he]
  exact measurableSet_forall_continuous_nonpos_on _ f hF hM

/-- Conditioning the profile event on the exterior gives the
(n^{-20}) test in (3.27), via the conditional Markov bound in §3.6. -/
theorem eventually_spatialBridgeProfile_conditional
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hParabolic : HasParabolicDecay μ) (hSpatial : HasSpatialRegularityEstimates μ)
    {A ε : ℝ} (hA : 1 < A) (hε : 0 < ε) :
    ∃ C > 1, ∀ᶠ m : ℕ in atTop,
      let n := m+1
      let T := A * onScaleTime n
      let F := spatialBridgeProfileEvent m C (((n:ℝ)⁻¹) * (Real.log (n:ℝ))^(7:ℕ))
      ∃ E : Set Ensemble, MeasurableSet[exteriorSigma n m (-T) T] E ∧
        μ Eᶜ ≤ ENNReal.ofReal ε ∧
        ∀ L ∈ E, avoidanceBlockMeasure 1 (-T) T n m L Fᶜ ≤
          ENNReal.ofReal ((n:ℝ)^(-(20:ℝ))) := by
  obtain ⟨ω,hω,c,hc,C,hC,hBound⟩ := hSpatial A hA
  refine ⟨C,hC,?_⟩
  have hX : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun m : ℕ => C * ((m:ℝ)+1)^(-(30:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 30)).comp hX).const_mul C
  filter_upwards [hBound, eventually_spatialProfileTopControl_high_probability hG hParabolic
    (B := C) hω.1 hc.1 (half_pos hε), hSmall.eventually_lt_const (half_pos hε)]
    with m hAprob hTop hTail
  dsimp only
  let n := m+1
  let T := A * onScaleTime n
  let F := spatialBridgeProfileEvent m C (((n:ℝ)⁻¹) * (Real.log (n:ℝ))^(7:ℕ))
  let U := spatialProfileTopControl n ω c C
  let α := ENNReal.ofReal ((n:ℝ)^(-(20:ℝ)))
  let K (L : Ensemble) := avoidanceBlockMeasure 1 (-T) T n m L Fᶜ

  let W : Set Ensemble := {L | K L ≤ α}
  let E := U ∩ W
  have hT : 0 < T := mul_pos (zero_lt_one.trans hA) (onScaleTime_pos (Nat.succ_pos _))
  have hab : -T < T := (neg_lt_zero.mpr hT).trans hT
  have hF : MeasurableSet F := measurableSet_spatialBridgeProfileEvent _ _ _
  have hUm : MeasurableSet[exteriorSigma n m (-T) T] U := measurableSet_spatialProfileTopControl_exterior _ _ (Nat.succ_pos _) _ _ _
  have hKm : Measurable[exteriorSigma n m (-T) T] K := ((hG.2.2 (-T) T n m hab).2 _ hF.compl).1
  have hEm : MeasurableSet[exteriorSigma n m (-T) T] E :=
    @MeasurableSet.inter _ (exteriorSigma n m (-T) T) _ _ hUm (hKm measurableSet_Iic)
  refine ⟨E,hEm,?_,fun L hL => hL.2⟩
  have hUm' : MeasurableSet U := exteriorSigma_le n m (-T) T U hUm
  have hKm' : Measurable K := hKm.mono (exteriorSigma_le n m (-T) T) le_rfl
  have hKbound : (∫⁻ L, U.indicator K L ∂μ) ≤ ENNReal.ofReal (C*(n:ℝ)^(-(50:ℝ))) := by
    rw [lintegral_indicator hUm']
    have h := (((hG.2.2 (-T) T n m hab).2 _ hF.compl).2 U hUm).symm
    change (∫⁻ L in U, K L ∂μ) = μ (U ∩ extractBlock (-T) T n m ⁻¹' Fᶜ) at h
    rw [h, preimage_compl]
    exact hAprob
  have hαp : 0 < α := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by unfold n; positivity) _)
  have hαt : α ≠ ∞ := ENNReal.ofReal_ne_top
  have he : U ∩ Wᶜ ⊆ {L | α ≤ U.indicator K L} := by
    intro L hL
    rw [mem_setOf_eq, indicator_of_mem hL.1]
    have h' : ¬ K L ≤ α := hL.2
    exact (lt_of_not_ge h').le
  have hMk := meas_ge_le_lintegral_div (μ := μ) (hKm'.indicator hUm').aemeasurable hαp.ne' hαt
  have hP : μ (U ∩ Wᶜ) ≤ ENNReal.ofReal (ε/2) := by
    refine ((measure_mono he).trans hMk).trans ((ENNReal.div_le_div_right hKbound α).trans ?_)
    have hz : 0 < (n:ℝ) := by unfold n; positivity
    change ENNReal.ofReal (C*(n:ℝ)^(-(50:ℝ))) /
      ENNReal.ofReal ((n:ℝ)^(-(20:ℝ))) ≤ _
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hz _), mul_div_assoc,
      ← Real.rpow_sub hz]
    norm_num
    apply ENNReal.ofReal_le_ofReal
    convert hTail.le using 1
    unfold n
    push_cast
    rw [Real.rpow_neg (by positivity)]
    norm_num
  have hSub : Eᶜ ⊆ Uᶜ ∪ (U ∩ Wᶜ) := by
    intro L hL
    by_cases h : L ∈ U
    · exact Or.inr ⟨h,fun hp => hL ⟨h,hp⟩⟩
    · exact Or.inl h
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ((add_le_add hTop hP).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
  congr 1
  ring

end

end AggarwalHuang
