module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingRankedTails
public import HalfSpaceKPZ.Polymer.OConnellYorGaussianRankedPaths
public import HalfSpaceKPZ.Probability.GeometricGridFineModulus

/-! # Common-noise compact-uniform convergence of the actual ranked paths -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The actual moving ranked paths have a uniform modulus in probability
on each fixed compact interval. -/
theorem eventually_modulus_oyMovingCenteredRankedPath (m : ℕ) {t x R : ℝ} {n : ℕ → ℕ}
    (ht : 0 < t) (hR : 0 ≤ R)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
      whiteNoiseLaw {ω | ∃ y z : Icc (-R) R, dist y z < δ ∧
        η < |oyMovingCenteredRankedPath m (n N) N ht ω y -
          oyMovingCenteredRankedPath m (n N) N ht ω z|} ≤ ε := by
  let S := |x|+1
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨C,hC,D,hD,hTail⟩ := exists_eventually_tail_oyMovingCenteredRankedPath
    m ht hS hR (show 0 < (4:ℝ) by norm_num)
  let I := Icc (-R) R
  let X (N : ℕ) (y : I) (ω : NoiseTests → ℝ) := oyMovingCenteredRankedPath m (n N) N ht ω y
  have hCont : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun y ↦ X N y ω) := fun N ↦
    ae_of_all _ fun ω ↦ (oyMovingCenteredRankedPath m (n N) N ht ω).continuous.comp continuous_subtypeVal
  let : Nonempty I := ⟨⟨0,by constructor <;> linarith⟩⟩
  obtain ⟨L,hL⟩ := exists_nat_gt R
  let f (y : I) : Fin 1 → ℝ := fun _ ↦ y.val
  have hf : Isometry f := by
    refine Isometry.of_dist_eq ?_
    intro y z
    rw [dist_pi_const]
    rfl
  obtain ⟨grid,pick,hCover⟩ := exists_geometricGrids_of_isometry f hf L
    (fun y _ ↦ (abs_le.mpr y.property).trans hL.le)
  let ν := oyMovingRankExponent m
  let α := ν/2
  have hν : 0 < ν := oyMovingRankExponent_pos m
  have hα : 0 < α := by unfold α; positivity
  have hGap : 0 < ν-α := by unfold α; linarith
  have hHalf : 0 ≤ (1/2:ℝ) := by norm_num
  have hHalf' : (1/2:ℝ) < 1 := by norm_num
  have hSmall : Tendsto (fun j : ℕ ↦ 3*(1/2:ℝ)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hHalf hHalf').const_mul (3:ℝ)
  have hThreshold : Tendsto (fun j : ℕ ↦ (D*3^ν)*((1/2:ℝ)^(ν-α))^j) atTop (𝓝 0) := by
    have hBase : (1/2:ℝ)^(ν-α) < 1 := Real.rpow_lt_one (by norm_num) hHalf' hGap
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (rpow_nonneg hHalf _) hBase).const_mul (D*3^ν)
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp ((hSmall.eventually_le_const zero_lt_one).and
    (hThreshold.eventually_le_const zero_lt_one))
  let K := ((2*L+1:ℕ):ℝ)^2*(1+2)*(C.toReal*3^(4:ℝ))
  let Q : ℝ := 1/4
  have hK : 0 ≤ K := by unfold K; positivity
  have hQ : 0 ≤ Q := by norm_num [Q]
  have hQ₁ : Q < 1 := by norm_num [Q]
  refine eventually_modulus_of_geometricGrid_badEventBound whiteNoiseLaw X hCont
    hK hQ hQ₁ hα grid pick hCover J₀ ?_ hη hε
  have hPin := (continuous_abs.continuousAt.tendsto.comp hx).eventually_le_const (lt_add_one |x|)
  filter_upwards [hTail,hPin,eventually_rank_le_ambient ht hn m,eventually_oyPoissonTerminalBox_le_sq 0 hn]
    with N hN hPinN hRank hBox
  intro j hj
  have hJ₁ := (hJ j hj).1
  have hJ₂ := (hJ j hj).2
  have hAll (p q : I) (hpq : dist p q ≤ 3*(1/2:ℝ)^j) :
      whiteNoiseLaw {ω | ((1/2:ℝ)^α)^j < dist (X N p ω) (X N q ω)} ≤
        ENNReal.ofReal (C.toReal*dist p q^(4:ℝ)) := by
    by_cases hEq : p = q
    · subst q
      have hE : {ω | ((1/2:ℝ)^α)^j < dist (X N p ω) (X N p ω)} = ∅ := by
        ext ω
        simp only [dist_self,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_lt]
        positivity
      rw [hE,measure_empty]
      exact zero_le
    have hpq₀ : 0 < dist p q := dist_pos.mpr hEq
    have hPow : D*dist p q^ν ≤ ((1/2:ℝ)^α)^j := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpq₀.le hpq hν.le) hD.le).trans ?_
      have hSwap : (((1/2:ℝ)^j)^ν) = (((1/2:ℝ)^ν)^j) := by
        rw [← Real.rpow_natCast (1/2:ℝ),← Real.rpow_mul hHalf,
          ← Real.rpow_natCast ((1/2:ℝ)^ν),← Real.rpow_mul hHalf,mul_comm (j:ℝ)]
      have hAlgebra : D*(3*(1/2:ℝ)^j)^ν =
          (D*3^ν)*((1/2:ℝ)^(ν-α))^j * ((1/2:ℝ)^α)^j := by
        calc
          _ = (D*3^ν)*((1/2:ℝ)^ν)^j := by
            rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,hSwap]
          _ = _ := by
            rw [mul_assoc (D*3^ν),← mul_pow,← Real.rpow_add (by norm_num),sub_add_cancel]
      rw [hAlgebra]
      exact mul_le_of_le_one_left (by positivity) hJ₂
    have hPv : dist p q = |p.val-q.val| := Real.dist_eq _ _
    have hB : n N ≤ N^2 := by simpa only [Nat.add_zero] using hBox
    have hPn : |oyConsecutivePinCenter N t (n N)| ≤ S := hPinN
    have h := hN (n N) hRank hB hPn p.val q.val (abs_le.mpr p.property) (abs_le.mpr q.property)
      (hPv ▸ hpq₀) (hPv ▸ hpq.trans hJ₁)
    rw [hPv,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hC]
    exact (measure_mono fun _ hω ↦ lt_of_le_of_lt hPow hω).trans h
  have hGrid := measure_geometricGridBadEvent_fixedThreshold_le (α := α) ENNReal.toReal_nonneg
    (by norm_num : 0 ≤ (4:ℝ)) ((2*L+1)^1) (2^1) grid j hAll
  convert hGrid using 2
  norm_num [K,Q]

/-- The actual centered O'Connell–Yor ranked paths converge on the common
physical noise uniformly in probability over each compact spatial interval. -/
theorem tendsto_uniform_oyMovingCenteredRankedPath (m : ℕ) {t x R : ℝ} {n : ℕ → ℕ}
    (ht : 0 < t) (hR : 0 ≤ R) (G : OYGaussianRankedPathVersion t ht)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N ↦ whiteNoiseLaw {ω | ∃ y : Icc (-R) R,
      a ≤ |oyMovingCenteredRankedPath m (n N) N ht ω y - G.paths ω m (y.val-x)|}) atTop (𝓝 0) := by
  let I := Icc (-R) R
  let X (N : ℕ) (y : I) (ω : NoiseTests → ℝ) := oyMovingCenteredRankedPath m (n N) N ht ω y
  let Y (y : I) (ω : NoiseTests → ℝ) := G.paths ω m (y.val-x)
  have hPoint (y : I) : TendstoInMeasure whiteNoiseLaw (fun N ↦ X N y) atTop (Y y) := by
    have hBase := tendstoInMeasure_oyCenteredCoalescingRankedLog_duration m y.val ht hn hx
    have hAe : (fun ω ↦ oyGaussianCoalescingRankedLog m t (x-y.val) ht ω) =ᵐ[whiteNoiseLaw] Y y := by
      have h := G.ae_eq m (y.val-x)
      rwa [neg_sub] at h
    refine hBase.congr' ?_ hAe
    filter_upwards [eventually_oyMovingRankedTime_apply ht R] with N hTime
    exact ae_of_all _ fun ω ↦ by
      change _ = oyCenteredCoalescingRankedLog m (n N) N (oyMovingRankedTime N ht y.val) ω
      rw [hTime y.val (abs_le.mpr y.property)]
  have hY (y : I) : AEMeasurable (Y y) whiteNoiseLaw :=
    ((ContinuousMap.measurable_eval (y.val-x)).comp ((measurable_pi_apply m).comp G.measurable_paths)).aemeasurable
  have hCont : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun y ↦ Y y ω) := ae_of_all _ fun ω ↦
    (G.paths ω m).continuous.comp (continuous_subtypeVal.sub continuous_const)
  exact tendsto_measure_uniform_error_of_pointwise X Y hPoint hY hCont
    (fun η hη ε hε ↦ eventually_modulus_oyMovingCenteredRankedPath m ht hR hn hx hη hε) ha

/-- The actual moving paths converge in probability in the uniform metric
on any closed bounded interval. -/
theorem tendstoInMeasure_oyMovingCenteredRankedPath_restrict (m : ℕ) {t x : ℝ} {n : ℕ → ℕ}
    (ht : 0 < t) (G : OYGaussianRankedPathVersion t ht)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) (a b : ℝ) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦ (oyMovingCenteredRankedPath m (n N) N ht ω).comp
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))) atTop
      (fun ω ↦ (G.paths ω m).comp ⟨fun y : Icc a b ↦ y.val-x,continuous_subtypeVal.sub continuous_const⟩) := by
  let R := max |a| |b|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  rw [tendstoInMeasure_iff_dist]
  intro u hu
  have hLim := tendsto_uniform_oyMovingCenteredRankedPath m ht hR G hn hx (half_pos hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ ↦ zero_le) (fun N ↦ measure_mono ?_)
  intro ω hω
  by_contra hNone
  have hBound (y : Icc a b) : |oyMovingCenteredRankedPath m (n N) N ht ω y -
      G.paths ω m (y.val-x)| ≤ u/2 := by
    have hyA : -R ≤ y.val := (abs_le.mp (le_max_left |a| |b|)).1.trans y.property.1
    have hyB : y.val ≤ R := y.property.2.trans ((le_abs_self b).trans (le_max_right _ _))
    exact (lt_of_not_ge (fun h ↦ hNone ⟨⟨y.val,hyA,hyB⟩,h⟩)).le
  let A := (oyMovingCenteredRankedPath m (n N) N ht ω).comp
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))
  let B := (G.paths ω m).comp ⟨fun y : Icc a b ↦ y.val-x,continuous_subtypeVal.sub continuous_const⟩
  change u ≤ dist A B at hω
  have hle : dist A B ≤ u/2 := (ContinuousMap.dist_le (half_pos hu).le).2 (fun y ↦ by
    simpa only [A,B,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Real.dist_eq] using hBound y)
  exact (lt_irrefl u) (hω.trans_lt (hle.trans_lt (half_lt_self hu)))

/-- Any finite family of fixed ranks converges jointly in the uniform
metric on a common compact interval. -/
theorem tendstoInMeasure_oyMovingCenteredRankedPath_restrict_finite {j : ℕ} (ranks : Fin j → ℕ)
    {t x : ℝ} {n : ℕ → ℕ} (ht : 0 < t) (G : OYGaussianRankedPathVersion t ht)
    (hn : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((n N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) (a b : ℝ) :
    TendstoInMeasure whiteNoiseLaw (fun N ω i ↦ (oyMovingCenteredRankedPath (ranks i) (n N) N ht ω).comp
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))) atTop
      (fun ω i ↦ (G.paths ω (ranks i)).comp ⟨fun y : Icc a b ↦ y.val-x,continuous_subtypeVal.sub continuous_const⟩) := by
  let X (N : ℕ) (ω : NoiseTests → ℝ) (i : Fin j) := (oyMovingCenteredRankedPath (ranks i) (n N) N ht ω).comp
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))
  let Y (ω : NoiseTests → ℝ) (i : Fin j) :=
    (G.paths ω (ranks i)).comp ⟨fun y : Icc a b ↦ y.val-x,continuous_subtypeVal.sub continuous_const⟩
  change TendstoInMeasure whiteNoiseLaw X atTop Y
  rw [tendstoInMeasure_iff_dist]
  intro u hu
  let S (N : ℕ) (i : Fin j) := {ω | u/2 ≤ dist (X N ω i) (Y ω i)}
  have hSum : Tendsto (fun N ↦ ∑ i, whiteNoiseLaw (S N i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦
      (tendstoInMeasure_iff_dist.mp
        (tendstoInMeasure_oyMovingCenteredRankedPath_restrict (ranks i) ht G hn hx a b)) (u/2) (half_pos hu))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ ↦ zero_le) (fun N ↦ ?_)
  have hSub : {ω | u ≤ dist (X N ω) (Y ω)} ⊆ ⋃ i, S N i := by
    intro ω hw
    by_contra hNone
    have hC (i : Fin j) : dist (X N ω i) (Y ω i) ≤ u/2 :=
      (lt_of_not_ge (fun hi ↦ hNone (mem_iUnion.mpr ⟨i,hi⟩))).le
    exact (not_lt_of_ge hw) (((dist_pi_le_iff (half_pos hu).le).mpr hC).trans_lt (half_lt_self hu))
  exact (measure_mono hSub).trans (by simpa only [tsum_fintype] using measure_iUnion_le (S N))

end HalfSpaceKPZ.Polymer
