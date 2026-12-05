module

public import HalfSpaceKPZ.Polymer.KPZStationaryHighRankPins
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Coarse rank descent from an order-only bridge midpoint lower bound -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- A wide hard redraw grows its top midpoint above a common lower bound
for the two endpoint vectors with fixed probability. The same constants
must work for all times, pins and strictly compatible continuous floors. -/
@[expose] def HardBridgeTopMidpointGrowth : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
    ∀ᶠ m : ℕ in atTop, ∀ {T : ℝ≥0} (hT : 0 < T)
      (p : BrownianCompactOneLowerParameters m T)
      (_ : StrictAnti p.1.1) (_ : StrictAnti p.1.2)
      (_ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
      (_ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m))
      (L : ℝ), L ≤ p.1.1 (Fin.last m) → L ≤ p.1.2 (Fin.last m) →
        q ≤ brownianHardNearestLowerCompactKernel m (√2) hT p
          {f | L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ f 0 ⟨T/2,(div_lt_self hT (by norm_num)).le⟩}

private theorem measure_kpzHard_top_midpoint_ge_of_two_high_pins
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hOrdered : ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (m : ℕ) (s t : ℝ) (hst : s < t) {q : ℝ≥0∞} {c : ℝ} (L : ℝ)
    (hGrowth : ∀ {T : ℝ≥0} (hT : 0 < T)
      (p : BrownianCompactOneLowerParameters m T)
      (_ : StrictAnti p.1.1) (_ : StrictAnti p.1.2)
      (_ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
      (_ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)),
      L ≤ p.1.1 (Fin.last m) → L ≤ p.1.2 (Fin.last m) →
      q ≤ brownianHardNearestLowerCompactKernel m (√2) hT p
        {f | L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ f 0 ⟨T/2,(div_lt_self hT (by norm_num)).le⟩})
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT)) :
    q * μ.toMeasure {f | L ≤ f m s ∧ L ≤ f m t} ≤
      μ.toMeasure {f | L+c*√((t-s)*((m:ℝ)+1)) ≤ f 0 ((s+t)/2)} := by
  let T := (t-s).toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  have hT' : (T:ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)
  let E := oySpatialTopBlockExterior m s T
  let I := oySpatialTopBlockWindow m s T
  let K := kpzHardKernel m s hT
  let P (e : OYSpatialTopBlockExterior m s T) :=
    oySpatialPrefixParameters m 0 s T (prefixProductProjection 1 e)
  let U : Set (OYSpatialTopBlockExterior m s T) :=
    {e | L ≤ (P e).1.1 (Fin.last m) ∧ L ≤ (P e).1.2 (Fin.last m)}
  let a : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let V : Set (Fin (m+1) → C(Iic T,ℝ)) :=
    {w | L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ w 0 a}
  have mE : Measurable E := measurable_oySpatialTopBlockExterior m s T
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow m s T).measurable
  have mP : Measurable P := (continuous_oySpatialPrefixParameters m 0 s T).measurable.comp
    (measurable_prefixProductProjection 1)
  have mU : MeasurableSet U := (measurableSet_le measurable_const
      ((measurable_pi_apply (Fin.last m)).comp mP.fst.fst)).inter
    (measurableSet_le measurable_const ((measurable_pi_apply (Fin.last m)).comp mP.fst.snd))
  have mV : MeasurableSet V := measurableSet_le measurable_const
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply 0))
  have hP₀ (f : ℕ → C(ℝ,ℝ)) (i : Fin (m+1)) : (P (E f)).1.1 i = f i.val s := rfl
  have hP₁ (f : ℕ → C(ℝ,ℝ)) (i : Fin (m+1)) : (P (E f)).1.2 i = f i.val t := by
    change f i.val (s+(T:ℝ)) = _
    rw [hT',add_sub_cancel]
  have hWall (f : ℕ → C(ℝ,ℝ)) (u : Iic T) : (P (E f)).2 u = f (m+1) (s+u.val) := rfl
  have hU : E ⁻¹' U = {f | L ≤ f m s ∧ L ≤ f m t} := by
    ext f
    change (L ≤ (P (E f)).1.1 (Fin.last m) ∧ L ≤ (P (E f)).1.2 (Fin.last m)) ↔ _
    rw [hP₀,hP₁]
    rfl
  have hV : I ⁻¹' V = {f | L+c*√((t-s)*((m:ℝ)+1)) ≤ f 0 ((s+t)/2)} := by
    have ha : s+(a.val:ℝ) = (s+t)/2 := by
      change s+(((T/2:ℝ≥0):ℝ)) = _
      push_cast
      rw [hT']
      ring
    ext f
    change (L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ f 0 (s+(a.val:ℝ))) ↔ _
    rw [hT',ha]
    rfl
  rw [← hU,← hV]
  have hSub : (fun f ↦ (E f,I f)) ⁻¹' (U ×ˢ V) ⊆ I ⁻¹' V := fun _ hw ↦ hw.2
  refine le_trans ?_ (measure_mono hSub)
  rw [← Measure.map_apply (mE.prodMk mI) (mU.prod mV),hGibbs m s T hT,
    Measure.compProd_apply_prod mU mV,
    setLIntegral_map mU (K.measurable_coe mV) mE,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hOrdered,ae_restrict_mem (mE mU)] with f hf hU'
  change L ≤ (P (E f)).1.1 (Fin.last m) ∧ L ≤ (P (E f)).1.2 (Fin.last m) at hU'
  rw [show K (E f) = brownianHardNearestLowerCompactKernel m (√2) hT (P (E f)) by
    exact (kpzHardKernel_apply_eq_prefix m 0 s hT (E f)).trans
      (kpzHardPrefixKernel_apply m 0 s hT _)]
  apply hGrowth hT (P (E f)) _ _ _ _ hU'.1 hU'.2
  · intro i j hij
    rw [hP₀,hP₀]
    exact hf s (Fin.val_strictMono hij)
  · intro i j hij
    rw [hP₁,hP₁]
    exact hf t (Fin.val_strictMono hij)
  · rw [hP₀,hWall]
    simp only [NNReal.coe_zero,add_zero]
    exact hf s (Nat.lt_succ_self _)
  · rw [hP₁,hWall]
    change f (m+1) (s+(T:ℝ)) < f m t
    rw [hT',add_sub_cancel]
    exact hf t (Nat.lt_succ_self _)


private theorem exists_measure_ge_eval_lt
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, μ.toMeasure {f | R ≤ f 0 0} < ε := by
  let U (k : ℕ) : Set (ℕ → C(ℝ,ℝ)) := {f | (k:ℝ) ≤ f 0 0}
  have mU (k : ℕ) : MeasurableSet (U k) := measurableSet_le measurable_const
    ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply 0))
  have hAnti : Antitone U := by
    intro i j hij f hf
    change (j:ℝ) ≤ f 0 0 at hf
    exact (Nat.cast_le.mpr hij).trans hf
  have hEmpty : (⋂ k, U k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨k,hk⟩ := exists_nat_gt (f 0 0)
    exact hk.not_ge (mem_iInter.mp hf k)
  have hInf : ⨅ k, μ.toMeasure (U k) < ε := by
    rw [← hAnti.measure_iInter (fun k ↦ (mU k).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,
      hEmpty,measure_empty]
    exact hε
  obtain ⟨k,hk⟩ := iInf_lt_iff.mp hInf
  exact ⟨k,hk⟩

private theorem sqrt_rank_window (ρ n M : ℝ) (hρ : 0 ≤ ρ) (hn : 0 ≤ n) (hM : 0 < M) :
    √((ρ*M^(1/3:ℝ)/n)*M) = √(ρ/n)*M^(2/3:ℝ) := by
  have hr : (ρ*M^(1/3:ℝ)/n)*M = (ρ/n)*(M^(2/3:ℝ))^2 := by
    rw [← rpow_mul_natCast hM.le,show (2/3:ℝ)*↑(2:ℕ) = (1/3:ℝ)+1 by norm_num,
      rpow_add hM,rpow_one]
    ring
  rw [hr,Real.sqrt_mul (div_nonneg hρ hn),Real.sqrt_sq (rpow_nonneg hM.le _)]

/-- A wide-window midpoint lower bound forces a stationary ordered hard
Gibbs law to descend at least a small multiple of the classical rank
scale in probability. The multiple can depend on the chosen tail
probability. No rank-uniform spatial mixing hypothesis is needed. -/
theorem eventually_measureReal_kpzHard_rank_ge_neg_scale_lt
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hStationary : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    (hOrdered : ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hGrowth : HardBridgeTopMidpointGrowth) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      μ.toMeasure.real {f | -c*((m:ℝ)+1)^(2/3:ℝ) ≤ f m 0} < p := by
  obtain ⟨c,hc,q,hq,hq₁,hm⟩ := hGrowth
  obtain ⟨n,hn⟩ := exists_nat_gt (2/p^2)
  have hn₀ : (0:ℝ) < (n:ℝ) := (by positivity : 0 ≤ 2/p^2).trans_lt hn
  have hn' : 2 < (n:ℝ)*p^2 := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hn
  let a := min 1 (c/(4*√(n:ℝ)))
  have ha : 0 < a := lt_min one_pos (div_pos hc (by positivity))
  have ha₁ : a ≤ 1 := min_le_left _ _
  let ρ := a^2
  have hρ : 0 < ρ := sq_pos_of_pos ha
  have hCoef : 4*ρ^2 ≤ c*√(ρ/(n:ℝ)) := by
    have ha₂ : 4*a*√(n:ℝ) ≤ c := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*√(n:ℝ))).mp (min_le_right 1 (c/(4*√(n:ℝ))))
      nlinarith only [h]
    have h₁ : 4*a ≤ c/√(n:ℝ) := (le_div_iff₀ (sqrt_pos.mpr hn₀)).mpr ha₂
    have h₂ : a^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (add_nonneg one_pos.le ha.le)]
    have h₃ := mul_le_mul_of_nonneg_right h₁ ha.le
    have h₄ : ρ^2 ≤ a^2 := by
      rw [pow_two]
      exact mul_le_of_le_one_right hρ.le h₂
    rw [Real.sqrt_div hρ.le,show √ρ = a from Real.sqrt_sq ha.le]
    calc
      _ ≤ 4*a^2 := mul_le_mul_of_nonneg_left h₄ (by norm_num)
      _ = 4*a*a := by ring
      _ ≤ c/√(n:ℝ)*a := h₃
      _ = _ := by ring
  let d := q*ENNReal.ofReal (p^2/2)
  have hd : 0 < d := ENNReal.mul_pos hq.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K,hK⟩ := exists_measure_ge_eval_lt μ hd
  have hScale : Tendsto (fun m : ℕ ↦ 2*ρ^2*((m:ℝ)+1)^(2/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity)
  refine ⟨ρ^2,sq_pos_of_pos hρ,?_⟩
  filter_upwards [hm,hScale.eventually_ge_atTop K] with m hm₁ hK₁
  let M : ℝ := (m:ℝ)+1
  let W := M^(2/3:ℝ)
  let b := -ρ^2*W
  let R := ρ*M^(1/3:ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hW : 0 ≤ W := rpow_nonneg hM.le _
  have hR : 0 < R := mul_pos hρ (rpow_pos_of_pos hM _)
  by_contra! hHigh
  have hHigh' : p ≤ μ.toMeasure.real {f | b ≤ f m 0} := by
    simpa only [b,W,M,neg_mul] using hHigh
  obtain ⟨s,t,hs,hst,ht,hGap,hBoth⟩ :=
    exists_kpzRestoredRankHighPair_of_stationary μ hStationary m b hp hHigh' hn' hR
  let L := b-R^2
  have hPins : kpzRestoredRankHighPair m b s t ⊆ {f | L ≤ f m s ∧ L ≤ f m t} := by
    intro f hf
    have hs' : s^2 ≤ R^2 := pow_le_pow_left₀ hs (hst.le.trans ht) 2
    have ht' : t^2 ≤ R^2 := pow_le_pow_left₀ (hs.trans hst.le) ht 2
    exact ⟨by linarith only [hs',hf.1],by linarith only [ht',hf.2]⟩
  have hRestored : μ.toMeasure {f | L+c*√((t-s)*M) ≤ f 0 ((s+t)/2)} < d := by
    have hR₂ : R^2 = ρ^2*W := by
      unfold R W
      rw [mul_pow,← rpow_mul_natCast hM.le]
      norm_num
    have hSqrt : √(ρ/(n:ℝ))*W ≤ √((t-s)*M) := by
      rw [← sqrt_rank_window ρ n M hρ.le hn₀.le hM]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hGap hM.le)
    have hLift : K ≤ L+c*√((t-s)*M) := by
      change K ≤ 2*ρ^2*W at hK₁
      have h := mul_le_mul_of_nonneg_left hSqrt hc.le
      have h' := mul_le_mul_of_nonneg_right hCoef hW
      unfold L b
      rw [hR₂]
      linarith only [hK₁,h, h',show c*(√(ρ/(n:ℝ))*W) = (c*√(ρ/(n:ℝ)))*W by ring]
    refine (measure_mono (t := {f | K ≤ f 0 ((s+t)/2)+((s+t)/2)^2}) ?_).trans_lt ?_
    · intro f hf
      change L+c*√((t-s)*M) ≤ f 0 ((s+t)/2) at hf
      exact (hLift.trans hf).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [measure_kpzRestoredRank_ge_eq_of_stationary μ hStationary 0 K ((s+t)/2)]
      exact hK
  have hMass : ENNReal.ofReal (p^2/2) ≤ μ.toMeasure (kpzRestoredRankHighPair m b s t) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hBoth
  have hMid := measure_kpzHard_top_midpoint_ge_of_two_high_pins μ hOrdered m s t hst L
    (fun hT p hx hy h₀ h₁ ↦ hm₁ hT p hx hy h₀ h₁ L) hGibbs
  have hContr := (mul_le_mul (le_refl q) (hMass.trans (measure_mono hPins)) (by simp) (by simp)).trans hMid
  exact hRestored.not_ge hContr

/-- The only additional input to this coarse rank bound for the actual
stationary KPZ clusters is the indicated midpoint estimate for ordinary
finite hard Brownian bridge redraws. -/
theorem eventually_measureReal_oyLargeDurationRankedCluster_rank_ge_neg_scale_lt
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hGrowth : HardBridgeTopMidpointGrowth) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      μ.toMeasure.real {f | -c*((m:ℝ)+1)^(2/3:ℝ) ≤ f m 0} < p := by
  obtain ⟨hOrdered,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  exact eventually_measureReal_kpzHard_rank_ge_neg_scale_lt μ
    (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ)
    hOrdered hGibbs hGrowth hp

end HalfSpaceKPZ.Polymer
