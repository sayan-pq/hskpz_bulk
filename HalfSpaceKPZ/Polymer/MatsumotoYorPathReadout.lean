module

public import HalfSpaceKPZ.Polymer.MatsumotoYorUniformCostLimit
public import HalfSpaceKPZ.Polymer.MatsumotoYorLikelihood
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Countable observations of the stopped Brownian path and its grids -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Rational observations recover every stopped path by continuity. The
two additional components are the terminal mass and terminal driver. -/
abbrev MatsumotoYorPathReadout := (ℚ → ℝ) × (ℝ × ℝ)

@[expose] def matsumotoYorPathReadout (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : MatsumotoYorPathReadout :=
  ((fun s : ℚ ↦ p (s:ℝ).toNNReal),matsumotoYorPrimitive p T,p T)

theorem measurable_matsumotoYorPathReadout (T : ℝ≥0) : Measurable (matsumotoYorPathReadout T) :=
  (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _).prodMk
    ((measurable_matsumotoYorPrimitive T).prodMk (ContinuousMap.measurable_eval T))

theorem measurableEmbedding_matsumotoYorPathReadout (T : ℝ≥0) :
    MeasurableEmbedding (matsumotoYorPathReadout T) := by
  let : StandardBorelSpace C(ℝ≥0,ℝ) := inferInstance
  refine (measurable_matsumotoYorPathReadout T).measurableEmbedding ?_
  intro p q he
  have hd₀ : Function.Surjective (Real.toNNReal : ℝ → ℝ≥0) :=
    fun t ↦ ⟨(t:ℝ),Real.toNNReal_coe⟩
  have hd := hd₀.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have hEq : (p : ℝ≥0 → ℝ) = q := hd.equalizer p.continuous q.continuous
    (congrArg Prod.fst he)
  exact ContinuousMap.coe_injective hEq

/-- Grid readout via a left endpoint approaching each observation,
together with the exact mass and driver at the right endpoint. -/
@[expose] def matsumotoYorUniformReadout (T : ℝ≥0) (n : ℕ) (z : Fin (n+1) → ℝ) :
    MatsumotoYorPathReadout :=
  let y := matsumotoYorMidpointExtend z
  ((fun s : ℚ ↦ y (bridgeLeftGridIndex T n (min (s:ℝ).toNNReal T)).val),
    matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n) y (n+1),
    y (n+1))

theorem measurable_matsumotoYorUniformReadout (T : ℝ≥0) (n : ℕ) :
    Measurable (matsumotoYorUniformReadout T n) := by
  have h (i : ℕ) : Measurable (fun z : Fin (n+1) → ℝ ↦ matsumotoYorMidpointExtend z i) := by
    unfold matsumotoYorMidpointExtend
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  exact (Measurable.of_eval fun _ ↦ h _).prodMk
    ((continuous_matsumotoYorMidpointMass_vector _ _).measurable.prodMk (h _))

private theorem tendsto_matsumotoYorUniformGrid_round {T : ℝ≥0} (hT : 0 < T) (s : ℝ≥0) :
    Tendsto (fun n ↦ matsumotoYorUniformGrid T n (bridgeLeftGridIndex T n (min s T)).val)
      atTop (𝓝 (min s T)) := by
  simp_rw [matsumotoYorUniformGrid_round_eq]
  exact tendsto_bridgeLeftGrid_round hT (min_le_right _ _)

private theorem tendsto_matsumotoYorUniformValue_round {T : ℝ≥0} (hT : 0 < T) (s : ℝ≥0)
    (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) :
    Tendsto (fun n ↦ matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)
      (bridgeLeftGridIndex T n (min s T)).val) atTop (𝓝 (p (min s T))) := by
  have hEq (n : ℕ) :
      matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)
        (bridgeLeftGridIndex T n (min s T)).val =
        p (matsumotoYorUniformGrid T n (bridgeLeftGridIndex T n (min s T)).val) :=
    matsumotoYorMidpointExtend_uniformValues h₀ T n (bridgeLeftGridIndex T n (min s T)).isLt.le
  simpa only [Function.comp_def, hEq] using
    (p.continuous.tendsto _).comp (tendsto_matsumotoYorUniformGrid_round hT s)

private theorem tendsto_matsumotoYorUniformMass_round {T : ℝ≥0} (hT : 0 < T) (s : ℝ≥0)
    (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) :
    Tendsto (fun n ↦ matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n)
      (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p))
      (bridgeLeftGridIndex T n (min s T)).val) atTop (𝓝 (matsumotoYorPrimitive p (min s T))) := by
  let i (n : ℕ) := (bridgeLeftGridIndex T n (min s T)).val
  let a (n : ℕ) := matsumotoYorUniformGrid T n (i n)
  let d (n : ℕ) := matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n)
    (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)) (i n)
  have ca : Tendsto (fun n ↦ matsumotoYorPrimitive p (a n)) atTop
      (𝓝 (matsumotoYorPrimitive p (min s T))) :=
    ((continuous_matsumotoYorPrimitive p).comp continuous_subtypeVal).tendsto _
      |>.comp (tendsto_matsumotoYorUniformGrid_round hT s)
  have cd : Tendsto (fun n ↦ d n-matsumotoYorPrimitive p (a n)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let η := ε/(2*((T:ℝ)+1))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp (matsumotoYor_uniformMass_eventually_close T p h₀ hη)
    refine ⟨N,fun n hn ↦ ?_⟩
    have hA := hN n hn (i n) (bridgeLeftGridIndex T n (min s T)).isLt.le
    rw [Real.dist_eq,sub_zero]
    refine hA.trans_lt ?_
    unfold η
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*((T:ℝ)+1))).mpr
    nlinarith only [T.coe_nonneg,hε,mul_nonneg hε.le T.coe_nonneg]
  have h := cd.add ca
  simpa only [sub_add_cancel,zero_add] using h

theorem matsumotoYorPrimitive_stop_end (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    matsumotoYorPrimitive (matsumotoYorStop T p) T = matsumotoYorPrimitive p T := by
  unfold matsumotoYorPrimitive
  apply intervalIntegral.integral_congr
  intro t ht
  change exp (2*p (min t.toNNReal T)) = exp (2*p t.toNNReal)
  have ht' : t ≤ (T:ℝ) := ((uIcc_of_le T.coe_nonneg ▸ ht) : t ∈ Icc (0:ℝ) (T:ℝ)).2
  rw [min_eq_left (by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht')]

/-- Ordinary Brownian grid observations converge in the countable
product topology to the stopped path and its terminal data. -/
theorem tendsto_matsumotoYorUniformReadout {T : ℝ≥0} (hT : 0 < T) (p : C(ℝ≥0,ℝ))
    (h₀ : p 0 = 0) :
    Tendsto (fun n ↦ matsumotoYorUniformReadout T n (matsumotoYorUniformValues T n p))
      atTop (𝓝 (matsumotoYorPathReadout T (matsumotoYorStop T p))) := by
  have hPi : Tendsto (fun n ↦ (matsumotoYorUniformReadout T n (matsumotoYorUniformValues T n p)).1)
      atTop (𝓝 (matsumotoYorPathReadout T (matsumotoYorStop T p)).1) :=
    tendsto_pi_nhds.mpr fun s ↦ tendsto_matsumotoYorUniformValue_round hT (s:ℝ).toNNReal p h₀
  refine hPi.prodMk_nhds ?_
  have hEnd : (matsumotoYorStop T p) T = p T := by
    change p (min T T) = p T
    rw [min_self]
  change Tendsto (fun n : ℕ ↦ (matsumotoYorUniformReadout T n (matsumotoYorUniformValues T n p)).2)
    atTop (𝓝 (matsumotoYorPrimitive (matsumotoYorStop T p) T,(matsumotoYorStop T p) T))
  rw [matsumotoYorPrimitive_stop_end T p,hEnd]
  refine (tendsto_matsumotoYor_uniformMass_end T p h₀).prodMk_nhds ?_
  have hA (n : ℕ) : matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p) (n+1) = p T := by
    rw [matsumotoYorMidpointExtend_uniformValues h₀ T n le_rfl,matsumotoYorUniformGrid_end]
  simpa only [hA,matsumotoYorPathReadout,matsumotoYorStop,ContinuousMap.comp_apply,min_self] using
    (tendsto_const_nhds (x := p T))

/-- The shifted grids converge to the full stopped Matsumoto–Yor path
and its terminal data. -/
theorem tendsto_matsumotoYorUniformReadout_shift {T : ℝ≥0} (hT : 0 < T) (c : ℝ) (hc : 0 ≤ c)
    (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) :
    Tendsto (fun n ↦ matsumotoYorUniformReadout T n
      (matsumotoYorMidpointVectorShift (fun _ ↦ matsumotoYorUniformMesh T n) c (matsumotoYorUniformValues T n p)))
      atTop (𝓝 (matsumotoYorPathReadout T (matsumotoYorStop T (matsumotoYorShift c hc p)))) := by
  let d (n : ℕ) := fun _ : ℕ ↦ matsumotoYorUniformMesh T n
  let z (n : ℕ) := matsumotoYorUniformValues T n p
  let F (n : ℕ) := matsumotoYorMidpointVectorShift (d n) c (z n)
  let A (n i : ℕ) := matsumotoYorMidpointMass (d n) (matsumotoYorMidpointExtend (z n)) i
  have hD (n : ℕ) : 0 ≤ matsumotoYorUniformMesh T n := div_nonneg T.coe_nonneg (by positivity)
  have hA (n i : ℕ) : 0 < 1+c*A n i :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (matsumotoYorMidpointMass_nonneg _ _ (fun _ ↦ hD n) i))
  have hAp (s : ℝ≥0) : 0 < 1+c*matsumotoYorPrimitive p s :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (matsumotoYorPrimitive_nonneg p s.coe_nonneg))
  have hPoint (n i : ℕ) (hi : i ≤ n+1) :
      matsumotoYorMidpointExtend (F n) i = matsumotoYorMidpointExtend (z n) i - log (1+c*A n i) :=
    matsumotoYorMidpointExtend_vectorShift (d n) c (z n) hi
  have hEnd (n : ℕ) : matsumotoYorMidpointExtend (z n) (n+1) = p T := by
    unfold z
    rw [matsumotoYorMidpointExtend_uniformValues h₀ T n le_rfl,matsumotoYorUniformGrid_end]
  have cA : Tendsto (fun n ↦ A n (n+1)) atTop (𝓝 (matsumotoYorPrimitive p T)) :=
    tendsto_matsumotoYor_uniformMass_end T p h₀
  have cY : Tendsto (fun n ↦ matsumotoYorMidpointExtend (F n) (n+1)) atTop
      (𝓝 (matsumotoYorShift c hc p T)) := by
    simp_rw [hPoint _ _ le_rfl,hEnd]
    exact tendsto_const_nhds.sub (((cA.const_mul c).const_add 1).log (hAp T).ne')
  have cB : Tendsto (fun n ↦ matsumotoYorMidpointMass (d n) (matsumotoYorMidpointExtend (F n)) (n+1)) atTop
      (𝓝 (matsumotoYorPrimitive (matsumotoYorShift c hc p) T)) := by
    have hShift (n : ℕ) : matsumotoYorMidpointMass (d n) (matsumotoYorMidpointExtend (F n)) (n+1) =
        A n (n+1)/(1+c*A n (n+1)) :=
      matsumotoYorMidpointMass_vectorShift (d n) c (z n) le_rfl (fun i _ ↦ hA n i)
    simp_rw [hShift,matsumotoYorPrimitive_shift c hc p T.coe_nonneg]
    exact cA.div ((cA.const_mul c).const_add 1) (hAp T).ne'
  have cPi : Tendsto (fun n ↦ (matsumotoYorUniformReadout T n (F n)).1) atTop
      (𝓝 (matsumotoYorPathReadout T (matsumotoYorStop T (matsumotoYorShift c hc p))).1) := by
    apply tendsto_pi_nhds.mpr
    intro s
    let k (n : ℕ) := (bridgeLeftGridIndex T n (min (s:ℝ).toNNReal T)).val
    have hk (n : ℕ) : k n ≤ n+1 := (bridgeLeftGridIndex T n (min (s:ℝ).toNNReal T)).isLt.le
    have c₁ : Tendsto (fun n ↦ matsumotoYorMidpointExtend (z n) (k n)) atTop
        (𝓝 (p (min (s:ℝ).toNNReal T))) := tendsto_matsumotoYorUniformValue_round hT _ p h₀
    have c₂ : Tendsto (fun n ↦ A n (k n)) atTop (𝓝 (matsumotoYorPrimitive p (min (s:ℝ).toNNReal T))) :=
      tendsto_matsumotoYorUniformMass_round hT _ p h₀
    change Tendsto (fun n ↦ matsumotoYorMidpointExtend (F n) (k n)) atTop _
    simp_rw [hPoint _ _ (hk _)]
    exact c₁.sub (((c₂.const_mul c).const_add 1).log (hAp (min (s:ℝ).toNNReal T)).ne')
  refine cPi.prodMk_nhds ?_
  have hStop : (matsumotoYorStop T (matsumotoYorShift c hc p)) T = matsumotoYorShift c hc p T := by
    change (matsumotoYorShift c hc p) (min T T) = _
    rw [min_self]
  change Tendsto (fun n : ℕ ↦ (matsumotoYorUniformReadout T n (F n)).2) atTop
    (𝓝 (matsumotoYorPrimitive (matsumotoYorStop T (matsumotoYorShift c hc p)) T,
      (matsumotoYorStop T (matsumotoYorShift c hc p)) T))
  rw [matsumotoYorPrimitive_stop_end T,hStop]
  exact cB.prodMk_nhds cY

end HalfSpaceKPZ.Polymer
