module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutObservable
public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingWick
import HalfSpaceKPZ.Polymer.OConnellYorOccupationGeometry
import HalfSpaceKPZ.Polymer.OConnellYorRescaledWick

/-! # Occupation representatives of the actual multipath Wiener coefficients -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} {a b : OYParticleConfiguration m}

/-- The strip occupation of a fixed history as a function of its jump-time
coordinates and the queried spacetime point. -/
@[expose] def oyHistoryOccupation (β : ℝ) (L : ℕ) (p : OYJumpHistory a b) (s t : ℝ)
    (u : Fin p.length → ℝ) (z : ℝ × ℝ) : ℝ :=
  β*∑ ji : Fin (p.length+1) × Fin m,
    (oySpatialStrip (oyJumpHistoryStrips a b L p ji.1 ji.2) ×ˢ
      Ioc (oyPathTimes s t u ji.1.castSucc) (oyPathTimes s t u ji.1.succ)).indicator (fun _ ↦ (1:ℝ)) z

theorem measurable_oyHistoryOccupation (β : ℝ) (L : ℕ) (p : OYJumpHistory a b) (s t : ℝ) :
    Measurable (Function.uncurry (oyHistoryOccupation β L p s t)) := by
  refine Measurable.const_mul (Finset.measurable_fun_sum univ fun ji _ ↦ ?_) β
  let A := oySpatialStrip (oyJumpHistoryStrips a b L p ji.1 ji.2)
  let D := (Fin p.length → ℝ) × (ℝ × ℝ)
  let v (u : Fin p.length → ℝ) := oyPathTimes s t u
  have hX : MeasurableSet (Prod.fst ∘ Prod.snd ⁻¹' A : Set D) :=
    (measurableSet_oySpatialStrip _).preimage (measurable_fst.comp measurable_snd)
  have hQ : Measurable (fun w : D ↦ w.2.2) := measurable_snd.comp measurable_snd
  have hLo : Measurable (fun w : D ↦ v w.1 ji.1.castSucc) :=
    (measurable_pi_apply _).comp ((continuous_oyPathTimes s t).measurable.comp measurable_fst)
  have hHi : Measurable (fun w : D ↦ v w.1 ji.1.succ) :=
    (measurable_pi_apply _).comp ((continuous_oyPathTimes s t).measurable.comp measurable_fst)
  let B : Set D := {w | w.2 ∈ A ×ˢ Ioc (v w.1 ji.1.castSucc) (v w.1 ji.1.succ)}
  have hB : MeasurableSet B := hX.inter ((measurableSet_lt hLo hQ).inter (measurableSet_le hQ hHi))
  have he : (fun w : D ↦ (A ×ˢ Ioc (v w.1 ji.1.castSucc) (v w.1 ji.1.succ)).indicator
        (fun _ ↦ (1:ℝ)) w.2) = B.indicator (fun _ ↦ (1:ℝ)) := by
    funext w
    rfl
  exact he.symm ▸ measurable_const.indicator hB

theorem ae_oyHistoryNoiseTest_eq_occupation (β : ℝ) (L : ℕ) (p : OYJumpHistory a b) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {u : Fin p.length → ℝ} (hu : u ∈ oyJumpSimplex p.length s t) :
    ⇑(oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u)) =ᵐ[volume]
      oyHistoryOccupation β L p s t u := by
  let τ := oyPathTimes s t u
  let G (ji : Fin (p.length+1) × Fin m) := oyStripIncrementTest (oyJumpHistoryStrips a b L p ji.1 ji.2)
    (τ ji.1.castSucc) (τ ji.1.succ)
  have hτ := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  have hTime (j : Fin (p.length+2)) : 0 ≤ τ j := hs.trans (hτ.2.1 ▸ hτ.1 (Fin.zero_le _))
  have hD (ji : Fin (p.length+1) × Fin m) :
      oyStripIncrementTest (oyJumpHistoryStrips a b L p ji.1 ji.2) 0 (τ ji.1.succ) -
        oyStripIncrementTest (oyJumpHistoryStrips a b L p ji.1 ji.2) 0 (τ ji.1.castSucc) = G ji :=
    oyStripIncrementTest_sub _ (hTime _) (hτ.1 ji.1.castSucc_le_succ)
  change ⇑((β • ∑ ji : Fin (p.length+1) × Fin m,
    (oyStripIncrementTest (oyJumpHistoryStrips a b L p ji.1 ji.2) 0 (τ ji.1.succ) -
      oyStripIncrementTest (oyJumpHistoryStrips a b L p ji.1 ji.2) 0 (τ ji.1.castSucc))) : NoiseTests) =ᵐ[volume] _
  simp_rw [hD]
  have hEach (ji : Fin (p.length+1) × Fin m) : ⇑(G ji) =ᵐ[volume]
      (oySpatialStrip (oyJumpHistoryStrips a b L p ji.1 ji.2) ×ˢ
        Ioc (τ ji.1.castSucc) (τ ji.1.succ)).indicator (fun _ ↦ (1:ℝ)) :=
    coeFn_oyStripIncrementTest _ _ _
  filter_upwards [Lp.coeFn_smul β (∑ ji, G ji),Lp.coeFn_fun_finsetSum univ G,ae_all_iff.mpr hEach]
    with z hScale hSum hEach
  rw [hScale,Pi.smul_apply,smul_eq_mul,hSum]
  unfold oyHistoryOccupation
  congr 1
  exact sum_congr rfl fun i _ ↦ hEach i

/-- The strip coverage of a single configuration. At the levels in a
bounded strict configuration this is zero or one. -/
@[expose] def oyConfigurationStripOccupation (L : ℕ) (c : OYParticleConfiguration m) (x : ℝ) : ℝ :=
  ∑ i : Fin m, if x ∈ oySpatialStrip (L-c.level i) then 1 else 0

/-- Away from jump times, the queried strip depends only on the
configuration seen at the query time. -/
theorem oyHistoryOccupation_eq_stripOccupation (β : ℝ) (L : ℕ) (p : OYJumpHistory a b)
    {s t : ℝ} (hst : s < t) {u : Fin p.length → ℝ} (hu : u ∈ oyJumpSimplex p.length s t)
    (z : ℝ × ℝ) (hq : z.2 ∈ Ioo s t) (hNo : ∀ j, oyPathTimes s t u j ≠ z.2) :
    oyHistoryOccupation β L p s t u z = β*oyConfigurationStripOccupation L (p.configurationAt u z.2) z.1 := by
  obtain ⟨j,hj⟩ := exists_oyHoldingInterval hq hNo
  have hCount := (oyLeftJumpCount_of_line hst hu hj).1
  have hConfig : p.configurationAt u z.2 = p.states j := by
    unfold OYJumpHistory.configurationAt
    exact congrArg p.states (Fin.ext hCount)
  have hRow (l : Fin (p.length+1)) (i : Fin m)
      (h : z ∈ oySpatialStrip (oyJumpHistoryStrips a b L p l i) ×ˢ
        Ioc (oyPathTimes s t u l.castSucc) (oyPathTimes s t u l.succ)) : l = j := by
    have hOpen : z.2 ∈ Ioo (oyPathTimes s t u l.castSucc) (oyPathTimes s t u l.succ) :=
      ⟨h.2.1,h.2.2.lt_of_ne (Ne.symm (hNo l.succ))⟩
    exact Fin.ext ((oyLeftJumpCount_of_line hst hu hOpen).1.symm.trans hCount)
  rw [oyHistoryOccupation,Fintype.sum_prod_type,Finset.sum_eq_single j,hConfig,oyConfigurationStripOccupation]
  · congr 1
    apply sum_congr rfl
    intro i _
    simp [oyJumpHistoryStrips,indicator_apply,Set.mem_prod,hj.1,hj.2.le]
  · intro l _ hl
    apply sum_eq_zero
    intro i _
    exact indicator_of_notMem (fun h ↦ hl (hRow l i h)) _
  · simp


/-- Evaluation of an integrated ordered Wick tensor through any measurable
representative of its underlying noise test. -/
theorem ae_integral_orderedWickTest_eq_occupation {k n : ℕ}
    (ν : Measure (Fin k → ℝ)) [SigmaFinite ν] (P : (Fin k → ℝ) → NoiseTests)
    (I : (Fin k → ℝ) → (ℝ × ℝ) → ℝ) (cP : Continuous P)
    (hm : Measurable (Function.uncurry I))
    (hPI : ∀ᵐ u ∂ν, ⇑(P u) =ᵐ[(volume : Measure (ℝ × ℝ))] I u)
    (hW : Integrable (fun u ↦ whiteNoiseWickExpL2 (P u)) ν) :
    ⇑((∫ u, orderedWickTest (P u) n ∂ν) : OrderedWienerTests n).val =ᵐ[volume] fun z ↦
      ∫ u, (orderedSimplex n).indicator (fun z' ↦ ∏ j, I u (z' j)) z ∂ν := by
  let A (u : Fin k → ℝ) := orderedWickTest (P u) n
  let F (u : Fin k → ℝ) := (A u).val
  let X (w : (Fin k → ℝ) × (Fin n → ℝ × ℝ)) := (orderedSimplex n).indicator
    (fun z ↦ ∏ j, I w.1 (z j)) w.2
  have hA : Integrable A ν := by
    refine ((orderedWienerCoefficient n).integrable_comp hW).congr ?_
    exact ae_of_all _ fun u ↦ orderedWienerCoefficient_whiteNoiseWickExpL2 n (P u)
  have hF : Integrable F ν := (OrderedWienerTests n).subtypeL.integrable_comp hA
  have hX : Measurable X := measurable_orderedOccupationProduct n hm
  have he : ∀ᵐ u ∂ν, ⇑(F u) =ᵐ[volume] fun z ↦ X (u,z) := by
    filter_upwards [hPI] with u hu
    refine (coeFn_orderedWickTest (P u) n).trans ?_
    have hPI := Measure.ae_eq_pi (μ := fun _ : Fin n ↦ (volume : Measure (ℝ × ℝ))) (fun _ ↦ hu)
    filter_upwards [hPI] with z hz
    by_cases hzO : z ∈ orderedSimplex n
    · simp only [X,indicator_of_mem hzO]
      exact prod_congr rfl fun j _ ↦ congrFun hz j
    · simp [X,hzO]
  have cA : Continuous A := by
    have hEq : A = fun u ↦ orderedWienerCoefficient n (whiteNoiseWickExpL2 (P u)) :=
      funext fun _ ↦ (orderedWienerCoefficient_whiteNoiseWickExpL2 n _).symm
    rw [hEq]
    exact (orderedWienerCoefficient n).continuous.comp (continuous_whiteNoiseWickExpL2.comp cP)
  have cF : Continuous F := (OrderedWienerTests n).subtypeL.continuous.comp cA
  obtain ⟨G,hG,hGF⟩ := exists_measurable_version_of_stronglyMeasurable_L2 cF.stronglyMeasurable
  have hEq : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ × ℝ)), ∀ᵐ u ∂ν, G (u,z) = X (u,z) := by
    apply (Measure.ae_ae_comm (p := fun u z ↦ G (u,z) = X (u,z)) (measurableSet_eq_fun hG hX)).mp
    exact he.mono fun u hu ↦ (hGF u).trans hu
  change ⇑((OrderedWienerTests n).subtypeL (∫ u, A u ∂ν)) =ᵐ[(volume : Measure (Fin n → ℝ × ℝ))] _
  rw [← (OrderedWienerTests n).subtypeL.integral_comp_comm hA]
  exact (coeFn_integral_L2_eq_integral_pointwise hG hGF hF).trans
    (hEq.mono fun z hz ↦ integral_congr_ae hz)


private theorem ae_oyPathTimes_ne_on_simplex (k : ℕ) {s v t : ℝ} (hsv : s < v) (hvt : v < t) :
    ∀ᵐ u ∂(volume : Measure (Fin k → ℝ)).restrict (oyJumpSimplex k s t), ∀ j, oyPathTimes s t u j ≠ v := by
  apply ae_restrict_of_ae
  apply ae_all_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [oyPathTimes,hsv.ne]
  · refine Fin.lastCases ?_ (fun l ↦ ?_) i
    · rw [Fin.succ_last]
      simp [oyPathTimes,hvt.ne']
    · simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc]
      exact Measure.ae_eval_ne (fun _ : Fin k ↦ (volume : Measure ℝ)) l v

/-- The normalized product of strip occupations of a fixed spacetime tuple
is the corresponding product observable of the exact Poisson bridge. -/
theorem normalizedHistoryOccupation_eq_poissonBridge {r : ℕ}
    (β : ℝ) (L : ℕ) (hL : ∀ i, b.level i ≤ L) {t : ℝ} (ht : 0 < t)
    {rate : ℝ≥0} (hR : 0 < rate) (z : Fin (r+1) → ℝ × ℝ)
    (hzOrder : Monotone (fun j ↦ (z j).2)) (hzInt : ∀ j, (z j).2 ∈ Ioo 0 t) :
    (oyNonintersectingClockVolume a b L 0 t)⁻¹ * ∑ p : OYJumpHistory a b,
      (∫ u in oyJumpSimplex p.length 0 t, ∏ j, oyHistoryOccupation β L p 0 t u (z j)) =
        ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
          (∏ j, β*oyConfigurationStripOccupation L (c j).val (z j).1) *
            oyPoissonNonintersectingBridgeCylinderMass rate (fun j ↦ (z j).2) t a b (fun j ↦ (c j).val) := by
  let w (j : Fin (r+1)) (c : OYParticleConfiguration m) := β*oyConfigurationStripOccupation L c (z j).1
  let q (j : Fin (r+1)) := (z j).2
  have hq : Monotone q := hzOrder
  have hEach (p : OYJumpHistory a b) :
      (∫ u in oyJumpSimplex p.length 0 t, ∏ j, oyHistoryOccupation β L p 0 t u (z j)) =
      ∫ u in oyJumpSimplex p.length 0 t, ∏ j, w j (p.configurationAt u (q j)) := by
    apply integral_congr_ae
    have hNo : ∀ᵐ u ∂(volume : Measure (Fin p.length → ℝ)).restrict (oyJumpSimplex p.length 0 t),
        ∀ j : Fin (r+1), ∀ i, oyPathTimes 0 t u i ≠ q j :=
      ae_all_iff.mpr fun j ↦ ae_oyPathTimes_ne_on_simplex p.length (hzInt j).1 (hzInt j).2
    filter_upwards [ae_restrict_mem (isOpen_oyJumpSimplex p.length 0 t).measurableSet,hNo] with u hu hNo
    exact prod_congr rfl (fun j _ ↦ oyHistoryOccupation_eq_stripOccupation β L p ht hu
      (z j) (hzInt j) (hNo j))
  simp_rw [hEach]
  rw [mul_comm,← div_eq_mul_inv]
  exact oyHistoryClock_observables_eq_poissonBridge hR a b hL q hq (hzInt 0).1.le
    (hzInt (Fin.last r)).2.le w

end HalfSpaceKPZ.Polymer
