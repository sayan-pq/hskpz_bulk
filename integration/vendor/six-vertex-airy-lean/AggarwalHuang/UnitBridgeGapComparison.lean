import AggarwalHuang.GaussianMeshConvexGap
import AggarwalHuang.BridgeHeightComparison

/-!
# Continuum gap comparison for normalized ordered bridges
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

def pathFloor (f : Option UnitPath) (t : UnitTime) : EReal :=
  (f.map (fun g => (g t : EReal))).getD ⊥

private theorem continuous_pathFloor (f : Option UnitPath) : Continuous (pathFloor f) := by
  cases f with
  | none => exact continuous_const
  | some g => exact continuous_coe_real_ereal.comp g.continuous

private theorem unitBridgeAvoidanceEvent_iff_ordered {n : ℕ} (f : Option UnitPath)
    (z : Block n) :
    z ∈ unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤) ↔
      z ∈ freeBlockOrdered n ∧ ∀ g ∈ f, ∀ t, g t < z (Fin.last n) t := by
  constructor
  · intro h
    refine ⟨mem_freeBlockOrdered.mpr fun i t => (h t).1 _ _ (Fin.castSucc_lt_succ (i := i)), ?_⟩
    intro g hg t
    cases f with
    | none => simp at hg
    | some g₀ =>
      have he : g₀ = g := by simpa using hg
      subst g
      exact EReal.coe_lt_coe_iff.mp ((h t).2 (Fin.last n)).1
  · rintro ⟨hOrd,hFloor⟩ t
    have h : StrictAnti (fun i => z i t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun i => mem_freeBlockOrdered.mp hOrd i t
    refine ⟨fun _ _ hij => h hij,fun i => ⟨?_,EReal.coe_lt_top _⟩⟩
    cases f with
    | none => exact EReal.bot_lt_coe _
    | some g =>
      change (g t : EReal) < (z i t : EReal)
      exact EReal.coe_lt_coe_iff.mpr ((hFloor g (by simp) t).trans_le (h.antitone (Fin.le_last i)))

private theorem affineUnitBridgeMeasure_one (x y : ℝ) :
    affineUnitBridgeMeasure 1 x y = brownianUnitBridgeFromTo x y := by
  unfold affineUnitBridgeMeasure brownianUnitBridgeFromTo
  congr 1
  funext p
  simp [add_comm]

private theorem independentUnitBridges_bottom_not_touch {n : ℕ} {x y : Fin (n+1) → ℝ}
    (f : Option UnitPath)
    (ha : ∀ g ∈ f, g unitTimeZero < x (Fin.last n))
    (hb : ∀ g ∈ f, g unitTimeOne < y (Fin.last n)) :
    ∀ᵐ z ∂independentUnitBridges x y, ∀ g ∈ f, z (Fin.last n) ∉ touchesAbove g := by
  cases f with
  | none => exact ae_of_all _ fun z => by simp
  | some g =>
    have hNT : ∀ᵐ z ∂independentUnitBridges x y, z (Fin.last n) ∉ touchesAbove g := by
      apply ae_iff.mpr
      simp only [not_not]
      have hEval : Measurable (Function.eval (Fin.last n) : Block n → UnitPath) := measurable_pi_apply _
      change (independentUnitBridges x y) ((fun z : Block n => z (Fin.last n)) ⁻¹' touchesAbove g) = 0
      rw [← Measure.map_apply hEval (measurableSet_touchesAbove g),
        independentUnitBridges,
        (measurePreserving_eval (fun i => brownianUnitBridgeFromTo (x i) (y i)) (Fin.last n)).map_eq,
        ← affineUnitBridgeMeasure_one]
      exact affineUnitBridgeMeasure_touchesAbove zero_lt_one _ _ g (ha g (by simp)) (hb g (by simp))
    filter_upwards [hNT] with z hz v hv
    have he : g = v := by simpa using hv
    simpa only [← he] using hz

private theorem uniformBlockAllowed_eq_dyadic {n : ℕ} (j : ℕ) (f : Option UnitPath) :
    uniformBlockAllowed (m := n) (2^j) f = blockMeshAllowed dyadicEnumeratedTime (2^j) f := by
  obtain ⟨F,hSurj,hF⟩ := exists_uniformMeshTime_reindex j
  ext Z
  constructor
  · intro h r hr
    simpa only [hF ⟨r,Nat.lt_succ_of_le hr⟩] using h (F ⟨r,Nat.lt_succ_of_le hr⟩)
  · intro h r
    obtain ⟨q,rfl⟩ := hSurj r
    simpa only [hF q] using h q.val (Nat.le_of_lt_succ q.isLt)

theorem bridgeUniformCond_tendsto {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (f : Option UnitPath)
    (ha : ∀ g ∈ f, g unitTimeZero < x (Fin.last n))
    (hb : ∀ g ∈ f, g unitTimeOne < y (Fin.last n))
    (hP : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤))) :
    ∃ hAP : ∀ j, 0 < independentUnitBridges x y (uniformBlockAllowed (m := n) (2^(j+1)) f),
      Tendsto (fun j => (⟨(independentUnitBridges x y)[|uniformBlockAllowed (2^(j+1)) f],
        cond_isProbabilityMeasure (hAP j).ne'⟩ : ProbabilityMeasure (Block n))) atTop
        (nhds (X := ProbabilityMeasure (Block n)) ⟨(independentUnitBridges x y)[|unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤)],
          cond_isProbabilityMeasure hP.ne'⟩) := by
  let μ := independentUnitBridges x y
  let A := unitBridgeAvoidanceEvent (n := n+1) (pathFloor f) (fun _ => ⊤)
  let B (j : ℕ) := uniformBlockAllowed (m := n) (2^(j+1)) f
  have hSub (j : ℕ) : A ⊆ B j := by
    intro z hz r
    obtain ⟨hO,hF⟩ := (unitBridgeAvoidanceEvent_iff_ordered f z).mp hz
    exact ⟨fun i => (mem_freeBlockOrdered.mp hO i _).le,fun g hg => (hF g hg _).le⟩
  have hPos (j : ℕ) : 0 < μ (B j) := hP.trans_le (measure_mono (hSub j))
  refine ⟨hPos,?_⟩
  have hEq (j : ℕ) : B j = blockMeshAllowed dyadicEnumeratedTime (2^(j+1)) f :=
    uniformBlockAllowed_eq_dyadic (j+1) f
  have hA : ∀ j, MeasurableSet (B j) := fun j =>
    hEq j ▸ (isClosed_blockMeshAllowed dyadicEnumeratedTime (2^(j+1)) f).measurableSet
  have hAnti : Antitone B := by
    intro i j hij
    rw [hEq,hEq]
    exact blockMeshAllowed_antitone dyadicEnumeratedTime f
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hij))
  have hInter : (⋂ j, B j) = ⋂ j, blockMeshAllowed dyadicEnumeratedTime j f := by
    ext z
    simp only [mem_iInter]
    constructor
    · intro hz j
      obtain ⟨r,hr⟩ := (tendsto_nat_two_pow.eventually_ge_atTop j).exists
      have h : j ≤ 2^(r+1) := hr.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
      have hm : z ∈ blockMeshAllowed dyadicEnumeratedTime (2^(r+1)) f := by
        rw [← hEq r]
        exact hz r
      exact blockMeshAllowed_antitone dyadicEnumeratedTime f h hm
    · intro h j
      rw [hEq j]
      exact h (2^(j+1))
  have hAE : (⋂ j, B j) =ᵐ[μ] A := by
    filter_upwards [ae_freeBlockOrdered_or_crossing hx hy, independentUnitBridges_bottom_not_touch f ha hb]
      with z hzOrd hzFloor
    constructor
    · intro hz
      have h := (mem_iInter_blockMeshAllowed_iff denseRange_dyadicEnumeratedTime).mp (hInter ▸ hz)
      apply (unitBridgeAvoidanceEvent_iff_ordered f z).mpr
      refine ⟨?_,?_⟩
      · rcases hzOrd with hO | ⟨i,t,ht⟩
        · exact hO
        · exact (not_lt_of_ge (h.1 i t) ht).elim
      · intro g hg t
        refine lt_of_le_of_ne (h.2 g hg t) fun he => hzFloor g hg ?_
        exact ⟨h.2 g hg,t,he.symm⟩
    · exact fun hz => mem_iInter.mpr (fun j => hSub j hz)
  exact tendsto_cond_of_antitone_ae hA hAnti hPos hP hAE

theorem measurable_meshWithEndpoints {k n : ℕ} (x y : Fin (n+1) → ℝ) :
    Measurable (meshWithEndpoints (m := k) x y) := by
  apply measurable_pi_lambda
  intro r
  cases r using Fin.lastCases with
  | last => simpa only [meshWithEndpoints_last] using measurable_const (a := y)
  | cast r =>
    cases r using Fin.cases with
    | zero =>
      simpa only [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero,endpointGap]
        using measurable_const (a := x)
    | succ j => simpa only [meshWithEndpoints_interior] using measurable_pi_apply j

set_option maxHeartbeats 600000 in
theorem uniformBlockAllowed_law_unit {n k : ℕ} {x y : Fin (n+1) → ℝ}
    (hk : 0 < k) (hx : StrictAnti x) (hy : StrictAnti y) (f : Option UnitPath)
    (hFloor : ∀ g ∈ f, g unitTimeZero ≤ x (Fin.last n) ∧ g unitTimeOne ≤ y (Fin.last n)) :
    let l (j : Fin k) := f.map (fun g => g (heatMeshTime (k+1) j.succ.castSucc))
    ((independentUnitBridges x y)[|uniformBlockAllowed (k+1) f]).map (uniformBlockObservation (k+1)) =
      (oneWallBridgeMeshLaw x y l).map (meshWithEndpoints x y) := by
  dsimp only
  let μ := independentUnitBridges x y
  let A := uniformBlockAllowed (m := n) (k+1) f
  let l (j : Fin k) := f.map (fun g => g (heatMeshTime (k+1) j.succ.castSucc))
  let B := gaussianMeshRegion (n := n) l
  let P := uniformBlockObservation (m := n) (k+1)
  let F := meshWithEndpoints (m := k) x y
  let O := independentBridgeMeshPositions (n := n+1) k
  have hO : Measurable O := measurable_independentBridgeMeshPositions k
  have hB : MeasurableSet B := (isOpen_gaussianMeshRegion l).measurableSet
  have hF : Measurable F := measurable_meshWithEndpoints x y
  have hEnd : P =ᵐ[μ] F ∘ O := by
    filter_upwards [independentUnitBridges_endpoints_ae x y] with z hz
    funext r
    cases r using Fin.lastCases with
    | last =>
      change (fun i => z i (heatMeshTime (k+1) (Fin.last (k+1)))) = _
      rw [heatMeshTime_last_public (by omega)]
      simpa only [F,Function.comp_apply,meshWithEndpoints_last] using hz.2
    | cast r =>
      cases r using Fin.cases with
      | zero =>
        rw [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl]
        change (fun i => z i (heatMeshTime (k+1) 0)) = _
        rw [heatMeshTime_zero_public]
        simpa only [F,Function.comp_apply,meshWithEndpoints_zero] using hz.1
      | succ r =>
        dsimp only [F,Function.comp_apply]
        rw [meshWithEndpoints_interior]
        rfl
  have hStrict := ae_of_ae_map (μ := μ) hO.aemeasurable (uniformMeshStrict_of_independent hk x y l)
  have hAB : A =ᵐ[μ] O ⁻¹' B := by
    filter_upwards [hEnd,hStrict] with z hz hsz
    change (∀ r : Fin (k+2), (∀ i : Fin n, P z r i.succ ≤ P z r i.castSucc) ∧
      (∀ g ∈ f, g (heatMeshTime (k+1) r) ≤ P z r (Fin.last n))) ↔
      (∀ j : Fin k, O z j ∈ lowerMidpointRegion (l j))
    rw [hz]
    constructor
    · intro h j
      have hj := h j.succ.castSucc
      simp only [F,Function.comp_apply,meshWithEndpoints_interior] at hj
      have hAnti : StrictAnti (O z j) := Fin.strictAnti_iff_succ_lt.mpr
        (fun i => lt_of_le_of_ne (hj.1 i) ((hsz j).1 i).symm)
      refine ⟨hAnti,?_⟩
      intro a ha i
      have hBot : a < O z j (Fin.last n) := by
        apply lt_of_le_of_ne _ ((hsz j).2 a ha).symm
        cases f with
        | none => simp [l] at ha
        | some g =>
          have he : g (heatMeshTime (k+1) j.succ.castSucc) = a := by simpa [l] using ha
          rw [← he]
          exact hj.2 g (by simp)
      exact hBot.trans_le (hAnti.antitone (Fin.le_last i))
    · intro h r
      cases r using Fin.lastCases with
      | last =>
        simp only [F,Function.comp_apply,meshWithEndpoints_last,heatMeshTime_last_public (show 0 < k+1 by omega)]
        exact ⟨fun i => (hy (Fin.castSucc_lt_succ (i := i))).le,fun g hg => (hFloor g hg).2⟩
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          simp only [F,Function.comp_apply,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,
            meshWithEndpoints_zero,heatMeshTime_zero_public]
          exact ⟨fun i => (hx (Fin.castSucc_lt_succ (i := i))).le,fun g hg => (hFloor g hg).1⟩
        | succ j =>
          simp only [F,Function.comp_apply,meshWithEndpoints_interior]
          refine ⟨fun i => ((h j).1 (Fin.castSucc_lt_succ (i := i))).le,fun g hg => ?_⟩
          have hm : g (heatMeshTime (k+1) j.succ.castSucc) ∈ l j := by
            cases f with
            | none => simp at hg
            | some v =>
              have he : v = g := by simpa using hg
              simp [l,he]
          exact ((h j).2 _ hm (Fin.last n)).le
  have hChange : μ[|A] = μ[|O ⁻¹' B] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hAB,Measure.restrict_congr_set hAB]
  have hEnd' : P =ᵐ[μ[|A]] F ∘ O :=
    Measure.ae_smul_measure (hEnd.filter_mono (ae_mono Measure.restrict_le_self)) _
  change (μ[|A]).map P = (oneWallBridgeMeshLaw x y l).map F
  rw [Measure.map_congr hEnd',hChange,← Measure.map_map hF hO,measure_map_cond hO μ hB]
  change ((μ.map O)[|B]).map F = _
  rw [independentBridgeMeshPositions_law hk]
  rfl

private theorem freeBrownianBlockLaw_eq_cond {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    (freeBrownianBlockLaw x y hx hy).toMeasure = (independentUnitBridges x y)[|freeBlockOrdered n] := by
  let μ := independentUnitBridges x y
  let ρ : FiniteMeasure (Block n) := ⟨μ.restrict (freeBlockOrdered n), inferInstance⟩
  have hp := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hρ0 : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun w : FiniteMeasure (Block n) => w.toMeasure univ) h
    change μ.restrict (freeBlockOrdered n) univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hp.ne' he
  change ρ.normalize.toMeasure = (μ[|freeBlockOrdered n])
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ0,ProbabilityTheory.cond]
  have hMass : (ρ.mass : ℝ≥0) = (μ (freeBlockOrdered n)).toNNReal := by
    rw [← Measure.restrict_apply_univ]
    rfl
  ext S hS
  rw [Measure.coe_nnreal_smul_apply,Measure.smul_apply,smul_eq_mul,hMass,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hp.ne',measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rfl

private theorem unitBridgeAvoidanceEvent_none {n : ℕ} :
    unitBridgeAvoidanceEvent (n := n+1) (pathFloor none) (fun _ => ⊤) = freeBlockOrdered n := by
  ext z
  rw [unitBridgeAvoidanceEvent_iff_ordered]
  simp

theorem unitBridgeAvoidance_endpoints_of_pos {n : ℕ} {x y : Fin (n+1) → ℝ} {f : Option UnitPath}
    (hP : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤))) :
    ∀ a ∈ f, a unitTimeZero < x (Fin.last n) ∧ a unitTimeOne < y (Fin.last n) := by
  let μ := independentUnitBridges x y
  let A := unitBridgeAvoidanceEvent (n := n+1) (pathFloor f) (fun _ => ⊤)
  have hA : MeasurableSet A := measurableSet_unitBridgeAvoidanceEvent (continuous_pathFloor f) continuous_const
  letI : (ae (μ.restrict A)).NeBot := ae_restrict_neBot.mpr hP.ne'
  obtain ⟨z,hz,hz₀,hz₁⟩ := (show ∀ᵐ z ∂μ.restrict A,
      z ∈ A ∧ (fun i => z i unitTimeZero) = x ∧ (fun i => z i unitTimeOne) = y from
      (ae_restrict_mem hA).and
        ((independentUnitBridges_endpoints_ae x y).filter_mono (ae_mono Measure.restrict_le_self))).exists
  intro a ha
  have h := ((unitBridgeAvoidanceEvent_iff_ordered f z).mp hz).2 a ha
  exact ⟨(congrFun hz₀ (Fin.last n)) ▸ h unitTimeZero,
    (congrFun hz₁ (Fin.last n)) ▸ h unitTimeOne⟩

private theorem exists_unitBridge_gapCoupling_viaMesh {n : ℕ}
    {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f g : Option UnitPath)
    (hP : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x' y' (unitBridgeAvoidanceEvent (pathFloor g) (fun _ => ⊤)))
    (hClear₀ : ∀ a ∈ f, ∀ b ∈ g,
      x (Fin.last n)-a unitTimeZero ≤ x' (Fin.last n)-b unitTimeZero)
    (hClear₁ : ∀ a ∈ f, ∀ b ∈ g,
      y (Fin.last n)-a unitTimeOne ≤ y' (Fin.last n)-b unitTimeOne)
    (hFinite : ∀ k : ℕ, 0 < k →
      let F (j : Fin k) := f.map (fun a => a (heatMeshTime (k+1) j.succ.castSucc))
      let G (j : Fin k) := g.map (fun b => b (heatMeshTime (k+1) j.succ.castSucc))
      ∃ ξ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
        ξ.toMeasure.fst = oneWallBridgeMeshLaw x y F ∧
        ξ.toMeasure.snd = oneWallBridgeMeshLaw x' y' G ∧
        ∀ᵐ p ∂ξ.toMeasure, p ∈ gaussianMeshGapOrderWithFloors F G) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤)) ∧
      π.toMeasure.snd = normalizedRestriction (independentUnitBridges x' y')
        (unitBridgeAvoidanceEvent (pathFloor g) (fun _ => ⊤)) ∧
      ∀ᵐ p ∂π.toMeasure, blockGapsLe p.1 p.2 ∧ ∀ a ∈ f, ∀ b ∈ g, ∀ t,
        p.1 (Fin.last n) t-a t ≤ p.2 (Fin.last n) t-b t := by
  let μ := independentUnitBridges x y
  let ν := independentUnitBridges x' y'
  have hEnds := unitBridgeAvoidance_endpoints_of_pos hP
  have hEnds' := unitBridgeAvoidance_endpoints_of_pos hQ
  obtain ⟨hAP,hAt⟩ := bridgeUniformCond_tendsto hx hy f
    (fun a ha => (hEnds a ha).1) (fun a ha => (hEnds a ha).2) hP
  obtain ⟨hBP,hBt⟩ := bridgeUniformCond_tendsto hx' hy' g
    (fun b hb => (hEnds' b hb).1) (fun b hb => (hEnds' b hb).2) hQ
  let L (T : ℕ) (r : Fin (T+1)) := f.map (fun a => a (heatMeshTime T r))
  let R (T : ℕ) (r : Fin (T+1)) := g.map (fun b => b (heatMeshTime T r))
  let size (j : ℕ) := (2:ℕ)^(j+1)
  have hSizes : Tendsto size atTop atTop := tendsto_nat_two_pow.comp (tendsto_add_atTop_nat 1)
  have hMesh (j : ℕ) :
      ∃ γ : ProbabilityMeasure (Block n × Block n),
        γ.toMeasure.fst = μ[|uniformBlockAllowed (size j) f] ∧
        γ.toMeasure.snd = ν[|uniformBlockAllowed (size j) g] ∧
        ∀ᵐ p ∂γ.toMeasure, (uniformBlockObservation (size j) p.1,uniformBlockObservation (size j) p.2)
          ∈ gaussianMeshGapOrderWithFloors (L (size j)) (R (size j)) := by
    let k := size j - 1
    have hPos : 1 < size j := by
      dsimp only [size]
      rw [pow_succ]
      have h : 0 < (2:ℕ)^j := by positivity
      omega
    have hk : 0 < k := by dsimp only [k]; omega
    have hSize : size j = k+1 := by dsimp only [k]; omega
    obtain ⟨ξ,hξL,hξR,hξ⟩ := hFinite k hk
    let F := meshWithEndpoints (m := k) x y
    let G := meshWithEndpoints (m := k) x' y'
    let H := Prod.map F G
    have hF : Measurable F := measurable_meshWithEndpoints _ _
    have hG : Measurable G := measurable_meshWithEndpoints _ _
    have hH : Measurable H := hF.prodMap hG
    let ξ' := ξ.map H
    have hA₀ := uniformBlockAllowed_law_unit hk hx hy f
      (fun a ha => ⟨(hEnds a ha).1.le,(hEnds a ha).2.le⟩)
    have hB₀ := uniformBlockAllowed_law_unit hk hx' hy' g
      (fun b hb => ⟨(hEnds' b hb).1.le,(hEnds' b hb).2.le⟩)
    let obs := uniformBlockObservation (m := n) (k+1)
    have hObs : Measurable obs := uniformBlockObservation_measurable _
    rw [hSize]
    have hA' : ξ'.toMeasure.fst = (μ[|uniformBlockAllowed (k+1) f]).map obs := by
      rw [ProbabilityMeasure.toMeasure_map,Measure.fst,Measure.map_map measurable_fst hH]
      change ξ.toMeasure.map (F ∘ Prod.fst) = _
      rw [← Measure.map_map hF measurable_fst,← Measure.fst,hξL]
      exact hA₀.symm
    have hB' : ξ'.toMeasure.snd = (ν[|uniformBlockAllowed (k+1) g]).map obs := by
      rw [ProbabilityMeasure.toMeasure_map,Measure.snd,Measure.map_map measurable_snd hH]
      change ξ.toMeasure.map (G ∘ Prod.snd) = _
      rw [← Measure.map_map hG measurable_snd,← Measure.snd,hξR]
      exact hB₀.symm
    have hClosed : IsClosed (gaussianMeshGapOrderWithFloors (n := n) (L (k+1)) (R (k+1))) :=
      isClosed_gaussianMeshGapOrderWithFloors _ _
    have hξ' : ∀ᵐ p ∂ξ'.toMeasure, p ∈ gaussianMeshGapOrderWithFloors (L (k+1)) (R (k+1)) := by
      change ∀ᵐ p ∂ξ.toMeasure.map H, p ∈ gaussianMeshGapOrderWithFloors (L (k+1)) (R (k+1))
      apply (ae_map_iff hH.aemeasurable hClosed.measurableSet).mpr
      filter_upwards [hξ] with z hz
      constructor
      · intro r
        apply Fin.antitone_iff_succ_le.mpr
        intro i
        have hAt : F z.1 r i.castSucc - F z.1 r i.succ ≤ G z.2 r i.castSucc - G z.2 r i.succ := by
          cases r using Fin.lastCases with
          | last => simpa only [F,G,meshWithEndpoints_last,endpointGap] using hY i
          | cast r =>
            cases r using Fin.cases with
            | zero =>
              simpa only [F,G,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero,endpointGap]
                using hX i
            | succ r =>
              simp only [F,G,meshWithEndpoints_interior]
              linarith only [hz.1 r (Fin.castSucc_le_succ i)]
        change G z.2 r i.succ - F z.1 r i.succ ≤ G z.2 r i.castSucc - F z.1 r i.castSucc
        linarith
      · intro r a ha b hb
        change F z.1 r (Fin.last n)-a ≤ G z.2 r (Fin.last n)-b
        cases r using Fin.lastCases with
        | last =>
          have ht := heatMeshTime_last_public (show 0 < k+1 by omega)
          simp only [L,ht] at ha
          simp only [R,ht] at hb
          obtain ⟨u,hu,rfl⟩ := Option.mem_map.mp ha
          obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hb
          simpa only [F,G,meshWithEndpoints_last] using hClear₁ u hu v hv
        | cast r =>
          cases r using Fin.cases with
          | zero =>
            simp only [L,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,heatMeshTime_zero_public] at ha
            simp only [R,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,heatMeshTime_zero_public] at hb
            obtain ⟨u,hu,rfl⟩ := Option.mem_map.mp ha
            obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hb
            simpa only [F,G,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero,endpointGap]
              using hClear₀ u hu v hv
          | succ r =>
            simpa only [F,G,meshWithEndpoints_interior] using hz.2 r a ha b hb
    have hPosA : 0 < μ (uniformBlockAllowed (k+1) f) := hSize ▸ hAP j
    have hPosB : 0 < ν (uniformBlockAllowed (k+1) g) := hSize ▸ hBP j
    letI : IsProbabilityMeasure (μ[|uniformBlockAllowed (k+1) f]) := cond_isProbabilityMeasure hPosA.ne'
    letI : IsProbabilityMeasure (ν[|uniformBlockAllowed (k+1) g]) := cond_isProbabilityMeasure hPosB.ne'
    obtain ⟨γ,hγ₁,hγ₂,hγ⟩ := exists_lifted_observation_coupling hObs hObs hA' hB'
      (R := fun a b => (a,b) ∈ gaussianMeshGapOrderWithFloors (L (k+1)) (R (k+1)))
      hClosed.measurableSet hξ'
    have hγprob : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ,hγ₁,measure_univ]⟩
    exact ⟨⟨γ,hγprob⟩,hγ₁,hγ₂,hγ⟩
  choose γ hγ₁ hγ₂ hγ using hMesh
  let C (r : ℕ) : Set (Block n × Block n) :=
    {p | let t := dyadicEnumeratedTime r
      (∀ i : Fin n, p.1 i.castSucc t-p.1 i.succ t ≤ p.2 i.castSucc t-p.2 i.succ t) ∧
      ∀ a ∈ f, ∀ b ∈ g, p.1 (Fin.last n) t - a t ≤ p.2 (Fin.last n) t - b t}
  have hC (r : ℕ) : IsClosed (C r) := by
    change IsClosed ({p : Block n × Block n | _} ∩ {p : Block n × Block n | _})
    simp only [setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun a => isClosed_iInter fun _ : a ∈ f =>
        isClosed_iInter fun b => isClosed_iInter fun _ : b ∈ g => isClosed_le (by fun_prop) (by fun_prop)
  have hLeft : Tendsto (fun j => (γ j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure (Block n))
        ⟨μ[|unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤)],cond_isProbabilityMeasure hP.ne'⟩) := by
    apply hAt.congr
    intro j
    exact Subtype.ext (hγ₁ j).symm
  have hRight : Tendsto (fun j => (γ j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure (Block n))
        ⟨ν[|unitBridgeAvoidanceEvent (pathFloor g) (fun _ => ⊤)],cond_isProbabilityMeasure hQ.ne'⟩) := by
    apply hBt.congr
    intro j
    exact Subtype.ext (hγ₂ j).symm
  have hEv (r : ℕ) : ∀ᶠ j in atTop, ∀ᵐ p ∂(γ j).toMeasure, p ∈ C r := by
    filter_upwards [hSizes.eventually_ge_atTop r] with j hj
    obtain ⟨F,_,hF⟩ := exists_uniformMeshTime_reindex (j+1)
    filter_upwards [hγ j] with p hp
    let i : Fin (size j+1) := ⟨r,Nat.lt_succ_of_le hj⟩
    have he : dyadicEnumeratedTime r = heatMeshTime (size j) (F i) := hF i
    dsimp [C]
    rw [he]
    constructor
    · intro l
      have h := hp.1 (F i) (Fin.castSucc_le_succ l)
      dsimp [uniformBlockObservation] at h
      linarith
    · intro a ha b hb
      exact hp.2 (F i) (a (heatMeshTime (size j) (F i))) (Option.mem_map.mpr ⟨a,ha,rfl⟩)
        (b (heatMeshTime (size j) (F i))) (Option.mem_map.mpr ⟨b,hb,rfl⟩)
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_coupling_of_weak_marginals γ hLeft hRight C hC hEv
  refine ⟨π,congrArg Subtype.val hπ₁,congrArg Subtype.val hπ₂,?_⟩
  filter_upwards [ae_all_iff.mpr hπ] with p hp
  constructor
  · intro i j hij u
    have adj (r : Fin n) : p.1 r.castSucc u - p.1 r.succ u ≤ p.2 r.castSucc u - p.2 r.succ u :=
      denseRange_dyadicEnumeratedTime.induction_on u
        (isClosed_le ((p.1 r.castSucc).continuous.sub (p.1 r.succ).continuous)
          ((p.2 r.castSucc).continuous.sub (p.2 r.succ).continuous))
        (fun j => (hp j).1 r)
    have hAnti : Antitone (fun r : Fin (n+1) => p.2 r u - p.1 r u) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro r
      linarith only [adj r]
    linarith only [hAnti hij.le]
  · intro a ha b hb t
    exact denseRange_dyadicEnumeratedTime.induction_on t
      (isClosed_le ((p.1 (Fin.last n)).continuous.sub a.continuous)
        ((p.2 (Fin.last n)).continuous.sub b.continuous))
      (fun r => (hp r).2 a ha b hb)

private theorem exists_unitBridge_gapCoupling_of_optionalFloor {n : ℕ}
    {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f : Option UnitPath)
    (hP : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤))) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (pathFloor f) (fun _ => ⊤)) ∧
      π.toMeasure.snd = (freeBrownianBlockLaw x' y' hx' hy').toMeasure ∧
      ∀ᵐ p ∂π.toMeasure, blockGapsLe p.1 p.2 := by
  have hQ : 0 < independentUnitBridges x' y' (unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_none]
    exact independentUnitBridges_freeBlockOrdered_pos hx' hy'
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_unitBridge_gapCoupling_viaMesh hx hy hx' hy' hX hY f none
    hP hQ (by simp) (by simp) (fun k hk =>
      exists_gaussianMeshGapCoupling_of_midpointClearance hk hx hy hx' hy' hX hY _ _ (by simp))
  rw [unitBridgeAvoidanceEvent_none] at hπ₂
  exact ⟨π,hπ₁,hπ₂.trans (freeBrownianBlockLaw_eq_cond hx' hy').symm,hπ.mono fun p hp => hp.1⟩

/-- The lower-wall-only case of Proposition 5.1 on the normalized unit interval. -/
theorem exists_unitBridge_lowerWall_gapCoupling {n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) ∧
      π.toMeasure.snd = (freeBrownianBlockLaw x' y' hx' hy').toMeasure ∧
      ∀ᵐ p ∂π.toMeasure, blockGapsLe p.1 p.2 :=
  exists_unitBridge_gapCoupling_of_optionalFloor hx hy hx' hy' hX hY (some f) hP

/-- Free ordered bridges have stochastically ordered path gaps when their endpoint gaps are ordered. -/
theorem exists_freeBrownianBlock_gapCoupling {n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = (freeBrownianBlockLaw x y hx hy).toMeasure ∧
      π.toMeasure.snd = (freeBrownianBlockLaw x' y' hx' hy').toMeasure ∧
      ∀ᵐ p ∂π.toMeasure, blockGapsLe p.1 p.2 := by
  have hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_none]
    exact independentUnitBridges_freeBlockOrdered_pos hx hy
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_unitBridge_gapCoupling_of_optionalFloor
    hx hy hx' hy' hX hY none hP
  rw [unitBridgeAvoidanceEvent_none] at hπ₁
  exact ⟨π,hπ₁.trans (freeBrownianBlockLaw_eq_cond hx hy).symm,hπ₂,hπ⟩

private theorem heatMeshTime_val_midpoint {k : ℕ} (j : Fin k) :
    ((heatMeshTime (k+1) j.succ.castSucc : UnitTime) : ℝ) =
      (((heatMeshTime (k+1) j.castSucc.castSucc : UnitTime) : ℝ) +
        ((heatMeshTime (k+1) j.succ.succ : UnitTime) : ℝ))/2 := by
  change ((j.succ.castSucc.val : ℝ)/(k+1 : ℕ)) =
    ((j.castSucc.castSucc.val : ℝ)/(k+1 : ℕ) + (j.succ.succ.val : ℝ)/(k+1 : ℕ))/2
  simp only [Fin.val_succ,Fin.coe_castSucc,Nat.cast_succ]
  ring

/-- Proposition 5.1 for two finite lower walls with strictly admissible endpoint vectors.
It suffices that the right-minus-left wall difference be midpoint convex. -/
theorem exists_unitBridge_gapCoupling_of_convexWallDifference {n : ℕ}
    {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f g : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x' y'
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hClear₀ : x (Fin.last n)-f unitTimeZero ≤ x' (Fin.last n)-g unitTimeZero)
    (hClear₁ : y (Fin.last n)-f unitTimeOne ≤ y' (Fin.last n)-g unitTimeOne)
    (hConv : ∀ a b t : UnitTime, (t : ℝ) = ((a : ℝ)+(b : ℝ))/2 →
      g t - f t ≤ ((g a - f a) + (g b - f b))/2) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) ∧
      π.toMeasure.snd = normalizedRestriction (independentUnitBridges x' y')
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) ∧
      ∀ᵐ p ∂π.toMeasure, blockGapsLe p.1 p.2 ∧ ∀ t,
        p.1 (Fin.last n) t-f t ≤ p.2 (Fin.last n) t-g t := by
  have hFinite (k : ℕ) (hk : 0 < k) :
      let F (j : Fin k) := some (f (heatMeshTime (k+1) j.succ.castSucc))
      let G (j : Fin k) := some (g (heatMeshTime (k+1) j.succ.castSucc))
      ∃ ξ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
        ξ.toMeasure.fst = oneWallBridgeMeshLaw x y F ∧
        ξ.toMeasure.snd = oneWallBridgeMeshLaw x' y' G ∧
        ∀ᵐ p ∂ξ.toMeasure, p ∈ gaussianMeshGapOrderWithFloors F G := by
    let a (r : Fin (k+2)) := f (heatMeshTime (k+1) r)
    let b (r : Fin (k+2)) := g (heatMeshTime (k+1) r)
    apply exists_gaussianMeshGapCoupling_of_convexWallDifference hk hx hy hx' hy' hX hY a b
    · simpa only [a,b,heatMeshTime_zero_public] using hClear₀
    · simpa only [a,b,heatMeshTime_last_public (show 0 < k+1 by omega)] using hClear₁
    · intro j
      have h := hConv _ _ _ (heatMeshTime_val_midpoint j)
      dsimp only [a,b]
      linarith only [h]

  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_unitBridge_gapCoupling_viaMesh hx hy hx' hy' hX hY (some f) (some g)
    hP hQ (by simpa using hClear₀) (by simpa using hClear₁) hFinite
  exact ⟨π,hπ₁,hπ₂,hπ.mono fun p hp => ⟨hp.1,hp.2 f (by simp) g (by simp)⟩⟩

end
end AggarwalHuang
