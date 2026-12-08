import AggarwalHuang.LowerWallUniformMesh
import AggarwalHuang.OneWallMidpoint
import AggarwalHuang.BridgeMeshHeightComparison
import AggarwalHuang.RecenteringNestedBridge
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Gaussian coordinate laws in the lower-wall mesh comparison
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble SixVertexJams.Dyson
open scoped ProbabilityTheory ENNReal

noncomputable section

theorem heatMeshTime_zero_public (T : ℕ) : heatMeshTime T 0 = unitTimeZero := by
  apply Subtype.ext
  change ((0 : Fin (T+1)).val : ℝ)/(T:ℝ) = 0
  simp

theorem heatMeshTime_last_public {T : ℕ} (hT : 0 < T) :
    heatMeshTime T (Fin.last T) = unitTimeOne := by
  apply Subtype.ext
  change (T:ℝ)/(T:ℝ) = 1
  exact div_self (by positivity)

theorem blockBridgeMeasure_eq_scaledIndependent {m : ℕ} {a b : ℝ}
    (hab : a < b) (L : Ensemble) :
    let d := Real.sqrt (b-a)
    let x : Fin (m+1) → ℝ := fun i => L i.val a / d
    let y : Fin (m+1) → ℝ := fun i => L i.val b / d
    (independentUnitBridges x y).map (fun Z : Block m => d • Z) =
      blockBridgeMeasure 1 a b 0 m L := by
  dsimp only
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  rw [blockBridgeMeasure_eq_pi,independentUnitBridges]
  let x : Fin (m+1) → ℝ := fun i => L i.val a / d
  let y : Fin (m+1) → ℝ := fun i => L i.val b / d
  change (Measure.pi (fun i => brownianUnitBridgeFromTo (x i) (y i))).map
    (fun Z i => d • Z i) = _
  have hS (i : Fin (m+1)) :
      AEMeasurable (fun f : UnitPath => d • f) (brownianUnitBridgeFromTo (x i) (y i)) :=
    (continuous_id.const_smul d).measurable.aemeasurable
  rw [Measure.pi_map_pi hS]
  congr with i
  rw [one_mul,affineUnitBridgeMeasure_eq_scaled hd.ne']
  simp [x,y,d]

/-- The finite bridge density with constraints only at interior sites. -/
def oneWallBridgeMeshLaw {n k : ℕ} (x y : Fin (n+1) → ℝ) (f : Fin k → Option ℝ) :
    Measure (Fin k → Fin (n+1) → ℝ) :=
  (volume.withDensity (fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z)))[|
    {z | ∀ j, z j ∈ lowerMidpointRegion (f j)}]

theorem measure_map_cond {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X → Y} (hF : Measurable F) (μ : Measure X)
    {S : Set Y} (hS : MeasurableSet S) :
    (μ[|F ⁻¹' S]).map F = (μ.map F)[|S] := by
  ext R hR
  rw [Measure.map_apply hF hR, cond_apply' (hF hR), cond_apply' hR,
    Measure.map_apply hF hS, Measure.map_apply hF (hS.inter hR), preimage_inter]

/-- A Gaussian equal-mesh comparison, expressed without the Brownian path space. -/
def HasOneWallGaussianMeshGapCoupling : Prop :=
  ∀ {n k : ℕ}, 0 < k → ∀ {x y : Fin (n+1) → ℝ}, StrictAnti x → StrictAnti y →
    ∀ f : Fin k → ℝ, ∃ ξ : ProbabilityMeasure
      ((Fin k → Fin (n+1) → ℝ) × (Fin k → Fin (n+1) → ℝ)),
      ξ.toMeasure.fst = oneWallBridgeMeshLaw x y (fun j => some (f j)) ∧
      ξ.toMeasure.snd = oneWallBridgeMeshLaw x y (fun _ => none) ∧
      ∀ᵐ z ∂ξ.toMeasure, ∀ j (i : Fin n),
        z.1 j i.castSucc - z.1 j i.succ ≤ z.2 j i.castSucc - z.2 j i.succ

private theorem uniformBlockObservation_ae_endpoints {n k : ℕ} (a b : ℝ) (L : Ensemble) :
    ∀ᵐ Z ∂blockBridgeMeasure 1 a b 0 n L,
      uniformBlockObservation (k+1) Z =
        meshWithEndpoints (fun i : Fin (n+1) => L i.val a) (fun i => L i.val b)
          (independentBridgeMeshPositions k Z) := by
  filter_upwards [blockBridgeMeasure_endpoints_ae 1 a b n L] with Z hZ
  funext j i
  cases j using Fin.lastCases with
  | last =>
    rw [meshWithEndpoints_last]
    change Z i (heatMeshTime (k+1) (Fin.last (k+1))) = _
    rw [heatMeshTime_last_public (by omega)]
    exact (hZ i).2
  | cast j =>
    cases j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero]
      change Z i (heatMeshTime (k+1) 0) = _
      rw [heatMeshTime_zero_public]
      exact (hZ i).1
    | succ j => rw [meshWithEndpoints_interior]; rfl

private theorem ae_linear_value_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [LocallyCompactSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (F : E →ₗ[ℝ] ℝ) (hF : F ≠ 0) (a : ℝ) :
    ∀ᵐ z ∂(volume : Measure E), F z ≠ a := by
  have hSurj : Function.Surjective F := by
    obtain ⟨z,hz⟩ : ∃ x, F x ≠ 0 := by
      by_contra! h
      exact hF (LinearMap.ext (fun x => h x))
    intro y
    refine ⟨(y / F z) • z,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]
  have he := ae_comp_linearMap_mem_iff (L := F) (μ := (volume : Measure E))
    (ν := (volume : Measure ℝ)) hSurj (measurableSet_singleton a).compl
  exact he.mpr (by rw [ae_iff]; simp)

theorem uniformMeshStrict_of_independent {n k : ℕ} (hk : 0 < k)
    (x y : Fin (n+1) → ℝ) (f : Fin k → Option ℝ) :
    (∀ᵐ z ∂(independentUnitBridges x y).map (independentBridgeMeshPositions k),
      ∀ j, (∀ i : Fin n, z j i.castSucc ≠ z j i.succ) ∧
        ∀ a ∈ f j, z j (Fin.last n) ≠ a) := by
  rw [independentBridgeMeshPositions_law hk]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hA (j : Fin k) (i : Fin n) :
      ∀ᵐ z : Fin k → Fin (n+1) → ℝ ∂volume, z j i.castSucc ≠ z j i.succ := by
    let proj (i : Fin (n+1)) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    let atTime : (Fin k → Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) := LinearMap.proj j
    let F : (Fin k → Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
      ((proj i.castSucc).comp atTime) - ((proj i.succ).comp atTime)
    have hF : F ≠ 0 := by
      intro h
      let z : Fin k → Fin (n+1) → ℝ := fun _ => Pi.single i.castSucc 1
      have hz := DFunLike.congr_fun h z
      simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        z, proj, atTime, Pi.single_eq_same, LinearMap.zero_apply] at hz
      rw [Pi.single_eq_of_ne (show i.succ ≠ i.castSucc from (Fin.castSucc_lt_succ (i := i)).ne')] at hz
      norm_num at hz
    have h := ae_linear_value_ne F hF 0
    exact h.mono fun z hz he => hz (sub_eq_zero.mpr he)
  have hB (j : Fin k) (a : ℝ) :
      ∀ᵐ z : Fin k → Fin (n+1) → ℝ ∂volume, z j (Fin.last n) ≠ a := by
    let proj : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last n)
    let atTime : (Fin k → Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) := LinearMap.proj j
    let F := proj.comp atTime
    have hF : F ≠ 0 := by
      intro h
      have hz := DFunLike.congr_fun h (fun _ _ => 1)
      norm_num [F,proj,atTime] at hz
    exact ae_linear_value_ne F hF a
  apply ae_all_iff.mpr
  intro j
  refine (ae_all_iff.mpr (hA j)).and ?_
  cases h : f j with
  | none => simp
  | some a =>
    filter_upwards [hB j a] with z hz
    simpa [h] using hz

private theorem uniformBlockAllowed_measurable {n : ℕ} (T : ℕ) (f : Option UnitPath) :
    MeasurableSet (uniformBlockAllowed (m := n) T f) := by
  apply IsClosed.measurableSet
  simp only [uniformBlockAllowed,setOf_forall,setOf_and]
  exact isClosed_iInter fun r => (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

theorem uniformBlockObservation_measurable {n : ℕ} (T : ℕ) :
    Measurable (uniformBlockObservation (m := n) T) :=
  Measurable.of_eval fun r => Measurable.of_eval fun i =>
    (continuous_eval_const (heatMeshTime T r)).measurable.comp (measurable_pi_apply i)

theorem uniformMesh_conditioning_law {n k : ℕ} (hk : 0 < k)
    {a b : ℝ} (hab : a < b) (L : Ensemble)
    (hLa : StrictAnti (fun i : Fin (n+1) => L i.val a))
    (hLb : StrictAnti (fun i : Fin (n+1) => L i.val b))
    (floor : Option UnitPath)
    (hFloor : ∀ g ∈ floor, g unitTimeZero ≤ L n a ∧ g unitTimeOne ≤ L n b) :
    let d := Real.sqrt (b-a)
    let x : Fin (n+1) → ℝ := fun i => L i.val a / d
    let y : Fin (n+1) → ℝ := fun i => L i.val b / d
    let l (j : Fin k) := floor.map fun g => g (heatMeshTime (k+1) j.succ.castSucc) / d
    let F (Z : Fin k → Fin (n+1) → ℝ) :=
      meshWithEndpoints (fun i : Fin (n+1) => L i.val a) (fun i => L i.val b)
        (fun j i => d * Z j i)
    ((blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed (k+1) floor]).map
      (uniformBlockObservation (k+1)) =
      (oneWallBridgeMeshLaw x y l).map F := by
  dsimp only
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let x : Fin (n+1) → ℝ := fun i => L i.val a / d
  let y : Fin (n+1) → ℝ := fun i => L i.val b / d
  let l (j : Fin k) := floor.map fun g => g (heatMeshTime (k+1) j.succ.castSucc) / d
  let V := Fin k → Fin (n+1) → ℝ
  let F (w : V) :=
      meshWithEndpoints (fun i : Fin (n+1) => L i.val a) (fun i => L i.val b)
        (fun j i => d * w j i)
  let O := independentBridgeMeshPositions (n := n+1) k
  let P := uniformBlockObservation (m := n) (k+1)
  let μ := independentUnitBridges x y
  let S (Z : Block n) : Block n := d • Z
  let A := uniformBlockAllowed (m := n) (k+1) floor
  let B : Set V := {w | ∀ j, w j ∈ lowerMidpointRegion (l j)}
  have hA : MeasurableSet A := uniformBlockAllowed_measurable _ _
  have hB : MeasurableSet B := by
    have he : B = ⋂ j : Fin k, (fun w : V => w j) ⁻¹' (lowerMidpointRegion (l j)) := by
      ext w
      simp [B]
    rw [he]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (measurableSet_lowerMidpointRegion _)
  have hS : Measurable S := (continuous_id.const_smul d).measurable
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro r
    cases r using Fin.lastCases with
    | last => simpa only [F, meshWithEndpoints_last] using
        (measurable_const : Measurable (fun _ : V => fun i : Fin (n+1) => L i.val b))
    | cast r =>
      cases r using Fin.cases with
      | zero =>
        have he : (0 : Fin (k+1)).castSucc = 0 := Fin.ext rfl
        simpa only [F,he,meshWithEndpoints_zero] using
          (measurable_const : Measurable (fun _ : V => fun i : Fin (n+1) => L i.val a))
      | succ j =>
        simp only [F,meshWithEndpoints_interior]
        exact Measurable.of_eval fun i =>
          ((measurable_pi_apply i).comp (measurable_pi_apply j) :
            Measurable (fun w : V => w j i)).const_mul d
  have hO : Measurable O := measurable_independentBridgeMeshPositions k
  have hP : Measurable P := uniformBlockObservation_measurable (k+1)
  have hμ : μ.map S = blockBridgeMeasure 1 a b 0 n L := blockBridgeMeasure_eq_scaledIndependent hab L
  have hEnd : P ∘ S =ᵐ[μ] F ∘ O := by
    have hE := uniformBlockObservation_ae_endpoints (n := n) (k := k) a b L
    rw [← hμ] at hE
    have hScl (Z : Block n) :
        independentBridgeMeshPositions k (S Z) = fun j i => d * O Z j i := rfl
    filter_upwards [ae_of_ae_map hS.aemeasurable hE] with Z hZ
    exact hZ.trans (congrArg (meshWithEndpoints _ _) (hScl Z))
  have hStrict : ∀ᵐ Z ∂μ, ∀ j,
      (∀ i : Fin n, O Z j i.castSucc ≠ O Z j i.succ) ∧
        ∀ a ∈ l j, O Z j (Fin.last n) ≠ a :=
    ae_of_ae_map hO.aemeasurable (uniformMeshStrict_of_independent hk x y l)
  have hSet : S ⁻¹' A =ᵐ[μ] O ⁻¹' B := by
    filter_upwards [hEnd,hStrict] with Z hEndZ hStrictZ
    change (∀ r : Fin (k+2), (∀ i : Fin n, P (S Z) r i.succ ≤ P (S Z) r i.castSucc) ∧
      (∀ g ∈ floor, g (heatMeshTime (k+1) r) ≤ P (S Z) r (Fin.last n))) ↔
      (∀ j : Fin k, O Z j ∈ lowerMidpointRegion (l j))
    change P (S Z) = F (O Z) at hEndZ
    rw [hEndZ]
    constructor
    · intro h j
      have hj := h j.succ.castSucc
      simp only [F,meshWithEndpoints_interior] at hj
      have hAnti : StrictAnti (O Z j) := by
        apply Fin.strictAnti_iff_succ_lt.mpr
        intro i
        exact lt_of_le_of_ne (le_of_mul_le_mul_left (hj.1 i) hd) ((hStrictZ j).1 i).symm
      refine ⟨hAnti,?_⟩
      intro c hc i
      obtain ⟨g,hg,rfl⟩ : ∃ g ∈ floor, g (heatMeshTime (k+1) j.succ.castSucc)/d = c := by
        cases floor with
        | none => simp [l] at hc
        | some g =>
          have he : g (heatMeshTime (k+1) j.succ.castSucc)/d = c := by simpa [l] using hc
          exact ⟨g,by simp,he⟩
      have hbot : g (heatMeshTime (k+1) j.succ.castSucc)/d < O Z j (Fin.last n) := by
        refine lt_of_le_of_ne ((div_le_iff₀ hd).mpr (by simpa only [mul_comm] using hj.2 g hg)) ?_
        exact ((hStrictZ j).2 _ hc).symm
      exact hbot.trans_le (hAnti.antitone (Fin.le_last i))
    · intro h r
      cases r using Fin.lastCases with
      | last =>
        simp only [F,meshWithEndpoints_last,heatMeshTime_last_public (show 0 < k+1 by omega)]
        exact ⟨fun i => (hLb (Fin.castSucc_lt_succ (i := i))).le,fun g hg => (hFloor g hg).2⟩
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          have he : (0 : Fin (k+1)).castSucc = 0 := Fin.ext rfl
          simp only [F,he,meshWithEndpoints_zero,heatMeshTime_zero_public]
          exact ⟨fun i => (hLa (Fin.castSucc_lt_succ (i := i))).le,fun g hg => (hFloor g hg).1⟩
        | succ j =>
          simp only [F,meshWithEndpoints_interior]
          refine ⟨fun i => mul_le_mul_of_nonneg_left
            ((h j).1 (Fin.castSucc_lt_succ (i := i))).le hd.le,?_⟩
          intro g hg
          have hmem : g (heatMeshTime (k+1) j.succ.castSucc)/d ∈ l j := by
            cases floor with
            | none => simp at hg
            | some f =>
              have he : f = g := by simpa using hg
              simp [l,he]
          have hh := (h j).2 _ hmem (Fin.last n)
          exact (by simpa only [mul_comm] using (div_le_iff₀ hd).mp hh.le :
            g (heatMeshTime (k+1) j.succ.castSucc) ≤ d * O Z j (Fin.last n))
  have he : μ[|S ⁻¹' A] = μ[|O ⁻¹' B] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hSet,Measure.restrict_congr_set hSet]
  rw [← hμ]
  change ((μ.map S)[|A]).map P = (oneWallBridgeMeshLaw x y l).map F
  rw [← measure_map_cond hS μ hA, Measure.map_map hP hS]
  have hEndRestrict : P ∘ S =ᵐ[μ[|S ⁻¹' A]] F ∘ O :=
    Measure.ae_smul_measure (hEnd.filter_mono (ae_mono Measure.restrict_le_self)) _
  rw [Measure.map_congr hEndRestrict, he, ← Measure.map_map hF hO,
    measure_map_cond hO μ hB]
  change ((μ.map O)[|B]).map F = _
  rw [independentBridgeMeshPositions_law hk]
  rfl


set_option maxHeartbeats 900000 in
/-- The finite equal-mesh Gaussian comparison implies the continuum
one-wall gap comparison. Brownian normalization and atomlessness of
mesh collisions are included in this implication. -/
theorem hasLowerWallGapCoupling_of_gaussianMesh (hMesh : HasOneWallGaussianMeshGapCoupling) :
    HasLowerWallGapCoupling := by
  apply hasLowerWallGapCoupling_of_uniformMesh
  intro n a b hab L hL hPos j
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let f : UnitPath := (L (n+1)).comp (physicalTime a b)
  have hFloor : ∀ g ∈ some f, g unitTimeZero ≤ L n a ∧ g unitTimeOne ≤ L n b := by
    intro g hg
    have he : f = g := by simpa using hg
    subst g
    simpa [f, ContinuousMap.comp_apply, unitTimeZero, unitTimeOne] using
      And.intro (hL n a).le (hL n b).le
  cases j with
  | zero =>
    let T (Z : Block n) := uniformBlockObservation 1 Z
    let q : Fin 2 → Fin (n+1) → ℝ :=
      meshWithEndpoints (fun i => L i.val a) (fun i => L i.val b) (0 : Fin 0 → Fin (n+1) → ℝ)
    have hZ : ∀ᵐ Z ∂blockBridgeMeasure 1 a b 0 n L, T Z = q := by
      filter_upwards [uniformBlockObservation_ae_endpoints (n := n) (k := 0) a b L] with z hz
      exact hz.trans (congrArg (meshWithEndpoints _ _) (Subsingleton.elim _ _))
    have hPosA : 0 < (blockBridgeMeasure 1 a b 0 n L) (uniformBlockAllowed 1 (some f)) := by
      apply hPos.trans_le (measure_mono ?_)
      intro Z hZ r
      exact ⟨fun i => (hZ.1 i _).le,fun g hg => by
        have he : f = g := by simpa using hg
        subst g
        simpa [f,ContinuousMap.comp_apply] using (hZ.2.1 (heatMeshTime 1 r)).le⟩
    have hPosB : 0 < (blockBridgeMeasure 1 a b 0 n L) (uniformBlockAllowed 1 none) :=
      hPosA.trans_le (measure_mono fun Z hZ r => ⟨(hZ r).1,by simp⟩)
    have hlaw (g : Option UnitPath)
        (h : 0 < (blockBridgeMeasure 1 a b 0 n L) (uniformBlockAllowed 1 g)) :
        ((blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed 1 g]).map T = Measure.dirac q := by
      let μ := (blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed 1 g]
      letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure h.ne'
      have he : T =ᵐ[μ] fun _ => q :=
        Measure.ae_smul_measure (hZ.filter_mono (ae_mono Measure.restrict_le_self)) _
      rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]
    refine ⟨⟨Measure.dirac (q,q),inferInstance⟩,?_,?_,?_⟩
    · change (Measure.dirac (q,q)).map Prod.fst =
        ((blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed 1 (some f)]).map T
      rw [Measure.map_dirac _, hlaw _ hPosA]
    · change (Measure.dirac (q,q)).map Prod.snd =
        ((blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed 1 none]).map T
      rw [Measure.map_dirac _, hlaw _ hPosB]
    · have hp : ∀ᵐ z ∂Measure.dirac (q,q), finiteBlockGapOrder (m := n) (j := 1) z.1 z.2 :=
        (ae_dirac_iff (isClosed_finiteBlockGapOrder (m := n) (j := 1)).measurableSet).mpr
          (fun _ _ => le_rfl)
      exact hp
  | succ j =>
    let k := 2^(j+1)-1
    have hPow : 1 < (2:ℕ)^(j+1) := by
      rw [pow_succ]
      have h : 0 < (2:ℕ)^j := by positivity
      omega
    have hk : 0 < k := by dsimp [k]; omega
    have he : 2^(j+1) = k+1 := by dsimp [k]; omega
    change let T := (2:ℕ)^(j+1); let V := Fin (T+1) → Fin (n+1) → ℝ
      ∃ ξ : ProbabilityMeasure (V × V),
        ξ.toMeasure.fst = ((blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed T (some f)]).map
          (uniformBlockObservation T) ∧
        ξ.toMeasure.snd = ((blockBridgeMeasure 1 a b 0 n L)[|uniformBlockAllowed T none]).map
          (uniformBlockObservation T) ∧
        ∀ᵐ p ∂ξ.toMeasure, finiteBlockGapOrder p.1 p.2
    dsimp only
    rw [he]
    let x : Fin (n+1) → ℝ := fun i => L i.val a / d
    let y : Fin (n+1) → ℝ := fun i => L i.val b / d
    have hA (t : ℝ) : StrictAnti (fun i : Fin (n+1) => L i.val t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun i => hL i.val t
    have hx : StrictAnti x := fun i j hij => div_lt_div_of_pos_right (hA a hij) hd
    have hy : StrictAnti y := fun i j hij => div_lt_div_of_pos_right (hA b hij) hd
    let floor (j : Fin k) := f (heatMeshTime (k+1) j.succ.castSucc) / d
    let V := Fin k → Fin (n+1) → ℝ
    let F (w : V) :=
      meshWithEndpoints (fun i : Fin (n+1) => L i.val a) (fun i => L i.val b)
        (fun j i => d * w j i)
    have hF : Measurable F := by
      apply measurable_pi_lambda
      intro r
      cases r using Fin.lastCases with
      | last => simpa only [F,meshWithEndpoints_last] using
          (measurable_const : Measurable (fun _ : V => fun i : Fin (n+1) => L i.val b))
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          have hz : (0 : Fin (k+1)).castSucc = 0 := Fin.ext rfl
          simpa only [F,hz,meshWithEndpoints_zero] using
            (measurable_const : Measurable (fun _ : V => fun i : Fin (n+1) => L i.val a))
        | succ r =>
          simp only [F,meshWithEndpoints_interior]
          exact Measurable.of_eval fun i =>
            ((measurable_pi_apply i).comp (measurable_pi_apply r) :
              Measurable (fun w : V => w r i)).const_mul d
    obtain ⟨ξ,hξL,hξR,hξ⟩ := hMesh hk hx hy floor
    let P := Prod.map F F
    have hP : Measurable P := hF.prodMap hF
    have hA₀ := uniformMesh_conditioning_law (n := n) hk hab L (hA a) (hA b) (some f) hFloor
    have hB₀ := uniformMesh_conditioning_law (n := n) hk hab L (hA a) (hA b) none (by simp)
    refine ⟨ξ.map P,?_,?_,?_⟩
    · rw [ProbabilityMeasure.toMeasure_map,Measure.fst,Measure.map_map measurable_fst hP]
      change ξ.toMeasure.map (F ∘ Prod.fst) = _
      rw [← Measure.map_map hF measurable_fst,← Measure.fst,hξL]
      exact hA₀.symm
    · rw [ProbabilityMeasure.toMeasure_map,Measure.snd,Measure.map_map measurable_snd hP]
      change ξ.toMeasure.map (F ∘ Prod.snd) = _
      rw [← Measure.map_map hF measurable_snd,← Measure.snd,hξR]
      exact hB₀.symm
    · rw [ProbabilityMeasure.toMeasure_map]
      apply (ae_map_iff hP.aemeasurable (isClosed_finiteBlockGapOrder (m := n) (j := k+1)).measurableSet).mpr
      filter_upwards [hξ] with z hz r i
      change F z.1 r i.castSucc - F z.1 r i.succ ≤ F z.2 r i.castSucc - F z.2 r i.succ
      cases r using Fin.lastCases with
      | last => simp [F]
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          have hz : (0 : Fin (k+1)).castSucc = 0 := Fin.ext rfl
          simp [F,hz]
        | succ r =>
          simp only [F,meshWithEndpoints_interior,←mul_sub]
          exact mul_le_mul_of_nonneg_left (hz r i) hd.le


end
end AggarwalHuang
