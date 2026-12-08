import AggarwalHuang.CompactSourceMixtureLimit
import AggarwalHuang.ObservationJointLawLift
import AggarwalHuang.NoWallBridgeMarginal
import AggarwalHuang.FreeBridgeEnvelope

/-!
# Lifting an actual Dyson source mixture to the complete free bridge

The observation coupling is lifted with its full joint law.  Thus a
source and a free path live on `closedChamber n × Block m`, and their
observed joint law is exactly the source law followed by the actual
Dyson transition kernel.  Uniform Dyson estimates consequently transfer
by integration without an additional coupling premise.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal ProbabilityTheory

noncomputable section

set_option maxHeartbeats 1000000

def dysonSourceKernel {n : ℕ} {t : ℝ} (ht : 0 < t) : Kernel (closedChamber n) (Fin n → ℝ) :=
  probKernel (dysonMotionLaw ht) (measurable_dysonMotionMeasure_source ht)

instance dysonSourceKernel_isMarkov {n : ℕ} {t : ℝ} (ht : 0 < t) :
    IsMarkovKernel (dysonSourceKernel (n:=n) ht) :=
  probKernel_isMarkov (dysonMotionLaw ht) (measurable_dysonMotionMeasure_source ht)

def dysonSourceJointLaw {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) : ProbabilityMeasure (closedChamber n × (Fin n → ℝ)) :=
  ⟨(R : Measure (closedChamber n)) ⊗ₘ dysonSourceKernel ht,inferInstance⟩

theorem dysonSourceJointLaw_fst {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) :
    (dysonSourceJointLaw ht R : Measure (closedChamber n × (Fin n → ℝ))).fst=(R : Measure (closedChamber n)) :=
  Measure.fst_compProd _ _

theorem dysonSourceJointLaw_snd {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) :
    (dysonSourceJointLaw ht R : Measure (closedChamber n × (Fin n → ℝ))).snd=
      (dysonSourceMixture ht R : Measure (Fin n → ℝ)) := by
  rw [dysonSourceJointLaw,ProbabilityMeasure.coe_mk,Measure.snd_compProd]
  rfl

theorem dysonSourceJointLaw_apply {n : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) {E : Set (closedChamber n × (Fin n → ℝ))}
    (hE : MeasurableSet E) :
    (dysonSourceJointLaw ht R : Measure (closedChamber n × (Fin n → ℝ))) E=
      ∫⁻ a, dysonMotionMeasure t a (Prod.mk a ⁻¹' E) ∂(R : Measure (closedChamber n)) :=
  Measure.compProd_apply hE

def dysonPathSource {n m : ℕ} (ω : closedChamber n × Block m) : Fin n → ℝ := ω.1.val

theorem measurable_dysonPathSource (n m : ℕ) : Measurable (dysonPathSource (n:=n) (m:=m)) :=
  measurable_subtype_coe.comp measurable_fst

/-- The source and the observed free path retain the complete actual
Dyson joint law.  The observation may include any specified scaling. -/
theorem exists_dysonMixture_freeBridge_observation_lift {n m : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (Obs : Block m → Fin n → ℝ) (hObs : Measurable Obs)
    (hLaw : (dysonSourceMixture ht R : Measure (Fin n → ℝ))=(freeOrderedBridgeMeasure x y).map Obs) :
    ∃ Q : ProbabilityMeasure (closedChamber n × Block m),
      (Q : Measure (closedChamber n × Block m)).fst=(R : Measure (closedChamber n)) ∧
      (Q : Measure (closedChamber n × Block m)).snd=freeOrderedBridgeMeasure x y ∧
      (Q : Measure (closedChamber n × Block m)).map (fun ω => (ω.1,Obs ω.2))=
        (dysonSourceJointLaw ht R : Measure (closedChamber n × (Fin n → ℝ))) := by
  haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure x y) := freeOrderedBridgeMeasure_isProbability hx hy
  let ξ := (dysonSourceJointLaw ht R : Measure (closedChamber n × (Fin n → ℝ)))
  have hL : ξ.fst=(R : Measure (closedChamber n)).map id := by
    rw [Measure.map_id]
    exact dysonSourceJointLaw_fst ht R
  have hR : ξ.snd=(freeOrderedBridgeMeasure x y).map Obs :=
    (dysonSourceJointLaw_snd ht R).trans hLaw
  obtain ⟨π,hπL,hπR,hπJoint⟩ := exists_coupling_map_observations_of_measurableDiagonal
    (isClosed_diagonal : IsClosed (diagonal (closedChamber n))).measurableSet
    (isClosed_diagonal : IsClosed (diagonal (Fin n → ℝ))).measurableSet
    measurable_id hObs hL hR
  have hProb : IsProbabilityMeasure π := ⟨by rw [←Measure.fst_univ,hπL,measure_univ]⟩
  exact ⟨⟨π,hProb⟩,hπL,hπR,hπJoint⟩

def scaledBridgeIncreasingSnapshot {m : ℕ} (a : ℝ) (τ : UnitTime) (p : Block m) : Fin (m+1) → ℝ :=
  fun i => a*bridgeIncreasingSnapshot τ p i

theorem continuous_scaledBridgeIncreasingSnapshot {m : ℕ} (a : ℝ) (τ : UnitTime) :
    Continuous (scaledBridgeIncreasingSnapshot (m:=m) a τ) :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp (continuous_bridgeIncreasingSnapshot τ))

theorem exists_dysonMixture_freeBridge_snapshot_lift {m : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber (m+1))) {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (a : ℝ) (τ : UnitTime)
    (hLaw : (dysonSourceMixture ht R : Measure (Fin (m+1) → ℝ))=
      (freeOrderedBridgeMeasure x y).map (scaledBridgeIncreasingSnapshot a τ)) :
    ∃ Q : ProbabilityMeasure (closedChamber (m+1) × Block m),
      (Q : Measure (closedChamber (m+1) × Block m)).fst=(R : Measure (closedChamber (m+1))) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).snd=freeOrderedBridgeMeasure x y ∧
      (Q : Measure (closedChamber (m+1) × Block m)).map
        (fun ω => (ω.1,scaledBridgeIncreasingSnapshot a τ ω.2))=
          (dysonSourceJointLaw ht R : Measure (closedChamber (m+1) × (Fin (m+1) → ℝ))) :=
  exists_dysonMixture_freeBridge_observation_lift ht R hx hy _
    (continuous_scaledBridgeIncreasingSnapshot a τ).measurable hLaw

theorem exists_dysonMixture_freeBridge_interior_lift {m : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber (m+1))) {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime} (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1)
    (hMix : (dysonSourceMixture ht R : Measure (Fin (m+1) → ℝ))=
      dysonBridgeMarginalMeasure τ (1-(τ:ℝ)) (blockReversedEndpoint x hx) (blockReversedEndpoint y hy)) :
    ∃ Q : ProbabilityMeasure (closedChamber (m+1) × Block m),
      (Q : Measure (closedChamber (m+1) × Block m)).fst=(R : Measure (closedChamber (m+1))) ∧
      (Q : Measure (closedChamber (m+1) × Block m)).snd=freeOrderedBridgeMeasure x y ∧
      (Q : Measure (closedChamber (m+1) × Block m)).map
        (fun ω => (ω.1,bridgeIncreasingSnapshot τ ω.2))=
          (dysonSourceJointLaw ht R : Measure (closedChamber (m+1) × (Fin (m+1) → ℝ))) := by
  have hObs : (freeOrderedBridgeMeasure x y).map (bridgeIncreasingSnapshot τ)=
      dysonBridgeMarginalMeasure τ (1-(τ:ℝ)) (blockReversedEndpoint x hx) (blockReversedEndpoint y hy) := by
    rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw hx hy]
    exact freeBrownianBlockLaw_map_increasingSnapshot hx hy hτ hτ'
  exact exists_dysonMixture_freeBridge_observation_lift ht R hx hy _
    (continuous_bridgeIncreasingSnapshot τ).measurable (hMix.trans hObs.symm)

theorem dysonMixturePathLift_ae_source {n m : ℕ}
    (Q : ProbabilityMeasure (closedChamber n × Block m)) (R : ProbabilityMeasure (closedChamber n))
    (hLeft : (Q : Measure (closedChamber n × Block m)).fst=(R : Measure (closedChamber n)))
    (P : closedChamber n → Prop) (hP : ∀ᵐ a ∂(R : Measure (closedChamber n)), P a) :
    ∀ᵐ ω ∂(Q : Measure (closedChamber n × Block m)), P ω.1 := by
  apply ae_of_ae_map measurable_fst.aemeasurable
  change ∀ᵐ a ∂(Q : Measure (closedChamber n × Block m)).fst,P a
  rwa [hLeft]

/-- Any source-uniform actual Dyson bad-event estimate transfers to the
joint source and full path solely through the proved joint-law identity. -/
theorem dysonMixturePathLift_badEvent_le {n m : ℕ} {t : ℝ} (ht : 0 < t)
    (R : ProbabilityMeasure (closedChamber n)) (Q : ProbabilityMeasure (closedChamber n × Block m))
    (Obs : Block m → Fin n → ℝ) (hObs : Measurable Obs)
    (hJoint : (Q : Measure (closedChamber n × Block m)).map (fun ω => (ω.1,Obs ω.2))=
      (dysonSourceJointLaw ht R : Measure (closedChamber n × (Fin n → ℝ))))
    {E : Set (closedChamber n × (Fin n → ℝ))} (hE : MeasurableSet E) {ε : ℝ≥0∞}
    (hBound : ∀ᵐ a ∂(R : Measure (closedChamber n)), dysonMotionMeasure t a (Prod.mk a ⁻¹' E) ≤ ε) :
    (Q : Measure (closedChamber n × Block m)) {ω | (ω.1,Obs ω.2)∈E} ≤ ε := by
  change (Q : Measure (closedChamber n × Block m)) ((fun ω => (ω.1,Obs ω.2)) ⁻¹' E) ≤ ε
  have hMeas : Measurable (fun ω : closedChamber n × Block m => (ω.1,Obs ω.2)) :=
    measurable_fst.prodMk (hObs.comp measurable_snd)
  rw [←Measure.map_apply (μ:=(Q : Measure (closedChamber n × Block m))) hMeas hE,hJoint,
    dysonSourceJointLaw_apply ht R hE]
  exact (lintegral_mono_ae hBound).trans_eq (by simp only [lintegral_const,measure_univ,mul_one])

end
end AggarwalHuang
