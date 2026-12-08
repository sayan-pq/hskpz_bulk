import AggarwalHuang.HermitePhysicalCutGeometry
import AggarwalHuang.FiniteSegmentResampling
import AggarwalHuang.GibbsTestContinuity
import SixVertexJams.HermitianDysonBridge

/-!
# Finite Hermitian bridges satisfy the physical Brownian Gibbs tests

The cut is inside the affine part of the physical time parametrization.
Only ranks present in the finite bridge enter the resampling test.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped Topology ENNReal BoundedContinuousFunction ProbabilityTheory

noncomputable section

private theorem sFinite_of_finiteMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : SFinite μ := inferInstance

set_option maxHeartbeats 800000 in
theorem integral_physicalEdgeEnsembleLaw_eq_gibbsTestAverage
    {n k m : ℕ} (hk : k+m+1<n) {a b : ℝ} (hab : a<b)
    (hClip : ∀ t ∈ Icc a b, |hermiteEdgeStep n*t| ≤ 1/2)
    (I : Finset (ExteriorIndex k m a b))
    (hI : ∀ i : I, i.val.val.1<n)
    (hIC : ∀ i : I, |hermiteEdgeStep n*i.val.val.2|≤1/2)
    (ψ : ((I → ℝ) × Block m) →ᵇ ℝ) :
    (∫ L, ψ (exteriorEvaluations I L,extractBlock a b k m L)
      ∂(physicalEdgeEnsembleLaw n : Measure Ensemble)) =
      ∫ L, gibbsTestAverage 1 I ψ L ∂(physicalEdgeEnsembleLaw n : Measure Ensemble) := by
  have hn : 0 < n := by omega
  let h := hermiteEdgeStep n
  let c := physicalEdgeHeightScale n
  let v := physicalEdgeHeightOffset n
  let A := physicalBridgeTime h a
  let B := physicalBridgeTime h b
  let d := (B : ℝ)-A
  have hc : 0 < c := physicalEdgeHeightScale_pos hn
  have ha := hClip a ⟨le_rfl,hab.le⟩
  have hb := hClip b ⟨hab.le,le_rfl⟩
  have hab' : A < B := physicalBridgeTime_strictMono_of_unclipped (hermiteEdgeStep_pos hn) hab ha hb
  have hd : 0 < d := sub_pos.mpr hab'
  have hdEq : d = (h/2)*(b-a) := by
    change ((physicalBridgeTime h b : ℝ) - (physicalBridgeTime h a : ℝ)) = _
    rw [physicalBridgeTime_affine hb,physicalBridgeTime_affine ha]
    ring
  have hdiff : c*Real.sqrt d = Real.sqrt (b-a) := by
    apply (sq_eq_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt (sub_nonneg.mpr hab.le),hdEq,← mul_assoc]
    rw [show c^2*(h/2) = 1 from physicalEdgeHeightScale_sq_mul_step hn,one_mul]
  let μ := hermitianBridgeFamilyMeasure n
  let O := bridgeFamilyExterior (n := n) A B
  let P := bridgeFamilyInterior (n := n) A B hab'.le
  let T := ExteriorBridgeFamily n × BridgeFamily n
  let Z (p : BridgeFamily n) : T := (O p,P p)
  let ν := μ.map O
  let κ := strictSegmentKernel (n := n) d
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  letI : SFinite ν := sFinite_of_finiteMeasure ν
  have hZ : Measurable Z := ((continuous_bridgeFamilyExterior A B).prodMk
    (continuous_bridgeFamilyInterior A B hab'.le)).measurable
  have hCut : μ.map Z = ν ⊗ₘ κ := by
    dsimp only [μ,ν,Z,O,P,κ,d]
    rw [hermitianBridgeFamilyMeasure_eq_zeroClosedBridgeMeasure]
    exact closedBridgeLaw_map_cut_eq_compProd (zeroChamberPoint n) (zeroChamberPoint n)
      hab' (physicalBridgeTime_interior h a).1 (physicalBridgeTime_interior h b).2
  let E (w : T) := physicalExteriorFromCut I hI w.1 w.2
  let S (w : T) := affineSegmentEnsemble a b c v w.2
  let pick := consecutiveRankEmbedding k (by omega : k+m<n)
  let own (p : BridgeFamily n) : Block m := fun i => p (pick i)
  let J (w : T) := ψ (E w,affineResampledBlock c v (own w.2))
  let K (w : T) := ∫ z, ψ (E w,z) ∂avoidanceBlockMeasure 1 a b k m (S w)
  have hE : Measurable E := measurable_physicalExteriorFromCut I hI
  have hS : Measurable S := (continuous_affineSegmentEnsemble a b c v).measurable.comp measurable_snd
  have hOwn : Measurable own := Measurable.of_eval fun i => measurable_pi_apply (pick i)
  have hJ : Measurable J := ψ.continuous.measurable.comp
    (hE.prodMk ((measurable_affineResampledBlock m c v).comp (hOwn.comp measurable_snd)))
  have hK : Measurable K := by
    have hF : Measurable (fun q : T × Block m => ψ (E q.1,q.2)) :=
      ψ.continuous.measurable.comp ((hE.comp measurable_fst).prodMk measurable_snd)
    exact (hF.stronglyMeasurable.integral_kernel_prod_right'
      (κ := (avoidanceKernel 1 a b k m).comap S hS)).measurable
  have hKB (w : T) : ‖K w‖ ≤ ‖ψ‖ := by
    let σ := avoidanceBlockMeasure 1 a b k m (S w)
    have hσ : σ univ ≤ 1 := normalizedRestriction_univ_le_one
      (blockBridgeMeasure 1 a b k m (S w)) {z | AcceptsBlock a b k m (S w) z}
    letI : IsFiniteMeasure σ := ⟨hσ.trans_lt ENNReal.one_lt_top⟩
    have hσR : (σ univ).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hσ
    refine (norm_integral_le_of_norm_le_const (μ := σ)
      (f := fun z => ψ (E w,z)) (ae_of_all _ fun z => ψ.norm_coe_le_norm _)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg ψ) hσR
  have hJZ (p : BridgeFamily n) :
      ψ (exteriorEvaluations I (physicalEdgeEnsemble n p),
        extractBlock a b k m (physicalEdgeEnsemble n p)) = J (Z p) := by
    have hEval := physicalExteriorFromCut_eval hn hab hClip hab'.le hI hIC p
    change E (Z p) = exteriorEvaluations I (physicalEdgeEnsemble n p) at hEval
    unfold J
    rw [hEval]
    congr 1
    congr 1
    funext i
    ext s
    have hj : k+i.val < n := by have := i.isLt; omega
    have h₁ := affineSegmentEnsemble_eq_physicalEdgeEnsemble_on_cut hab hClip hab'.le p hj s
    have h₂ := affineSegmentEnsemble_apply_physical hab c v (P p) hj s
    exact h₁.symm.trans h₂
  have hKZ (p : BridgeFamily n) :
      gibbsTestAverage 1 I ψ (physicalEdgeEnsemble n p) = K (Z p) := by
    have hEval := physicalExteriorFromCut_eval hn hab hClip hab'.le hI hIC p
    change E (Z p) = exteriorEvaluations I (physicalEdgeEnsemble n p) at hEval
    have hAvoid : avoidanceBlockMeasure 1 a b k m (S (Z p)) =
        avoidanceBlockMeasure 1 a b k m (physicalEdgeEnsemble n p) :=
      avoidanceBlockMeasure_eq_of_local_agreement fun j hj s =>
        affineSegmentEnsemble_eq_physicalEdgeEnsemble_on_cut hab hClip hab'.le p (hj.trans_lt hk) s
    unfold K gibbsTestAverage
    rw [hEval,hAvoid]
  have hCutI (F : T → ℝ) (hF : Measurable F) (hBnd : ∀ w, ‖F w‖≤‖ψ‖) :
      (∫ p, F (Z p) ∂μ) = ∫ o, (∫ z, F (o,z) ∂κ o) ∂ν := by
    have hFI : Integrable F (ν ⊗ₘ κ) :=
      (integrable_const ‖ψ‖).mono' hF.aestronglyMeasurable (ae_of_all _ hBnd)
    rw [← integral_map hZ.aemeasurable hF.aestronglyMeasurable,hCut,Measure.integral_compProd hFI]
  have hPre : Measurable (fun L : Ensemble => ψ (exteriorEvaluations I L,extractBlock a b k m L)) :=
    (ψ.continuous.comp ((continuous_exteriorEvaluations I).prodMk
      (continuous_extractBlock a b k m))).measurable
  have hPhys := (continuous_physicalEdgeEnsemble n).measurable
  change (∫ L, ψ (exteriorEvaluations I L,extractBlock a b k m L) ∂μ.map (physicalEdgeEnsemble n)) =
    ∫ L, gibbsTestAverage 1 I ψ L ∂μ.map (physicalEdgeEnsemble n)
  rw [integral_map hPhys.aemeasurable hPre.aestronglyMeasurable,
    integral_map hPhys.aemeasurable (measurable_gibbsTestAverage 1 I ψ).aestronglyMeasurable]
  simp_rw [hJZ,hKZ]
  rw [hCutI J hJ (fun w => ψ.norm_coe_le_norm _),hCutI K hK hKB]
  apply integral_congr_ae
  refine ae_of_all _ fun o => ?_
  have hEo : Measurable (physicalExteriorFromCut I hI o) :=
    hE.comp (measurable_const.prodMk measurable_id)
  exact integral_strictSegmentKernel_resampleBlock hk hab hc hdiff (v := v) o hEo
    (physicalExteriorFromCut_replaceSubset hI (by omega) o)
    ψ.continuous.measurable (norm_nonneg ψ) ψ.norm_coe_le_norm

end

end AggarwalHuang
