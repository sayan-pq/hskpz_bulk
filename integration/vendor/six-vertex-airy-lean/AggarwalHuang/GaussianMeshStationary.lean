import AggarwalHuang.GaussianMeshSupport
import Mathlib.Probability.Kernel.Invariance

/-!
# Stationarity of the finite Gaussian heat bath
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

private def gaussianMeshSplit {k n : ℕ} (j : Fin (k+1)) :
    GaussianMesh (k+1) n ≃ᵐ GaussianMesh k n × (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Fin (n+1) → ℝ) j).trans MeasurableEquiv.prodComm

private theorem gaussianMeshSplit_preserves_volume {k n : ℕ} (j : Fin (k+1)) :
    MeasurePreserving (gaussianMeshSplit (n := n) j) volume
      ((volume : Measure (GaussianMesh k n)).prod (volume : Measure (Fin (n+1) → ℝ))) :=
  Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ j)

private theorem gaussianMeshSplit_symm_at {k n : ℕ} (j : Fin (k+1))
    (z : GaussianMesh k n) (w : Fin (n+1) → ℝ) :
    (gaussianMeshSplit j).symm (z,w) j = w := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ => Fin (n+1) → ℝ) j).symm (w,z) j = w
  simp

private theorem gaussianMeshSplit_symm_offSite {k n : ℕ} (j : Fin (k+1))
    (z : GaussianMesh k n) (w : Fin (n+1) → ℝ) (i : Fin k) :
    (gaussianMeshSplit j).symm (z,w) (j.succAbove i) = z i := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ => Fin (n+1) → ℝ) j).symm (w,z)
    (j.succAbove i) = z i
  simp

private theorem gaussianMeshSplit_symm_update {k n : ℕ} (j : Fin (k+1))
    (z : GaussianMesh k n) (w v : Fin (n+1) → ℝ) :
    Function.update ((gaussianMeshSplit j).symm (z,w)) j v = (gaussianMeshSplit j).symm (z,v) := by
  apply funext
  rw [j.forall_iff_succAbove]
  constructor
  · rw [Function.update_self,gaussianMeshSplit_symm_at]
  · intro i
    rw [Function.update_of_ne (Fin.succAbove_ne j i),gaussianMeshSplit_symm_offSite,
      gaussianMeshSplit_symm_offSite]

private theorem gaussianMeshSplit_symm_inRegion {k n : ℕ} (j : Fin (k+1))
    (f : Fin (k+1) → Option ℝ) (z : GaussianMesh k n) (w : Fin (n+1) → ℝ) :
    (gaussianMeshSplit j).symm (z,w) ∈ gaussianMeshRegion f ↔
      w ∈ lowerMidpointRegion (f j) ∧ ∀ i : Fin k, z i ∈ lowerMidpointRegion (f (j.succAbove i)) := by
  change (∀ i, (gaussianMeshSplit j).symm (z,w) i ∈ lowerMidpointRegion (f i)) ↔ _
  rw [j.forall_iff_succAbove]
  simp only [gaussianMeshSplit_symm_at,gaussianMeshSplit_symm_offSite]

/-- The mesh expectation depends on an integrand only through its conditional one-site integrals. -/
private theorem oneWallBridgeMeshLaw_lintegral_eq_of_site {k n : ℕ}
    (x y : Fin (n+1) → ℝ) (f : Fin (k+1) → Option ℝ) (j : Fin (k+1))
    {g h : GaussianMesh (k+1) n → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    (hSite : ∀ a : GaussianMesh k n,
      let R := (gaussianMeshSplit j).symm
      let m := gaussianMeshMidpointMean x y j (R (a,0))
      let μ := lowerMidpointLaw m (gaussianMeshMidpointVariance (k+1)) (f j)
      (∫⁻ w, g (R (a,w)) ∂μ) = ∫⁻ w, h (R (a,w)) ∂μ) :
    (∫⁻ z, g z ∂oneWallBridgeMeshLaw x y f) =
      ∫⁻ z, h z ∂oneWallBridgeMeshLaw x y f := by
  let E := gaussianMeshSplit (n := n) j
  let V : Measure (GaussianMesh (k+1) n) := volume
  let O : Measure (GaussianMesh k n) := volume
  let W : Measure (Fin (n+1) → ℝ) := volume
  let R := gaussianMeshRegion (n := n) f
  let d (z : GaussianMesh (k+1) n) := ENNReal.ofReal (independentBridgeMeshDensity x y z)
  have hR : MeasurableSet R := (isOpen_gaussianMeshRegion f).measurableSet
  have hd : Measurable d := (measurable_independentBridgeMeshDensity x y).ennreal_ofReal
  have hE : MeasurePreserving E.symm (O.prod W) V :=
    (gaussianMeshSplit_preserves_volume j).symm _
  change (∫⁻ z, g z ∂((V.withDensity d)[|R])) = ∫⁻ z, h z ∂((V.withDensity d)[|R])
  simp only [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul]
  congr 1
  rw [restrict_withDensity hR,← withDensity_indicator hR,
    lintegral_withDensity_eq_lintegral_mul _ (hd.indicator hR) hg,
    lintegral_withDensity_eq_lintegral_mul _ (hd.indicator hR) hh]
  change (∫⁻ z, (R.indicator d * g) z ∂V) = ∫⁻ z, (R.indicator d * h) z ∂V
  rw [← hE.lintegral_comp ((hd.indicator hR).mul hg),
    ← hE.lintegral_comp ((hd.indicator hR).mul hh)]
  simp only [Pi.mul_apply]
  rw [lintegral_prod (fun p => R.indicator d (E.symm p) * g (E.symm p))
      (((hd.indicator hR).mul hg).comp E.symm.measurable).aemeasurable,
    lintegral_prod (fun p => R.indicator d (E.symm p) * h (E.symm p))
      (((hd.indicator hR).mul hh).comp E.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro a
  let z := E.symm (a,0)
  let m := gaussianMeshMidpointMean x y j z
  let v := gaussianMeshMidpointVariance (k+1)
  let b (w : Fin (n+1) → ℝ) := ENNReal.ofReal (midpointDensity m v w)
  let c := ENNReal.ofReal (gaussianMeshOffSiteDensity x y j z)
  let B := lowerMidpointRegion (n := n+1) (f j)
  let ν := independentMidpointLaw m v
  have hb : Measurable b := (measurable_midpointDensity _ _).ennreal_ofReal
  have hB : MeasurableSet B := measurableSet_lowerMidpointRegion _
  have hν : ν = W.withDensity b := independentMidpointLaw_eq_withDensity _ (gaussianMeshMidpointVariance_ne_zero _)
  have hE₁ (w : Fin (n+1) → ℝ) : E.symm (a,w) = Function.update z j w :=
    (gaussianMeshSplit_symm_update j a 0 w).symm
  have hd₁ (w : Fin (n+1) → ℝ) : d (E.symm (a,w)) = c * b w := by
    dsimp only [d,c,b,z,m,v]
    rw [hE₁,independentBridgeMeshDensity_oneSite,ENNReal.ofReal_mul
      (gaussianMeshOffSiteDensity_pos _ _ _ _).le]
  by_cases hA : ∀ i : Fin k, a i ∈ lowerMidpointRegion (f (j.succAbove i))
  · have he (w : Fin (n+1) → ℝ) : R.indicator d (E.symm (a,w)) = c * B.indicator b w := by
      by_cases hw : w ∈ B
      · have hR' : E.symm (a,w) ∈ R := (gaussianMeshSplit_symm_inRegion j f a w).mpr ⟨hw,hA⟩
        rw [indicator_of_mem hR',indicator_of_mem hw,hd₁]
      · have hR' : E.symm (a,w) ∉ R := fun he => hw ((gaussianMeshSplit_symm_inRegion j f a w).mp he).1
        rw [indicator_of_notMem hR',indicator_of_notMem hw,mul_zero]
    have hInt (q : GaussianMesh (k+1) n → ℝ≥0∞) (hq : Measurable q) :
        (∫⁻ w, R.indicator d (E.symm (a,w)) * q (E.symm (a,w)) ∂W) =
        c * (ν B * (∫⁻ w, q (E.symm (a,w)) ∂lowerMidpointLaw m v (f j))) := by
      have hq' : Measurable (fun w => q (E.symm (a,w))) :=
        hq.comp (E.symm.measurable.comp measurable_prodMk_left)
      letI : IsProbabilityMeasure ν := independentMidpointLaw_isProbability m v
      let hprob := lowerMidpointLaw_isProbability m (gaussianMeshMidpointVariance_ne_zero (k+1)) (f j)
      have hnz : ν B ≠ 0 := by
        intro hc
        have hU := hprob.measure_univ
        change (ν[|B]) univ = 1 at hU
        rw [cond_apply' MeasurableSet.univ,inter_univ,hc,mul_zero] at hU
        exact zero_ne_one hU
      simp_rw [he,mul_assoc]
      let fB (w : Fin (n + 1) → ℝ) := B.indicator b w * q (E.symm (a,w))
      have hfB : Measurable fB := (hb.indicator hB).mul hq'
      change (∫⁻ w, c * fB w ∂W) = _
      rw [lintegral_const_mul c hfB]
      congr 1
      change (∫⁻ w, (B.indicator b * (fun w => q (E.symm (a,w)))) w ∂W) = _
      rw [← lintegral_withDensity_eq_lintegral_mul _ (hb.indicator hB) hq',withDensity_indicator hB,
        ← restrict_withDensity hB,← hν]
      change (∫⁻ w, q (E.symm (a,w)) ∂ν.restrict B) =
        ν B * (∫⁻ w, q (E.symm (a,w)) ∂(ν[|B]))
      rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
        ENNReal.mul_inv_cancel hnz (measure_ne_top _ _),one_mul]
    rw [hInt g hg,hInt h hh,hSite a]
  · have he (w : Fin (n+1) → ℝ) : R.indicator d (E.symm (a,w)) = 0 := by
      apply indicator_of_notMem
      intro hw
      exact hA ((gaussianMeshSplit_symm_inRegion j f a w).mp hw).2
    simp only [he,zero_mul,lintegral_zero]

/-- The finite ordered bridge density is invariant under its exact Gaussian one-site update. -/
theorem gaussianMeshOneSiteKernel_invariant {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (f : Fin k → Option ℝ) (j : Fin k) :
    (gaussianMeshOneSiteKernel x y j (f j)).Invariant (oneWallBridgeMeshLaw x y f) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    let K := gaussianMeshOneSiteKernel x y j (f j)
    let μ := oneWallBridgeMeshLaw x y f
    refine Measure.ext fun A hA => ?_
    change (μ.bind K) A = μ A
    rw [Measure.bind_apply hA K.aemeasurable,← lintegral_indicator_one hA]
    apply oneWallBridgeMeshLaw_lintegral_eq_of_site x y f j (K.measurable_coe hA)
      (measurable_const.indicator hA)
    intro a
    let E := gaussianMeshSplit (n := n) j
    let z := E.symm (a,0)
    let m := gaussianMeshMidpointMean x y j z
    let P := lowerMidpointLaw m (gaussianMeshMidpointVariance (k+1)) (f j)
    have hK (w : Fin (n+1) → ℝ) : K (E.symm (a,w)) =
        P.map (fun v => E.symm (a,v)) := by
      have hE (w : Fin (n+1) → ℝ) : E.symm (a,w) = Function.update z j w :=
        (gaussianMeshSplit_symm_update j a 0 w).symm
      rw [show K = gaussianMeshOneSiteKernel x y j (f j) from rfl,
        gaussianMeshOneSiteKernel_apply,hE,gaussianMeshMidpointMean_update_self]
      congr 1
      funext v
      rw [← hE,gaussianMeshSplit_symm_update]
    change (∫⁻ w, K (E.symm (a,w)) A ∂P) =
      ∫⁻ w, A.indicator (fun _ => (1 : ℝ≥0∞)) (E.symm (a,w)) ∂P
    have hU : Measurable (fun w : Fin (n+1) → ℝ => E.symm (a,w)) :=
      E.symm.measurable.comp measurable_prodMk_left
    letI : IsProbabilityMeasure P :=
      lowerMidpointLaw_isProbability m (gaussianMeshMidpointVariance_ne_zero _) _
    simp_rw [hK,Measure.map_apply hU hA,← indicator_comp_right]
    rw [lintegral_const,measure_univ,mul_one]
    change P ((fun w => E.symm (a,w)) ⁻¹' A) =
      ∫⁻ w, ((fun w => E.symm (a,w)) ⁻¹' A).indicator 1 w ∂P
    rw [lintegral_indicator_one (hU hA)]

end
end AggarwalHuang
