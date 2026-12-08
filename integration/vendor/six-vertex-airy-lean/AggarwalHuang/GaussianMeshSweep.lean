import AggarwalHuang.GaussianMeshSupport
import AggarwalHuang.KernelCesaro
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# A full sweep of Gaussian mesh updates
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

/-- Compose updates, with the first update in the list applied last. -/
def meshSweep {I X : Type*} [MeasurableSpace X] (K : I → Kernel X X) :
    List I → Kernel X X
  | [] => Kernel.id
  | i :: L => K i ∘ₖ meshSweep K L

instance meshSweep_isMarkov {I X : Type*} [MeasurableSpace X] (K : I → Kernel X X)
    [∀ i, IsMarkovKernel (K i)] (L : List I) : IsMarkovKernel (meshSweep K L) := by
  induction L with
  | nil => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | cons i L ih =>
    letI := ih
    exact inferInstanceAs (IsMarkovKernel (K i ∘ₖ meshSweep K L))

theorem meshSweep_invariant {I X : Type*} [MeasurableSpace X] (K : I → Kernel X X)
    {μ : Measure X} (h : ∀ i, (K i).Invariant μ) (L : List I) :
    (meshSweep K L).Invariant μ := by
  induction L with
  | nil => exact Measure.id_comp
  | cons i L ih => exact (h i).comp ih

theorem continuous_meshSweep {I X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : I → Kernel X X) [∀ i, IsMarkovKernel (K i)]
    (hK : ∀ i, Continuous (probKernelAt (K i))) (L : List I) :
    Continuous (probKernelAt (meshSweep K L)) := by
  induction L with
  | nil => exact continuous_diracProba
  | cons i L ih =>
    have h := (continuous_probKernelStep (K i) (hK i)).comp ih
    convert h using 1
    funext x
    apply Subtype.ext
    rfl

private theorem meshSweep_ac {I X : Type*} [MeasurableSpace X]
    (K R : I → Kernel X X) (h : ∀ i x, R i x ≪ K i x) (L : List I) (x : X) :
    meshSweep R L x ≪ meshSweep K L x := by
  induction L with
  | nil => exact Measure.AbsolutelyContinuous.rfl
  | cons i L ih =>
    simp only [meshSweep,Kernel.comp_apply]
    exact ih.comp (ae_of_all _ (h i))

private theorem volumeRestrict_ac_lowerMidpoint {n : ℕ} {v : NNReal} (hv : v ≠ 0)
    (m : Fin (n+1) → ℝ) (l : Option ℝ) :
    (volume : Measure (Fin (n+1) → ℝ)).restrict (lowerMidpointRegion l) ≪ lowerMidpointLaw m v l := by
  let V : Measure (Fin (n+1) → ℝ) := volume
  let B := lowerMidpointRegion (n := n+1) l
  let d (w : Fin (n+1) → ℝ) := ENNReal.ofReal (midpointDensity m v w)
  let ν := independentMidpointLaw m v
  letI : IsProbabilityMeasure ν := independentMidpointLaw_isProbability m v
  have hν : ν = V.withDensity d := independentMidpointLaw_eq_withDensity _ hv
  have hd : Measurable d := (measurable_midpointDensity _ _).ennreal_ofReal
  have hpos (w : Fin (n+1) → ℝ) : d w ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr _).ne'
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ hv
  refine Measure.AbsolutelyContinuous.mk fun S hS hNull => ?_
  change (ν[|B]) S = 0 at hNull
  rw [ProbabilityTheory.cond,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hNull
  have hi : (ν B)⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne'
  have hN := hNull.resolve_left hi
  rw [hν,restrict_withDensity (measurableSet_lowerMidpointRegion _),
    withDensity_apply _ hS,lintegral_eq_zero_iff hd] at hN
  have hFalse : ∀ᵐ w ∂(V.restrict B).restrict S, False :=
    hN.mono fun w hw => hpos w hw
  exact ae_restrict_eq_bot.mp (eventually_false_iff_eq_bot.mp hFalse)

private theorem lowerMidpoint_ac_volumeRestrict {n : ℕ} {v : NNReal} (hv : v ≠ 0)
    (m : Fin (n+1) → ℝ) (l : Option ℝ) :
    lowerMidpointLaw m v l ≪ (volume : Measure (Fin (n+1) → ℝ)).restrict (lowerMidpointRegion l) := by
  rw [lowerMidpointLaw,ProbabilityTheory.cond,independentMidpointLaw_eq_withDensity _ hv,
    restrict_withDensity (measurableSet_lowerMidpointRegion _)]
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

private theorem map_measurable_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (h : μ ≪ ν) {F : X → Y} (hF : Measurable F) :
    μ.map F ≪ ν.map F := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hn => ?_
  rw [Measure.map_apply hF hS] at hn ⊢
  exact h hn

private theorem gaussianMeshReferenceSiteLaw_isProbability {k n : ℕ} (f : Fin k → Option ℝ)
    (j : Fin k) : IsProbabilityMeasure
      (lowerMidpointLaw (0 : Fin (n+1) → ℝ) (gaussianMeshMidpointVariance k) (f j)) :=
  lowerMidpointLaw_isProbability _ (gaussianMeshMidpointVariance_ne_zero k) _

private abbrev gaussianMeshReferenceSiteLaw {k n : ℕ} (f : Fin k → Option ℝ)
    (j : Fin k) : Measure (Fin (n+1) → ℝ) :=
  lowerMidpointLaw 0 (gaussianMeshMidpointVariance k) (f j)

private def gaussianMeshReset {k n : ℕ} (j : Fin k) (ν : Measure (Fin (n+1) → ℝ))
    [IsProbabilityMeasure ν] : Kernel (GaussianMesh k n) (GaussianMesh k n) :=
  (Kernel.id.prod (Kernel.const (GaussianMesh k n) ν)).map (fun p => Function.update p.1 j p.2)

private theorem gaussianMeshReset_apply {k n : ℕ} (j : Fin k) (ν : Measure (Fin (n+1) → ℝ))
    [IsProbabilityMeasure ν] (z : GaussianMesh k n) :
    gaussianMeshReset j ν z = ν.map (Function.update z j) := by
  rw [gaussianMeshReset,Kernel.map_apply (Kernel.id.prod _) (continuous_gaussianMeshUpdate j).measurable,
    Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (continuous_gaussianMeshUpdate j).measurable measurable_prodMk_left]
  rfl

private theorem gaussianMeshReset_ac {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (f : Fin k → Option ℝ) (j : Fin k) (z : GaussianMesh k n) :
    letI := gaussianMeshReferenceSiteLaw_isProbability (n := n) f j
    gaussianMeshReset j (gaussianMeshReferenceSiteLaw f j) z ≪
      gaussianMeshOneSiteKernel x y j (f j) z := by
  let hv := gaussianMeshMidpointVariance_ne_zero k
  rw [gaussianMeshReset_apply,gaussianMeshOneSiteKernel_apply]
  exact map_measurable_ac
    ((lowerMidpoint_ac_volumeRestrict hv _ _).trans (volumeRestrict_ac_lowerMidpoint hv _ _))
    ((continuous_gaussianMeshUpdate j).comp (continuous_const.prodMk continuous_id)).measurable

private theorem gaussianMeshReset_pi {k n : ℕ} (j : Fin k) (ν : Measure (Fin (n+1) → ℝ))
    [IsProbabilityMeasure ν] (μ : Fin k → Measure (Fin (n+1) → ℝ))
    [∀ i, IsProbabilityMeasure (μ i)] :
    gaussianMeshReset j ν ∘ₘ Measure.pi μ = Measure.pi (Function.update μ j ν) := by
  classical
  letI (i : Fin k) : IsProbabilityMeasure (Function.update μ j ν i) := by
    by_cases hi : i = j
    · subst i; simpa only [Function.update_self] using (inferInstance : IsProbabilityMeasure ν)
    · rw [Function.update_of_ne hi]
      infer_instance
  symm
  apply Measure.pi_eq
  intro D hD
  let E := Set.univ.pi (Function.update D j univ)
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun i => by
    by_cases hi : i = j
    · subst i
      rw [Function.update_self]
      exact MeasurableSet.univ
    · simpa only [Function.update_of_ne hi] using hD i
  have hUpdate (z : GaussianMesh k n) :
      (Function.update z j) ⁻¹' (Set.univ.pi D) = if z ∈ E then D j else ∅ := by
    ext w
    have he : Function.update z j w ∈ Set.univ.pi D ↔ w ∈ D j ∧ z ∈ E := by
      simp only [Set.mem_univ_pi,E]
      constructor
      · intro h
        refine ⟨by simpa only [Function.update_self] using h j,fun i => ?_⟩
        by_cases hi : i = j
        · subst i
          rw [Function.update_self]
          exact Set.mem_univ _
        · simpa only [Function.update_of_ne hi] using h i
      · rintro ⟨h₁,h₂⟩ i
        by_cases hi : i = j
        · subst i
          simpa only [Function.update_self] using h₁
        · simpa only [Function.update_of_ne hi] using h₂ i
    by_cases hz : z ∈ E <;> simp [he,hz]
  have hU (z : GaussianMesh k n) : Measurable (Function.update z j) :=
    ((continuous_gaussianMeshUpdate j).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.bind_apply (MeasurableSet.univ_pi hD) (Kernel.aemeasurable _)]
  simp_rw [gaussianMeshReset_apply,Measure.map_apply (hU _) (MeasurableSet.univ_pi hD),hUpdate]
  have he (z : GaussianMesh k n) : ν (if z ∈ E then D j else ∅) =
      E.indicator (fun _ => ν (D j)) z := by by_cases hz : z ∈ E <;> simp [hz]
  simp_rw [he]
  rw [lintegral_indicator_const hE]
  change ν (D j) * (Measure.pi μ) (Set.univ.pi (Function.update D j univ)) = _
  rw [Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [Function.update_self,measure_univ,mul_one]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hij := (Finset.mem_erase.mp hi).1
  simp only [Function.update_of_ne hij]

private theorem pi_dirac_eq_dirac {k n : ℕ} (z : GaussianMesh k n) :
    Measure.pi (fun j => Measure.dirac (z j)) = Measure.dirac z := by
  apply Measure.pi_eq
  intro S hS
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hS)]
  by_cases hz : z ∈ Set.univ.pi S
  · simp only [Set.mem_univ_pi] at hz
    simp [hz,Measure.dirac_apply' _ (hS _)]
  · obtain ⟨j,hj⟩ : ∃ j, z j ∉ S j := by
      by_contra! h
      exact hz (Set.mem_univ_pi.mpr h)
    rw [indicator_of_notMem hz]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Measure.dirac_apply' _ (hS j),indicator_of_notMem hj]

private theorem gaussianMeshReset_sweep {k n : ℕ} (f : Fin k → Option ℝ)
    (L : List (Fin k)) (z : GaussianMesh k n) :
    letI (j : Fin k) := gaussianMeshReferenceSiteLaw_isProbability (n := n) f j
    let ν (j : Fin k) := gaussianMeshReferenceSiteLaw (n := n) f j
    meshSweep (fun j => gaussianMeshReset j (ν j)) L z =
      Measure.pi (fun j => if j ∈ L then ν j else Measure.dirac (z j)) := by
  letI (j : Fin k) := gaussianMeshReferenceSiteLaw_isProbability (n := n) f j
  let ν (j : Fin k) := gaussianMeshReferenceSiteLaw (n := n) f j
  induction L with
  | nil => simp only [meshSweep,Kernel.id_apply,List.not_mem_nil,if_false,pi_dirac_eq_dirac]
  | cons i L ih =>
    let μ (j : Fin k) := if j ∈ L then ν j else Measure.dirac (z j)
    letI (j : Fin k) : IsProbabilityMeasure (μ j) := by
      dsimp only [μ]
      split <;> infer_instance
    simp only [meshSweep,Kernel.comp_apply,ih]
    rw [gaussianMeshReset_pi]
    congr 1
    funext j
    by_cases hij : j = i
    · subst j
      simp only [Function.update_self,List.mem_cons_self,if_true]
    · simp only [Function.update_of_ne hij,List.mem_cons,hij,false_or]

private theorem fin_pi_ac_of_site {E : Type*} [MeasurableSpace E] :
    ∀ {k : ℕ} (μ ν : Fin k → Measure E) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
    (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty μ,Measure.pi_of_empty ν]
  | k+1, μ, ν, _, _, h => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => E) 0).symm
    have hμ := (measurePreserving_piFinSuccAbove μ 0).symm e.symm
    have hν := (measurePreserving_piFinSuccAbove ν 0).symm e.symm
    rw [← hμ.map_eq,← hν.map_eq]
    apply e.measurableEmbedding.absolutelyContinuous_map
    exact (h 0).prod (fin_pi_ac_of_site _ _ fun i => h _)

private theorem oneWallBridgeMeshLaw_ac_reference {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (f : Fin k → Option ℝ) :
    oneWallBridgeMeshLaw x y f ≪ Measure.pi (gaussianMeshReferenceSiteLaw f) := by
  let R := gaussianMeshRegion (n := n) f
  letI (j : Fin k) := gaussianMeshReferenceSiteLaw_isProbability (n := n) f j
  have hR : R = Set.univ.pi (fun j => lowerMidpointRegion (f j)) := by
    ext z
    exact Set.mem_univ_pi.symm
  have hA : oneWallBridgeMeshLaw x y f ≪ volume.restrict R := by
    change ((volume.withDensity (fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z)))[|R]) ≪ _
    rw [ProbabilityTheory.cond,restrict_withDensity (isOpen_gaussianMeshRegion f).measurableSet]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  apply hA.trans
  rw [hR]
  change (Measure.pi (fun _ : Fin k => (volume : Measure (Fin (n+1) → ℝ)))).restrict _ ≪ _
  rw [Measure.restrict_pi_pi]
  exact fin_pi_ac_of_site _ _ fun j =>
    volumeRestrict_ac_lowerMidpoint (gaussianMeshMidpointVariance_ne_zero k) 0 (f j)

/-- A sweep through all interior sites is positive on every non-null event of the mesh law. -/
theorem oneWallBridgeMeshLaw_ac_fullSweep {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (f : Fin k → Option ℝ) (L : List (Fin k)) (hL : ∀ i, i ∈ L) (z : GaussianMesh k n) :
    oneWallBridgeMeshLaw x y f ≪ meshSweep (fun j => gaussianMeshOneSiteKernel x y j (f j)) L z := by
  letI (j : Fin k) := gaussianMeshReferenceSiteLaw_isProbability (n := n) f j
  let ν (j : Fin k) := gaussianMeshReferenceSiteLaw (n := n) f j
  have hR := gaussianMeshReset_sweep (n := n) f L z
  dsimp only at hR
  simp only [hL,if_true] at hR
  apply (oneWallBridgeMeshLaw_ac_reference x y f).trans
  rw [← hR]
  exact meshSweep_ac _ _ (gaussianMeshReset_ac x y f) L z

end
end AggarwalHuang
