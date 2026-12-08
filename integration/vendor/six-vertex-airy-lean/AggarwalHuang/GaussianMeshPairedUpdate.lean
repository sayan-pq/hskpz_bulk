import AggarwalHuang.GaussianMeshSupport
import AggarwalHuang.KernelCesaro

/-!
# Ordered couplings of individual Gaussian mesh updates
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

/-- The inter-rank gaps in the right mesh dominate the corresponding gaps in the left mesh. -/
def gaussianMeshGapOrder {k n : ℕ} : Set (GaussianMesh k n × GaussianMesh k n) :=
  {p | ∀ j : Fin k, Antitone fun i => p.2 j i - p.1 j i}

theorem isClosed_gaussianMeshGapOrder {k n : ℕ} :
    IsClosed (gaussianMeshGapOrder (k := k) (n := n)) := by
  have h : gaussianMeshGapOrder (k := k) (n := n) =
      ⋂ j : Fin k, ⋂ i : Fin (n+1), ⋂ l : Fin (n+1), ⋂ (_ : i ≤ l),
      {p : GaussianMesh k n × GaussianMesh k n | p.2 j l - p.1 j l ≤ p.2 j i - p.1 j i} := by
    ext p
    simp [gaussianMeshGapOrder,Antitone]
  rw [h]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro l
  apply isClosed_iInter
  intro hil
  apply isClosed_le <;> fun_prop

/-- Compare internal gaps and the bottom clearance above the two floors, when both exist. -/
def gaussianMeshGapOrderWithFloors {k n : ℕ} (f g : Fin k → Option ℝ) :
    Set (GaussianMesh k n × GaussianMesh k n) :=
  {p | p ∈ gaussianMeshGapOrder ∧ ∀ j a, a ∈ f j → ∀ b, b ∈ g j →
    p.1 j (Fin.last n)-a ≤ p.2 j (Fin.last n)-b}

theorem isClosed_gaussianMeshGapOrderWithFloors {k n : ℕ} (f g : Fin k → Option ℝ) :
    IsClosed (gaussianMeshGapOrderWithFloors (n := n) f g) := by
  have h : gaussianMeshGapOrderWithFloors (n := n) f g = gaussianMeshGapOrder ∩
      (⋂ j : Fin k, ⋂ a : ℝ, ⋂ (_ : a ∈ f j), ⋂ b : ℝ, ⋂ (_ : b ∈ g j),
        {p : GaussianMesh k n × GaussianMesh k n | p.1 j (Fin.last n)-a ≤ p.2 j (Fin.last n)-b}) := by
    ext p
    simp [gaussianMeshGapOrderWithFloors]
  rw [h]
  exact isClosed_gaussianMeshGapOrder.inter (isClosed_iInter fun j =>
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))

private theorem meshWithEndpoints_strictAnti {k n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {z : GaussianMesh k n}
    (hz : ∀ j, StrictAnti (z j)) (r : Fin (k+2)) :
    StrictAnti (meshWithEndpoints x y z r) := by
  cases r using Fin.lastCases with
  | last => simpa only [meshWithEndpoints_last] using hy
  | cast r =>
    cases r using Fin.cases with
    | zero =>
      simpa only [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero] using hx
    | succ r => simpa only [meshWithEndpoints_interior] using hz r

private theorem antitone_displacement_of_endpointGaps {n : ℕ}
    {a b : Fin (n+1) → ℝ} (h : ∀ i, endpointGap a i ≤ endpointGap b i) :
    Antitone (fun i => b i - a i) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  have hi := h i
  dsimp [endpointGap] at hi
  linarith

private theorem meshWithEndpoints_gapOrder {k n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    {p : GaussianMesh k n × GaussianMesh k n} (h : p ∈ gaussianMeshGapOrder)
    (r : Fin (k+2)) :
    Antitone (fun i => meshWithEndpoints x' y' p.2 r i - meshWithEndpoints x y p.1 r i) := by
  cases r using Fin.lastCases with
  | last => simpa only [meshWithEndpoints_last] using antitone_displacement_of_endpointGaps hY
  | cast r =>
    cases r using Fin.cases with
    | zero =>
      simpa only [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero]
        using antitone_displacement_of_endpointGaps hX
    | succ r =>
      simpa only [meshWithEndpoints_interior] using h r

private theorem gaussianMeshMidpointMean_strictAnti {k n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {z : GaussianMesh k n}
    (hz : ∀ j, StrictAnti (z j)) (j : Fin k) :
    StrictAnti (gaussianMeshMidpointMean x y j z) := by
  intro i l hil
  have h₁ := meshWithEndpoints_strictAnti hx hy hz j.castSucc.castSucc hil
  have h₂ := meshWithEndpoints_strictAnti hx hy hz j.succ.succ hil
  dsimp only [gaussianMeshMidpointMean]
  linarith

private theorem gaussianMeshMidpointMean_gapOrder {k n : ℕ}
    {x y x' y' : Fin (n+1) → ℝ} (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    {p : GaussianMesh k n × GaussianMesh k n} (h : p ∈ gaussianMeshGapOrder)
    (j : Fin k) (i : Fin n) :
    endpointGap (gaussianMeshMidpointMean x y j p.1) i ≤
      endpointGap (gaussianMeshMidpointMean x' y' j p.2) i := by
  have hI := Fin.castSucc_le_succ i
  have h₁ := meshWithEndpoints_gapOrder hX hY h j.castSucc.castSucc hI
  have h₂ := meshWithEndpoints_gapOrder hX hY h j.succ.succ hI
  dsimp [endpointGap,gaussianMeshMidpointMean]
  linarith

/-- A matched one-site update, keeping all other sites fixed. -/
theorem exists_gaussianMesh_oneSite_gapCoupling_withFloors {k n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i) (j : Fin k) (f g : Fin k → Option ℝ)
    {p : GaussianMesh k n × GaussianMesh k n} (hG : p ∈ gaussianMeshGapOrderWithFloors f g)
    (hP₁ : ∀ r, StrictAnti (p.1 r)) (hP₂ : ∀ r, StrictAnti (p.2 r))
    (hFloor : ∀ b ∈ g j, ∃ a ∈ f j, gaussianMeshMidpointMean x y j p.1 (Fin.last n)-a ≤
      gaussianMeshMidpointMean x' y' j p.2 (Fin.last n)-b) :
    ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      π.toMeasure.fst = gaussianMeshOneSiteKernel x y j (f j) p.1 ∧
      π.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j (g j) p.2 ∧
      ∀ᵐ q ∂π.toMeasure, q ∈ gaussianMeshGapOrderWithFloors f g := by
  let m₁ := gaussianMeshMidpointMean x y j p.1
  let m₂ := gaussianMeshMidpointMean x' y' j p.2
  obtain ⟨ξ,hξ₁,hξ₂,hξG⟩ := exists_lowerMidpoint_gapCoupling
    (gaussianMeshMidpointMean_strictAnti hx hy hP₁ j)
    (gaussianMeshMidpointMean_strictAnti hx' hy' hP₂ j)
    (gaussianMeshMidpointVariance_ne_zero k) (f j) (g j)
    (gaussianMeshMidpointMean_gapOrder hX hY hG.1 j) hFloor
  have hprob : IsProbabilityMeasure ξ := by
    have h₁ := lowerMidpointLaw_isProbability m₁ (gaussianMeshMidpointVariance_ne_zero k) (f j)
    exact ⟨by
      rw [← Measure.fst_univ, hξ₁]
      exact h₁.measure_univ⟩
  let U₁ := Function.update p.1 j
  let U₂ := Function.update p.2 j
  have hU₁ : Measurable U₁ := ((continuous_gaussianMeshUpdate j).comp
    ((continuous_const (y := p.1)).prodMk continuous_id)).measurable
  have hU₂ : Measurable U₂ := ((continuous_gaussianMeshUpdate j).comp
    ((continuous_const (y := p.2)).prodMk continuous_id)).measurable
  let U (w : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := (U₁ w.1,U₂ w.2)
  have hU : Measurable U := (hU₁.comp measurable_fst).prodMk (hU₂.comp measurable_snd)
  let π := ProbabilityMeasure.map (⟨ξ,hprob⟩ : ProbabilityMeasure _) U
  refine ⟨π,?_,?_,?_⟩
  · change (ξ.map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU,gaussianMeshOneSiteKernel_apply,← hξ₁,Measure.fst,
      Measure.map_map hU₁ measurable_fst]
    rfl
  · change (ξ.map U).map Prod.snd = _
    rw [Measure.map_map measurable_snd hU,gaussianMeshOneSiteKernel_apply,← hξ₂,Measure.snd,
      Measure.map_map hU₂ measurable_snd]
    rfl
  · change ∀ᵐ q ∂ξ.map U, q ∈ gaussianMeshGapOrderWithFloors f g
    apply (ae_map_iff hU.aemeasurable
      (isClosed_gaussianMeshGapOrderWithFloors (n := n) f g).measurableSet).mpr
    filter_upwards [hξG] with w hw
    constructor
    · intro r
      by_cases hr : r = j
      · subst r
        simpa only [U,U₁,U₂,Function.update_self] using hw.1
      · simpa only [U,U₁,U₂,Function.update_of_ne hr] using hG.1 r
    · intro r a ha b hb
      by_cases hr : r = j
      · subst r
        simpa only [U,U₁,U₂,Function.update_self] using hw.2 a ha b hb
      · simpa only [U,U₁,U₂,Function.update_of_ne hr] using hG.2 r a ha b hb

/-- Pointwise couplings of updates extend to jointly coupled current laws. -/
theorem exists_gaussianMesh_siteCoupling_of_pointwise {k n : ℕ}
    (x y x' y' : Fin (n+1) → ℝ) (j : Fin k) (f g : Fin k → Option ℝ)
    (C : Set (GaussianMesh k n × GaussianMesh k n)) (hClosed : IsClosed C)
    (hPoint : ∀ p : GaussianMesh k n × GaussianMesh k n, p ∈ C →
      p.1 ∈ gaussianMeshRegion f → p.2 ∈ gaussianMeshRegion g →
      ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
        π.toMeasure.fst = gaussianMeshOneSiteKernel x y j (f j) p.1 ∧
        π.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j (g j) p.2 ∧
        ∀ᵐ q ∂π.toMeasure, q ∈ C)
    (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n))
    (hρ : ∀ᵐ p ∂ρ.toMeasure, p ∈ C)
    (hρR : ∀ᵐ p ∂ρ.toMeasure, p.1 ∈ gaussianMeshRegion f ∧ p.2 ∈ gaussianMeshRegion g) :
    ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      π.toMeasure.fst = gaussianMeshOneSiteKernel x y j (f j) ∘ₘ ρ.toMeasure.fst ∧
      π.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j (g j) ∘ₘ ρ.toMeasure.snd ∧
      ∀ᵐ p ∂π.toMeasure, p ∈ C := by
  let S := C ∩ (gaussianMeshRegion f ×ˢ gaussianMeshRegion g)
  have hS : MeasurableSet S := hClosed.measurableSet.inter
    ((isOpen_gaussianMeshRegion _).measurableSet.prod (isOpen_gaussianMeshRegion _).measurableSet)
  have hAS : ∀ᵐ p ∂ρ.toMeasure, p ∈ S := hρ.and hρR
  haveI : Nonempty S := by
    obtain ⟨p,hp⟩ := hAS.exists
    exact ⟨⟨p,hp⟩⟩
  let ρS := ρ.toMeasure.comap (Subtype.val : S → _)
  have hmap : ρS.map Subtype.val = ρ.toMeasure := by
    exact (map_comap_subtype_coe hS ρ.toMeasure).trans (Measure.restrict_eq_self_of_ae_mem hAS)
  have hρS : IsProbabilityMeasure ρS := ⟨by
    calc
      ρS univ = (ρS.map Subtype.val) univ :=
        (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).symm
      _ = 1 := by rw [hmap,measure_univ]⟩
  let F (p : S) := gaussianMeshOneSiteProbability x y j (f j) p.val.1
  let G (p : S) := gaussianMeshOneSiteProbability x' y' j (g j) p.val.2
  have hF : Continuous F := (continuous_gaussianMeshOneSiteProbability _ _ _ _).comp
    (continuous_fst.comp continuous_subtype_val)
  have hG : Continuous G := (continuous_gaussianMeshOneSiteProbability _ _ _ _).comp
    (continuous_snd.comp continuous_subtype_val)
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_coupling_of_continuous_mixtures ⟨ρS,hρS⟩ F hF G hG
    C hClosed (fun p => hPoint p p.property.1 p.property.2.1 p.property.2.2)
  refine ⟨π,?_ ,?_,hπ⟩
  · rw [hπ₁]
    ext U hU
    rw [Measure.bind_apply hU (Kernel.aemeasurable _), Measure.bind_apply hU (Kernel.aemeasurable _)]
    let K := gaussianMeshOneSiteKernel x y j (f j)
    change (∫⁻ p : S, K p.val.1 U ∂ρS) = ∫⁻ z, K z U ∂ρ.toMeasure.fst
    rw [Measure.fst, ← hmap, Measure.map_map measurable_fst measurable_subtype_coe,
      lintegral_map (K.measurable_coe hU) (measurable_fst.comp measurable_subtype_coe)]
    rfl
  · rw [hπ₂]
    ext U hU
    rw [Measure.bind_apply hU (Kernel.aemeasurable _), Measure.bind_apply hU (Kernel.aemeasurable _)]
    let K := gaussianMeshOneSiteKernel x' y' j (g j)
    change (∫⁻ p : S, K p.val.2 U ∂ρS) = ∫⁻ z, K z U ∂ρ.toMeasure.snd
    rw [Measure.snd, ← hmap, Measure.map_map measurable_snd measurable_subtype_coe,
      lintegral_map (K.measurable_coe hU) (measurable_snd.comp measurable_subtype_coe)]
    rfl


/-- Joint one-site updates of two current laws preserve the internal and bottom gaps. -/
theorem exists_gaussianMesh_gapCoupling_withFloors_step {k n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i) (j : Fin k) (f g : Fin k → Option ℝ)
    (hFloor : ∀ p : GaussianMesh k n × GaussianMesh k n,
      p ∈ gaussianMeshGapOrderWithFloors f g → ∀ b ∈ g j, ∃ a ∈ f j,
        gaussianMeshMidpointMean x y j p.1 (Fin.last n)-a ≤
          gaussianMeshMidpointMean x' y' j p.2 (Fin.last n)-b)
    (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n))
    (hρ : ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshGapOrderWithFloors f g)
    (hρR : ∀ᵐ p ∂ρ.toMeasure, p.1 ∈ gaussianMeshRegion f ∧
      p.2 ∈ gaussianMeshRegion g) :
    ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      π.toMeasure.fst = gaussianMeshOneSiteKernel x y j (f j) ∘ₘ ρ.toMeasure.fst ∧
      π.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j (g j) ∘ₘ ρ.toMeasure.snd ∧
      ∀ᵐ p ∂π.toMeasure, p ∈ gaussianMeshGapOrderWithFloors f g := by
  exact exists_gaussianMesh_siteCoupling_of_pointwise x y x' y' j f g
    (gaussianMeshGapOrderWithFloors f g) (isClosed_gaussianMeshGapOrderWithFloors f g)
    (fun p hp hA hB => exists_gaussianMesh_oneSite_gapCoupling_withFloors hx hy hx' hy' hX hY
      j f g hp (fun r => (hA r).1) (fun r => (hB r).1) (hFloor p hp))
    ρ hρ hρR

/-- Joint updates when only the left bridge can have a lower wall. -/
theorem exists_gaussianMesh_gapCoupling_step {k n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i) (j : Fin k) (f : Fin k → Option ℝ)
    (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n))
    (hρ : ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshGapOrder)
    (hρR : ∀ᵐ p ∂ρ.toMeasure, p.1 ∈ gaussianMeshRegion f ∧
      p.2 ∈ gaussianMeshRegion (fun _ => none)) :
    ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      π.toMeasure.fst = gaussianMeshOneSiteKernel x y j (f j) ∘ₘ ρ.toMeasure.fst ∧
      π.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j none ∘ₘ ρ.toMeasure.snd ∧
      ∀ᵐ p ∂π.toMeasure, p ∈ gaussianMeshGapOrder := by
  obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_gaussianMesh_gapCoupling_withFloors_step
    hx hy hx' hy' hX hY j f (fun _ => none) (by simp) ρ
    (hρ.mono fun p hp => ⟨hp,by simp⟩) hρR
  exact ⟨π,hπ₁,hπ₂,hπ.mono fun p hp => hp.1⟩

end
end AggarwalHuang
