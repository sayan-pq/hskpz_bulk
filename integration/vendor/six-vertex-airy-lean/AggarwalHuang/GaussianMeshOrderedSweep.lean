import AggarwalHuang.GaussianMeshPairedUpdate
import AggarwalHuang.GaussianMeshStationary
import AggarwalHuang.GaussianMeshSweep

/-!
# One-wall gap order on a Gaussian bridge mesh
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

private theorem gaussianMeshGapOrder_of_adjacent {k n : ℕ}
    {p : GaussianMesh k n × GaussianMesh k n}
    (h : ∀ j (i : Fin n), p.1 j i.castSucc - p.1 j i.succ ≤ p.2 j i.castSucc - p.2 j i.succ) :
    p ∈ gaussianMeshGapOrder := by
  intro j
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  have hi := h j i
  linarith

private theorem measure_comp_le_smul_of_invariant {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) {μ η : Measure X} (hK : K.Invariant μ) {c : ℝ≥0∞} (h : η ≤ c • μ) :
    K ∘ₘ η ≤ c • μ := by
  refine (show K ∘ₘ η ≤ K ∘ₘ (c • μ) from Measure.le_iff.mpr fun s hs => ?_).trans
    (le_of_eq (by rw [Measure.comp_smul,hK.def]))
  rw [Measure.bind_apply hs K.aemeasurable,Measure.bind_apply hs K.aemeasurable]
  exact lintegral_mono' h le_rfl

/-- A nonempty open rectangle inside the comparison relation supplies a dominated initial coupling. -/
theorem gaussianMeshCouplingSeed_of_open_rectangles {k n : ℕ} (hk : 0 < k)
    (x y x' y' : Fin (n+1) → ℝ) (f g : Fin k → Option ℝ)
    {A B : Set (GaussianMesh k n)} {C : Set (GaussianMesh k n × GaussianMesh k n)}
    (hA : IsOpen A) (hB : IsOpen B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hAs : A ⊆ gaussianMeshRegion f) (hBs : B ⊆ gaussianMeshRegion g) (hAB : A ×ˢ B ⊆ C) :
    ∃ (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n)) (c d : ℝ≥0∞),
      c ≠ ∞ ∧ d ≠ ∞ ∧
      ρ.toMeasure.fst ≤ c • oneWallBridgeMeshLaw x y f ∧
      ρ.toMeasure.snd ≤ d • oneWallBridgeMeshLaw x' y' g ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ C := by
  let μ := oneWallBridgeMeshLaw x y f
  let ν := oneWallBridgeMeshLaw x' y' g
  letI : IsProbabilityMeasure μ := oneWallBridgeMeshLaw_isProbability hk x y f
  letI : IsProbabilityMeasure ν := oneWallBridgeMeshLaw_isProbability hk x' y' g
  have hμ : 0 < μ A := oneWallBridgeMeshLaw_pos_of_open_subset hk x y f hA hAn hAs
  have hν : 0 < ν B := oneWallBridgeMeshLaw_pos_of_open_subset hk x' y' g hB hBn hBs
  letI : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hμ.ne'
  letI : IsProbabilityMeasure (ν[|B]) := cond_isProbabilityMeasure hν.ne'
  let ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n) :=
    ProbabilityMeasure.prod ⟨μ[|A],inferInstance⟩ ⟨ν[|B],inferInstance⟩
  have hρ₁ : ρ.toMeasure.fst = μ[|A] := by change (Measure.prod _ _).fst = _; simp [Measure.fst]
  have hρ₂ : ρ.toMeasure.snd = ν[|B] := by change (Measure.prod _ _).snd = _; simp [Measure.snd]
  refine ⟨ρ,(μ A)⁻¹,(ν B)⁻¹,ENNReal.inv_ne_top.mpr hμ.ne',ENNReal.inv_ne_top.mpr hν.ne',
    ?_,?_,?_⟩
  · rw [hρ₁,ProbabilityTheory.cond]
    exact Measure.le_iff.mpr fun s _ => by
      rw [Measure.smul_apply,Measure.smul_apply]
      exact mul_le_mul_right ((Measure.restrict_le_self : μ.restrict A ≤ μ) s) _
  · rw [hρ₂,ProbabilityTheory.cond]
    exact Measure.le_iff.mpr fun s _ => by
      rw [Measure.smul_apply,Measure.smul_apply]
      exact mul_le_mul_right ((Measure.restrict_le_self : ν.restrict B ≤ ν) s) _
  · have hL' : ∀ᵐ p ∂ρ.toMeasure, p.1 ∈ A := by
      have ha : ∀ᵐ z ∂(μ[|A]), z ∈ A := by
        rw [ProbabilityTheory.cond]
        exact Measure.ae_smul_measure (ae_restrict_mem hA.measurableSet) _
      rw [← hρ₁,Measure.fst] at ha
      exact (ae_map_iff measurable_fst.aemeasurable hA.measurableSet).mp ha
    have hR' : ∀ᵐ p ∂ρ.toMeasure, p.2 ∈ B := by
      have hb : ∀ᵐ z ∂(ν[|B]), z ∈ B := by
        rw [ProbabilityTheory.cond]
        exact Measure.ae_smul_measure (ae_restrict_mem hB.measurableSet) _
      rw [← hρ₂,Measure.snd] at hb
      exact (ae_map_iff measurable_snd.aemeasurable hB.measurableSet).mp hb
    filter_upwards [hL',hR'] with p hpL hpR
    exact hAB ⟨hpL,hpR⟩

private theorem gaussianMeshGapSeed {k n : ℕ} (hk : 0 < k)
    (x y x' y' : Fin (n+1) → ℝ) (f g : Fin k → Option ℝ) :
    ∃ (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n)) (c d : ℝ≥0∞),
      c ≠ ∞ ∧ d ≠ ∞ ∧
      ρ.toMeasure.fst ≤ c • oneWallBridgeMeshLaw x y f ∧
      ρ.toMeasure.snd ≤ d • oneWallBridgeMeshLaw x' y' g ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshGapOrderWithFloors f g := by
  let f₁ := f
  let f₂ := g
  let A : Set (GaussianMesh k n) := (gaussianMeshRegion f₁ ∩
    {z | ∀ j (i : Fin n), z j i.castSucc - z j i.succ < 3/2}) ∩
    {z | ∀ j, z j (Fin.last n) - (f j).getD 0 < 3/2}
  let B : Set (GaussianMesh k n) := (gaussianMeshRegion f₂ ∩
    {z | ∀ j (i : Fin n), 3/2 < z j i.castSucc - z j i.succ}) ∩
    {z | ∀ j, 3/2 < z j (Fin.last n) - (g j).getD 0}
  have hA : IsOpen A := by
    apply IsOpen.inter
    swap
    · have he : {z : GaussianMesh k n | ∀ j, z j (Fin.last n) - (f j).getD 0 < 3/2} =
          ⋂ j : Fin k, {z : GaussianMesh k n | z j (Fin.last n) - (f j).getD 0 < 3/2} := by
        ext z
        simp
      rw [he]
      exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
    apply (isOpen_gaussianMeshRegion f₁).inter
    have he : {z : GaussianMesh k n | ∀ j (i : Fin n), z j i.castSucc - z j i.succ < 3/2} =
        ⋂ j : Fin k, ⋂ i : Fin n, {z : GaussianMesh k n | z j i.castSucc - z j i.succ < 3/2} := by
      ext z
      simp
    rw [he]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  have hB : IsOpen B := by
    apply IsOpen.inter
    swap
    · have he : {z : GaussianMesh k n | ∀ j, 3/2 < z j (Fin.last n) - (g j).getD 0} =
          ⋂ j : Fin k, {z : GaussianMesh k n | 3/2 < z j (Fin.last n) - (g j).getD 0} := by
        ext z
        simp
      rw [he]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
    apply (isOpen_gaussianMeshRegion f₂).inter
    have he : {z : GaussianMesh k n | ∀ j (i : Fin n), 3/2 < z j i.castSucc - z j i.succ} =
        ⋂ j : Fin k, ⋂ i : Fin n, {z : GaussianMesh k n | 3/2 < z j i.castSucc - z j i.succ} := by
      ext z
      simp
    rw [he]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (by fun_prop)
  let L (j : Fin k) (i : Fin (n+1)) : ℝ := (f j).getD 0 + (n+1 : ℝ)-i.val
  let R (j : Fin k) (i : Fin (n+1)) : ℝ := (g j).getD 0 + 2*((n+1 : ℝ)-i.val)
  have hL : L ∈ A := by
    refine ⟨⟨fun j => ⟨?_,?_⟩,?_⟩,?_⟩
    · intro a b h
      have h' : (a.val : ℝ) < b.val := by exact_mod_cast h
      dsimp [L]
      linarith
    · intro a ha i
      have hi : (i.val : ℝ) < (n+1 : ℝ) := by exact_mod_cast i.isLt
      dsimp only [f₁] at ha
      cases hf : f j with
      | none => simp [hf] at ha
      | some b =>
        have ha' : b = a := by simpa [hf] using ha
        dsimp only [L]
        rw [hf,Option.getD_some,ha']
        linarith
    · intro j i
      simp only [L,Fin.coe_castSucc,Fin.val_succ,Nat.cast_succ]
      linarith
    · intro j
      simp only [L,Fin.val_last]
      linarith
  have hR : R ∈ B := by
    refine ⟨⟨fun j => ⟨?_,?_⟩,?_⟩,?_⟩
    · intro a b h
      have h' : (a.val : ℝ) < b.val := by exact_mod_cast h
      dsimp [R]
      linarith
    · intro a ha i
      have hi : (i.val : ℝ) < (n+1 : ℝ) := by exact_mod_cast i.isLt
      dsimp only [f₂] at ha
      cases hg : g j with
      | none => simp [hg] at ha
      | some b =>
        have ha' : b = a := by simpa [hg] using ha
        dsimp only [R]
        rw [hg,Option.getD_some,ha']
        linarith
    · intro j i
      simp only [R,Fin.coe_castSucc,Fin.val_succ,Nat.cast_succ]
      linarith
    · intro j
      simp only [R,Fin.val_last]
      linarith
  apply gaussianMeshCouplingSeed_of_open_rectangles hk x y x' y' f g hA hB ⟨L,hL⟩ ⟨R,hR⟩
    (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  intro p hp
  rcases hp with ⟨hpL,hpR⟩
  refine ⟨gaussianMeshGapOrder_of_adjacent fun j i => ((hpL.1.2 j i).trans (hpR.1.2 j i)).le,?_⟩
  intro j a ha b hb
  have he₁ : (f j).getD 0 = a := by
    cases h : f j <;> simp_all
  have he₂ : (g j).getD 0 = b := by
    cases h : g j <;> simp_all
  rw [← he₁,← he₂]
  exact ((hpL.2 j).trans (hpR.2 j)).le

/-- Given dominated initial marginals and comparison-preserving site updates,
complete sweeps yield a coupling of the stationary mesh laws. -/
theorem exists_gaussianMeshCoupling_of_siteUpdates {k n : ℕ} (hk : 0 < k)
    (x y x' y' : Fin (n+1) → ℝ) (f g : Fin k → Option ℝ)
    (C : Set (GaussianMesh k n × GaussianMesh k n)) (hClosed : IsClosed C)
    (hSeed : ∃ (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n)) (c d : ℝ≥0∞),
      c ≠ ∞ ∧ d ≠ ∞ ∧
      ρ.toMeasure.fst ≤ c • oneWallBridgeMeshLaw x y f ∧
      ρ.toMeasure.snd ≤ d • oneWallBridgeMeshLaw x' y' g ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ C)
    (hUpdate : ∀ (j : Fin k) (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n)),
      (∀ᵐ p ∂ρ.toMeasure, p ∈ C) →
      (∀ᵐ p ∂ρ.toMeasure, p.1 ∈ gaussianMeshRegion f ∧ p.2 ∈ gaussianMeshRegion g) →
      ∃ q : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
        q.toMeasure.fst = gaussianMeshOneSiteKernel x y j (f j) ∘ₘ ρ.toMeasure.fst ∧
        q.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j (g j) ∘ₘ ρ.toMeasure.snd ∧
        ∀ᵐ p ∂q.toMeasure, p ∈ C) :
    ∃ ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      ρ.toMeasure.fst = oneWallBridgeMeshLaw x y f ∧
      ρ.toMeasure.snd = oneWallBridgeMeshLaw x' y' g ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ C := by
  let f₁ := f
  let f₂ := g
  let μ₁ : ProbabilityMeasure (GaussianMesh k n) :=
    ⟨oneWallBridgeMeshLaw x y f₁,oneWallBridgeMeshLaw_isProbability hk x y f₁⟩
  let μ₂ : ProbabilityMeasure (GaussianMesh k n) :=
    ⟨oneWallBridgeMeshLaw x' y' f₂,oneWallBridgeMeshLaw_isProbability hk x' y' f₂⟩
  let K₁ (j : Fin k) := gaussianMeshOneSiteKernel x y j (f₁ j)
  let K₂ (j : Fin k) := gaussianMeshOneSiteKernel x' y' j (f₂ j)
  have hI₁ (j : Fin k) : (K₁ j).Invariant μ₁.toMeasure := gaussianMeshOneSiteKernel_invariant x y f₁ j
  have hI₂ (j : Fin k) : (K₂ j).Invariant μ₂.toMeasure := gaussianMeshOneSiteKernel_invariant x' y' f₂ j
  obtain ⟨ρ,c,d,hc,hd,hDom₁,hDom₂,hOrd⟩ := hSeed
  let P := {ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n) //
    ρ.toMeasure.fst ≤ c • μ₁.toMeasure ∧ ρ.toMeasure.snd ≤ d • μ₂.toMeasure ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ C}
  have hOne (p : P) (j : Fin k) : ∃ q : P,
      q.val.toMeasure.fst = K₁ j ∘ₘ p.val.toMeasure.fst ∧
      q.val.toMeasure.snd = K₂ j ∘ₘ p.val.toMeasure.snd := by
    have hP₁ : ∀ᵐ z ∂p.val.toMeasure.fst, z ∈ gaussianMeshRegion f₁ :=
      (Measure.absolutelyContinuous_of_le_smul p.prop.1) (oneWallBridgeMeshLaw_ae_region x y f₁)
    have hP₂ : ∀ᵐ z ∂p.val.toMeasure.snd, z ∈ gaussianMeshRegion f₂ :=
      (Measure.absolutelyContinuous_of_le_smul p.prop.2.1) (oneWallBridgeMeshLaw_ae_region x' y' f₂)
    have hP : ∀ᵐ z ∂p.val.toMeasure, z.1 ∈ gaussianMeshRegion f₁ ∧ z.2 ∈ gaussianMeshRegion f₂ :=
      ((ae_map_iff measurable_fst.aemeasurable (isOpen_gaussianMeshRegion f₁).measurableSet).mp hP₁).and
      ((ae_map_iff measurable_snd.aemeasurable (isOpen_gaussianMeshRegion f₂).measurableSet).mp hP₂)
    obtain ⟨q,hq₁,hq₂,hq⟩ := hUpdate j p.val p.prop.2.2 hP
    refine ⟨⟨q,?_,?_,hq⟩,hq₁,hq₂⟩
    · rw [hq₁]; exact measure_comp_le_smul_of_invariant _ (hI₁ j) p.prop.1
    · rw [hq₂]; exact measure_comp_le_smul_of_invariant _ (hI₂ j) p.prop.2.1
  have hSweep (L : List (Fin k)) (p : P) : ∃ q : P,
      q.val.toMeasure.fst = meshSweep K₁ L ∘ₘ p.val.toMeasure.fst ∧
      q.val.toMeasure.snd = meshSweep K₂ L ∘ₘ p.val.toMeasure.snd := by
    induction L with
    | nil => exact ⟨p,Measure.id_comp.symm,Measure.id_comp.symm⟩
    | cons i L ih =>
      obtain ⟨r,hr₁,hr₂⟩ := ih
      obtain ⟨q,hq₁,hq₂⟩ := hOne r i
      refine ⟨q,?_,?_⟩
      · rw [hq₁,hr₁,meshSweep,Measure.comp_assoc]
      · rw [hq₂,hr₂,meshSweep,Measure.comp_assoc]
  classical
  let L : List (Fin k) := List.ofFn id
  have hL (i : Fin k) : i ∈ L := List.mem_ofFn.mpr ⟨i,rfl⟩
  let S₁ := meshSweep K₁ L
  let S₂ := meshSweep K₂ L
  choose next hNext₁ hNext₂ using hSweep L
  let p₀ : P := ⟨ρ,hDom₁,hDom₂,hOrd⟩
  let orbit (j : ℕ) : P := Nat.rec p₀ (fun _ p => next p) j
  let ζ (j : ℕ) := (orbit j).val
  let ν₁ (j : ℕ) := (ζ j).map Prod.fst
  let ν₂ (j : ℕ) := (ζ j).map Prod.snd
  have hT₁ : Tendsto (averageProbability ν₁) atTop (𝓝 μ₁) := by
    refine tendsto_averageProbability_of_dominated_positive_kernel S₁ (continuous_meshSweep K₁ ?_ L)
      μ₁ ?_ (meshSweep_invariant K₁ hI₁ L) ?_ ν₁ ?_ hc (fun j => (orbit j).prop.1)
    · exact fun i => continuous_gaussianMeshOneSiteProbability _ _ _ _
    · intro a ha
      letI := μ₁.toMeasure.smul_finite ha
      exact isTightMeasureSet_singleton
    · intro s hs hp
      exact ae_of_all _ fun z => pos_iff_ne_zero.mpr fun hn =>
        hp.ne' (oneWallBridgeMeshLaw_ac_fullSweep x y f₁ L hL z hn)
    · intro j
      exact Subtype.ext (hNext₁ (orbit j)).symm
  have hT₂ : Tendsto (averageProbability ν₂) atTop (𝓝 μ₂) := by
    refine tendsto_averageProbability_of_dominated_positive_kernel S₂ (continuous_meshSweep K₂ ?_ L)
      μ₂ ?_ (meshSweep_invariant K₂ hI₂ L) ?_ ν₂ ?_ hd (fun j => (orbit j).prop.2.1)
    · exact fun i => continuous_gaussianMeshOneSiteProbability _ _ _ _
    · intro a ha
      letI := μ₂.toMeasure.smul_finite ha
      exact isTightMeasureSet_singleton
    · intro s hs hp
      exact ae_of_all _ fun z => pos_iff_ne_zero.mpr fun hn =>
        hp.ne' (oneWallBridgeMeshLaw_ac_fullSweep x' y' f₂ L hL z hn)
    · intro j
      exact Subtype.ext (hNext₂ (orbit j)).symm
  have hU₁ : Tendsto (fun j => (averageProbability ζ j).map Prod.fst)
      atTop (𝓝 μ₁) := by
    apply hT₁.congr
    intro j
    exact (averageProbability_map ζ j measurable_fst).symm
  have hU₂ : Tendsto (fun j => (averageProbability ζ j).map Prod.snd)
      atTop (𝓝 μ₂) := by
    apply hT₂.congr
    intro j
    exact (averageProbability_map ζ j measurable_snd).symm
  obtain ⟨q,hq₁,hq₂,hq⟩ := exists_coupling_of_weak_marginals (averageProbability ζ) hU₁ hU₂
    (fun _ : Unit => C)
    (fun _ => hClosed)
    (fun _ => Eventually.of_forall fun j => ae_averageProbability ζ j fun i => (orbit i).prop.2.2)
  exact ⟨q,congrArg Subtype.val hq₁,congrArg Subtype.val hq₂,hq ()⟩

/-- A coupling of equal-mesh ordered bridges when each one-site update preserves the wall clearance order. -/
theorem exists_gaussianMeshGapCoupling_of_midpointClearance {k n : ℕ} (hk : 0 < k)
    {x y x' y' : Fin (n+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f g : Fin k → Option ℝ)
    (hMean : ∀ (j : Fin k) (p : GaussianMesh k n × GaussianMesh k n),
      p ∈ gaussianMeshGapOrderWithFloors f g → ∀ b ∈ g j, ∃ a ∈ f j,
        gaussianMeshMidpointMean x y j p.1 (Fin.last n)-a ≤
          gaussianMeshMidpointMean x' y' j p.2 (Fin.last n)-b) :
    ∃ ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      ρ.toMeasure.fst = oneWallBridgeMeshLaw x y f ∧
      ρ.toMeasure.snd = oneWallBridgeMeshLaw x' y' g ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshGapOrderWithFloors f g := by
  exact exists_gaussianMeshCoupling_of_siteUpdates hk x y x' y' f g
    (gaussianMeshGapOrderWithFloors f g) (isClosed_gaussianMeshGapOrderWithFloors f g)
    (gaussianMeshGapSeed hk x y x' y' f g)
    (fun j => exists_gaussianMesh_gapCoupling_withFloors_step hx hy hx' hy' hX hY j f g (hMean j))

/-- A coupling of equal-mesh ordered bridges with arbitrary ordered endpoint gaps and
a wall only for the first bridge. -/
theorem exists_oneWallGaussianMeshGapCoupling {k n : ℕ} (hk : 0 < k)
    {x y x' y' : Fin (n+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f : Fin k → Option ℝ) :
    ∃ ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      ρ.toMeasure.fst = oneWallBridgeMeshLaw x y f ∧
      ρ.toMeasure.snd = oneWallBridgeMeshLaw x' y' (fun _ => none) ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshGapOrder := by
  obtain ⟨ρ,hρ₁,hρ₂,hρ⟩ := exists_gaussianMeshGapCoupling_of_midpointClearance
    hk hx hy hx' hy' hX hY f (fun _ => none) (by simp)
  exact ⟨ρ,hρ₁,hρ₂,hρ.mono fun p hp => hp.1⟩

/-- The equal-mesh Gaussian comparison with matching endpoints. -/
theorem hasOneWallGaussianMeshGapCoupling : HasOneWallGaussianMeshGapCoupling := by
  intro n k hk x y hx hy f
  obtain ⟨ρ,hρ₁,hρ₂,hρ⟩ := exists_oneWallGaussianMeshGapCoupling hk hx hy hx hy
    (fun _ => le_rfl) (fun _ => le_rfl) (fun j => some (f j))
  refine ⟨ρ,hρ₁,hρ₂,?_⟩
  filter_upwards [hρ] with p hp
  intro j i
  have h := hp j (Fin.castSucc_le_succ i)
  linarith

/-- Continuum gap domination under removal of a lower wall, as used in Section 7. -/
theorem hasLowerWallGapCoupling : HasLowerWallGapCoupling :=
  hasLowerWallGapCoupling_of_gaussianMesh hasOneWallGaussianMeshGapCoupling

end
end AggarwalHuang
