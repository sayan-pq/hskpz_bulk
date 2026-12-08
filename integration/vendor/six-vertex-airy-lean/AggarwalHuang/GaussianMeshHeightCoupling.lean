import AggarwalHuang.GaussianMeshOrderedSweep
import AggarwalHuang.MidpointHeightCoupling

/-!
# Height-ordered couplings of finite Gaussian bridges
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

theorem isClosed_gaussianMeshHeightOrder {k n : ℕ} :
    IsClosed {p : GaussianMesh k n × GaussianMesh k n | p.1 ≤ p.2} := by
  have h : {p : GaussianMesh k n × GaussianMesh k n | p.1 ≤ p.2} =
      ⋂ j : Fin k, ⋂ i : Fin (n+1), {p : GaussianMesh k n × GaussianMesh k n | p.1 j i ≤ p.2 j i} := by
    ext p
    simp [Pi.le_def]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

private theorem meshWithEndpoints_le {k n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : x ≤ x') (hy : y ≤ y') {z w : GaussianMesh k n} (h : z ≤ w)
    (r : Fin (k+2)) : meshWithEndpoints x y z r ≤ meshWithEndpoints x' y' w r := by
  cases r using Fin.lastCases with
  | last => simpa only [meshWithEndpoints_last] using hy
  | cast r =>
    cases r using Fin.cases with
    | zero =>
      simpa only [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero] using hx
    | succ r => simpa only [meshWithEndpoints_interior] using h r

private theorem gaussianMeshMidpointMean_le {k n : ℕ} {x y x' y' : Fin (n+1) → ℝ}
    (hx : x ≤ x') (hy : y ≤ y') {z w : GaussianMesh k n} (h : z ≤ w) (j : Fin k) :
    gaussianMeshMidpointMean x y j z ≤ gaussianMeshMidpointMean x' y' j w := by
  intro i
  have hA := meshWithEndpoints_le hx hy h j.castSucc.castSucc i
  have hB := meshWithEndpoints_le hx hy h j.succ.succ i
  dsimp only [gaussianMeshMidpointMean]
  linarith

private theorem exists_gaussianMesh_siteHeightCoupling {k n : ℕ}
    {x y x' y' : Fin (n+1) → ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (j : Fin k) {a b : ℝ} (hW : a ≤ b)
    (p : GaussianMesh k n × GaussianMesh k n) (hp : p.1 ≤ p.2) :
    ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      π.toMeasure.fst = gaussianMeshOneSiteKernel x y j (some a) p.1 ∧
      π.toMeasure.snd = gaussianMeshOneSiteKernel x' y' j (some b) p.2 ∧
      ∀ᵐ q ∂π.toMeasure, q.1 ≤ q.2 := by
  obtain ⟨ξ,hξ₁,hξ₂,hξ⟩ := exists_lowerMidpoint_heightCoupling
    (gaussianMeshMidpointMean_le hx hy hp j) (gaussianMeshMidpointVariance_ne_zero k) hW
  let U₁ := Function.update p.1 j
  let U₂ := Function.update p.2 j
  have hU₁ : Measurable U₁ := ((continuous_gaussianMeshUpdate j).comp
    ((continuous_const (y := p.1)).prodMk continuous_id)).measurable
  have hU₂ : Measurable U₂ := ((continuous_gaussianMeshUpdate j).comp
    ((continuous_const (y := p.2)).prodMk continuous_id)).measurable
  let U := Prod.map U₁ U₂
  have hU : Measurable U := hU₁.prodMap hU₂
  let π := ξ.map U
  refine ⟨π,?_,?_,?_⟩
  · change (ξ.toMeasure.map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU,gaussianMeshOneSiteKernel_apply,← hξ₁,Measure.fst,
      Measure.map_map hU₁ measurable_fst]
    rfl
  · change (ξ.toMeasure.map U).map Prod.snd = _
    rw [Measure.map_map measurable_snd hU,gaussianMeshOneSiteKernel_apply,← hξ₂,Measure.snd,
      Measure.map_map hU₂ measurable_snd]
    rfl
  · change ∀ᵐ q ∂ξ.toMeasure.map U, q.1 ≤ q.2
    apply (ae_map_iff hU.aemeasurable (isClosed_gaussianMeshHeightOrder (k := k) (n := n)).measurableSet).mpr
    filter_upwards [hξ] with w hw
    intro r
    by_cases hr : r = j
    · subst r
      simpa only [U,Prod.map_fst,Prod.map_snd,U₁,U₂,Function.update_self] using hw
    · simpa only [U,Prod.map_fst,Prod.map_snd,U₁,U₂,Function.update_of_ne hr] using hp r

/-- Ordered lower walls and boundary heights give a coordinatewise monotone mesh coupling. -/
theorem exists_gaussianMeshHeightCoupling {k n : ℕ} (hk : 0 < k)
    {x y x' y' : Fin (n+1) → ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (f g : Fin k → ℝ) (hW : f ≤ g) :
    ∃ π : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      π.toMeasure.fst = oneWallBridgeMeshLaw x y (fun j => some (f j)) ∧
      π.toMeasure.snd = oneWallBridgeMeshLaw x' y' (fun j => some (g j)) ∧
      ∀ᵐ p ∂π.toMeasure, p.1 ≤ p.2 := by
  let C := {p : GaussianMesh k n × GaussianMesh k n | p.1 ≤ p.2}
  let f₁ : Fin k → Option ℝ := fun j => some (f j)
  let f₂ : Fin k → Option ℝ := fun j => some (g j)
  let s (j : Fin k) := max (f j) (g j) + (n : ℝ) + 2
  let A := gaussianMeshRegion (n := n) f₁ ∩ {z | ∀ j i, z j i < s j}
  let B := gaussianMeshRegion (n := n) f₂ ∩ {z | ∀ j i, s j < z j i}
  have hOpenA : IsOpen A := by
    apply (isOpen_gaussianMeshRegion f₁).inter
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const
  have hOpenB : IsOpen B := by
    apply (isOpen_gaussianMeshRegion f₂).inter
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  have hAnti (c : ℝ) : StrictAnti (fun i : Fin (n+1) => c - i.val) := by
    intro i l hil
    exact sub_lt_sub_left (by exact_mod_cast hil) c
  have hAn : A.Nonempty := by
    refine ⟨fun j i => s j - 1 - i.val,⟨fun j => ⟨hAnti _,?_⟩,?_⟩⟩
    · intro a ha i
      have he : f j = a := by simpa [f₁] using ha
      rw [← he]
      have hi : (i.val : ℝ) < (n+1 : ℝ) := by exact_mod_cast i.isLt
      linarith only [show s j = max (f j) (g j)+(n:ℝ)+2 from rfl,le_max_left (f j) (g j),hi]
    · intro j i
      have hi : (0:ℝ) ≤ i.val := by positivity
      linarith
  have hBn : B.Nonempty := by
    refine ⟨fun j i => s j + (n:ℝ) + 1 - i.val,⟨fun j => ⟨hAnti _,?_⟩,?_⟩⟩
    · intro b hb i
      have he : g j = b := by simpa [f₂] using hb
      rw [← he]
      have hi : (i.val : ℝ) < (n+1 : ℝ) := by exact_mod_cast i.isLt
      have hn : (0:ℝ) ≤ n := by positivity
      linarith only [show s j = max (f j) (g j)+(n:ℝ)+2 from rfl,le_max_right (f j) (g j),hi,hn]
    · intro j i
      have hi : (i.val : ℝ) < (n+1 : ℝ) := by exact_mod_cast i.isLt
      linarith
  have hAB : A ×ˢ B ⊆ C := by
    intro p hp j i
    exact ((hp.1.2 j i).trans (hp.2.2 j i)).le
  have hSeed := gaussianMeshCouplingSeed_of_open_rectangles hk x y x' y' f₁ f₂
    hOpenA hOpenB hAn hBn inter_subset_left inter_subset_left hAB
  exact exists_gaussianMeshCoupling_of_siteUpdates hk x y x' y' f₁ f₂ C isClosed_gaussianMeshHeightOrder
    hSeed (fun j => exists_gaussianMesh_siteCoupling_of_pointwise x y x' y' j f₁ f₂
      C isClosed_gaussianMeshHeightOrder (fun p hp _ _ => exists_gaussianMesh_siteHeightCoupling hx hy j (hW j) p hp))

end
end AggarwalHuang
