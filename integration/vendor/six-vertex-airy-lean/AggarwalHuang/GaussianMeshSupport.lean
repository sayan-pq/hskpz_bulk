import AHPortCompat
import AggarwalHuang.GaussianMeshGibbs

/-!
# Admissible states of a Gaussian mesh
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

def gaussianMeshRegion {k n : ℕ} (f : Fin k → Option ℝ) : Set (GaussianMesh k n) :=
  {z | ∀ j, z j ∈ lowerMidpointRegion (f j)}

theorem isOpen_lowerMidpointRegion {n : ℕ} (l : Option ℝ) :
    IsOpen (lowerMidpointRegion (n := n) l) := by
  have hAnti : IsOpen {x : Fin n → ℝ | StrictAnti x} := by
    have he : {x : Fin n → ℝ | StrictAnti x} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x | x j < x i} := by
      ext x
      simp [StrictAnti]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)
  cases l with
  | none => simpa only [lowerMidpointRegion,Option.mem_def,Option.isSome_none,
      reduceCtorEq,IsEmpty.forall_iff,implies_true,and_true] using hAnti
  | some f =>
    have he : lowerMidpointRegion (n := n) (some f) =
        {x : Fin n → ℝ | StrictAnti x} ∩ (⋂ i : Fin n, {x : Fin n → ℝ | f < x i}) := by
      ext x
      simp [lowerMidpointRegion]
    rw [he]
    exact hAnti.inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i))

theorem isOpen_gaussianMeshRegion {k n : ℕ} (f : Fin k → Option ℝ) :
    IsOpen (gaussianMeshRegion (n := n) f) := by
  have he : gaussianMeshRegion (n := n) f =
      ⋂ j, (fun z : GaussianMesh k n => z j) ⁻¹' lowerMidpointRegion (f j) := by
    ext z
    simp [gaussianMeshRegion]
  rw [he]
  exact isOpen_iInter_of_finite fun j => (isOpen_lowerMidpointRegion (f j)).preimage (continuous_apply j)

theorem gaussianMeshRegion_nonempty {k n : ℕ} (f : Fin k → Option ℝ) :
    (gaussianMeshRegion (n := n) f).Nonempty := by
  refine ⟨fun j i => (f j).getD 0 + (n+1 : ℝ) - i.val,fun j => ⟨?_,?_⟩⟩
  · intro i l hil
    have h : (i.val : ℝ) < l.val := by exact_mod_cast hil
    dsimp
    linarith
  · intro a ha i
    have hi : (i.val : ℝ) < (n+1 : ℝ) := by exact_mod_cast i.isLt
    cases hf : f j with
    | none => simp [hf] at ha
    | some b =>
      have hab : b = a := by simpa [hf] using ha
      simp only [hf,Option.getD_some]
      linarith

theorem independentBridgeMeshDensityMeasure_isProbability {k n : ℕ} (hk : 0 < k)
    (x y : Fin (n+1) → ℝ) :
    IsProbabilityMeasure
      ((volume : Measure (GaussianMesh k n)).withDensity
        (fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z))) := by
  rw [← independentBridgeMeshPositions_law hk x y]
  exact Measure.isProbabilityMeasure_map (measurable_independentBridgeMeshPositions k).aemeasurable

theorem gaussianMeshDensity_measure_pos_of_isOpen {k n : ℕ} (x y : Fin (n+1) → ℝ)
    {U : Set (GaussianMesh k n)} (ho : IsOpen U) (hne : U.Nonempty) :
    0 < ((volume : Measure (GaussianMesh k n)).withDensity
      (fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z))) U := by
  rw [pos_iff_ne_zero,withDensity_apply _ ho.measurableSet]
  intro hz
  have hz' := (lintegral_eq_zero_iff (measurable_independentBridgeMeshDensity x y).ennreal_ofReal).mp hz
  have hf : ∀ z : GaussianMesh k n, ENNReal.ofReal (independentBridgeMeshDensity x y z) ≠ 0 :=
    fun z => (ENNReal.ofReal_pos.mpr (independentBridgeMeshDensity_pos x y z)).ne'
  have hFalse : ∀ᵐ z ∂(volume : Measure (GaussianMesh k n)).restrict U, False :=
    hz'.mono fun z he => hf z he
  have hVol := ho.measure_pos (μ := (volume : Measure (GaussianMesh k n))) hne
  exact hVol.ne' (ae_restrict_eq_bot.mp (eventually_false_iff_eq_bot.mp hFalse))

theorem oneWallBridgeMeshLaw_isProbability {k n : ℕ} (hk : 0 < k)
    (x y : Fin (n+1) → ℝ) (f : Fin k → Option ℝ) :
    IsProbabilityMeasure (oneWallBridgeMeshLaw x y f) := by
  letI := independentBridgeMeshDensityMeasure_isProbability hk x y
  apply cond_isProbabilityMeasure
  exact (gaussianMeshDensity_measure_pos_of_isOpen x y (isOpen_gaussianMeshRegion f)
    (gaussianMeshRegion_nonempty f)).ne'

theorem oneWallBridgeMeshLaw_ae_region {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (f : Fin k → Option ℝ) :
    ∀ᵐ z ∂oneWallBridgeMeshLaw x y f, z ∈ gaussianMeshRegion f := by
  rw [oneWallBridgeMeshLaw, ProbabilityTheory.cond]
  exact Measure.ae_smul_measure (ae_restrict_mem (isOpen_gaussianMeshRegion f).measurableSet) _

theorem oneWallBridgeMeshLaw_pos_of_open_subset {k n : ℕ} (hk : 0 < k)
    (x y : Fin (n+1) → ℝ) (f : Fin k → Option ℝ)
    {U : Set (GaussianMesh k n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hU : U ⊆ gaussianMeshRegion f) :
    0 < oneWallBridgeMeshLaw x y f U := by
  letI := independentBridgeMeshDensityMeasure_isProbability hk x y
  rw [oneWallBridgeMeshLaw,cond_apply' ho.measurableSet]
  change 0 < _ * (volume.withDensity (fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z)))
    (gaussianMeshRegion f ∩ U)
  rw [inter_eq_right.mpr hU]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne'
    (gaussianMeshDensity_measure_pos_of_isOpen x y ho hne).ne'

end
end AggarwalHuang
