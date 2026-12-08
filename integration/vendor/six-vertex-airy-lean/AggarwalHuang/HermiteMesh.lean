import AggarwalHuang.HermiteEdgeIndex
import Mathlib.MeasureTheory.Function.Floor

/-!
# Integrating a fixed-width spectral mesh
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

def spectralMeshIndex (h z : ℝ) : ℕ := ⌊z/h⌋₊

def spectralMeshCell (h : ℝ) (j : ℕ) : Set ℝ :=
  Ico ((j:ℝ)*h) (((j:ℝ)+1)*h)

theorem mem_spectralMeshCell_iff {h : ℝ} (hh : 0 < h) {j : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    z ∈ spectralMeshCell h j ↔ spectralMeshIndex h z = j := by
  have hZ : 0 ≤ z/h := div_nonneg hz hh.le
  constructor
  · intro hZ'
    have hL := (le_div_iff₀ hh).mpr hZ'.1
    have hU := (div_lt_iff₀ hh).mpr hZ'.2
    refine le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt hZ).mpr ?_))
      ((Nat.le_floor_iff hZ).mpr hL)
    simpa only [Nat.cast_succ] using hU
  · intro hj
    unfold spectralMeshIndex at hj
    refine ⟨(le_div_iff₀ hh).mp ?_, (div_lt_iff₀ hh).mp ?_⟩
    · simpa only [hj] using Nat.floor_le hZ
    · simpa only [hj] using Nat.lt_floor_add_one (z/h)

theorem spectralMeshCell_pairwiseDisjoint {h : ℝ} (hh : 0 < h) :
    Pairwise (fun i j : ℕ => Disjoint (spectralMeshCell h i) (spectralMeshCell h j)) := by
  intro i j hij
  refine disjoint_left.mpr fun z hi hj => hij ?_
  have hz : 0 ≤ z := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hi.1
  exact ((mem_spectralMeshCell_iff hh hz).mp hi).symm.trans
    ((mem_spectralMeshCell_iff hh hz).mp hj)

theorem iUnion_spectralMeshCell {h : ℝ} (hh : 0 < h) :
    (⋃ j, spectralMeshCell h j) = Ici (0:ℝ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hj.1
  · intro hz
    exact mem_iUnion.mpr ⟨spectralMeshIndex h z,(mem_spectralMeshCell_iff hh hz).mpr rfl⟩

theorem volume_spectralMeshCell (h : ℝ) (j : ℕ) :
    volume (spectralMeshCell h j) = ENNReal.ofReal h := by
  rw [spectralMeshCell,Real.volume_Ico]
  congr 1
  ring

theorem measurable_spectralMeshIndex (h : ℝ) : Measurable (spectralMeshIndex h) :=
  Nat.measurable_floor.comp (measurable_id.div_const h)

theorem interval_spectralMesh_integrable {h : ℝ} (hh : 0 < h) {c : ℕ → ℝ}
    (hc : Summable (fun j => |c j| )) :
    IntegrableOn (fun z : ℝ => c (spectralMeshIndex h z)) (Ici (0:ℝ)) := by
  classical
  have hF : Measurable (fun z : ℝ => c (spectralMeshIndex h z)) :=
    (measurable_of_countable c).comp (measurable_spectralMeshIndex h)
  refine ⟨hF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  rw [← iUnion_spectralMeshCell hh,Measure.restrict_iUnion (s := spectralMeshCell h) (spectralMeshCell_pairwiseDisjoint hh)
    (fun _ => measurableSet_Ico),lintegral_sum_measure]
  have hE (j : ℕ) :
      (∫⁻ z in spectralMeshCell h j, ‖c (spectralMeshIndex h z)‖ₑ) =
        ENNReal.ofReal h*ENNReal.ofReal |c j|  := by
    have hSet : MeasurableSet (spectralMeshCell h j) := measurableSet_Ico
    have hEq : (fun z : ℝ => ‖c (spectralMeshIndex h z)‖ₑ) =ᵐ[volume.restrict (spectralMeshCell h j)]
        (fun _ => ‖c j‖ₑ) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hSet] with z hz
      have hz0 : 0 ≤ z := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hz.1
      rw [(mem_spectralMeshCell_iff hh hz0).mp hz]
    rw [lintegral_congr_ae hEq,lintegral_const,Measure.restrict_apply_univ,
      volume_spectralMeshCell,Real.enorm_eq_ofReal_abs,mul_comm]
  simp_rw [hE]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem integral_spectralMesh {h : ℝ} (hh : 0 < h) (c : ℕ → ℝ)
    (hc : Summable (fun j => |c j| )) :
    (∫ z in Ici (0:ℝ), c (spectralMeshIndex h z)) = h*(∑' j, c j) := by
  have hI := interval_spectralMesh_integrable hh hc
  rw [← iUnion_spectralMeshCell hh] at hI ⊢
  rw [integral_iUnion (s := spectralMeshCell h) (fun _ => measurableSet_Ico) (spectralMeshCell_pairwiseDisjoint hh) hI,
    ← tsum_mul_left]
  apply tsum_congr
  intro j
  have hSet : MeasurableSet (spectralMeshCell h j) := measurableSet_Ico
  have hEq : (fun z : ℝ => c (spectralMeshIndex h z)) =ᵐ[volume.restrict (spectralMeshCell h j)]
      (fun _ => c j) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hSet] with z hz
    have hz0 : 0 ≤ z := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hz.1
    rw [(mem_spectralMeshCell_iff hh hz0).mp hz]
  rw [integral_congr_ae hEq,setIntegral_const,Measure.real,volume_spectralMeshCell,
    ENNReal.toReal_ofReal hh.le,smul_eq_mul]

end

end AggarwalHuang
