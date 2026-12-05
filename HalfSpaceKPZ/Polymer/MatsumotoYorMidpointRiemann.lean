module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointGrid
public import HalfSpaceKPZ.Polymer.MatsumotoYorPathTransform
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform consistency of the midpoint primitive on compact windows -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal Topology Interval

namespace HalfSpaceKPZ.Polymer

/-- All partial midpoint masses on a sufficiently fine compact grid
approximate the corresponding continuous primitive. -/
theorem abs_matsumotoYorMidpointMass_sub_primitive_le (p : C(ℝ≥0,ℝ))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (a : ℕ → ℝ≥0) (n : ℕ), a 0 = 0 → Monotone a → a n ≤ T →
      (∀ j < n, (a (j+1):ℝ)-a j < δ) →
      |matsumotoYorMidpointMass (fun j ↦ (a (j+1):ℝ)-a j) (fun j ↦ p (a j)) n -
        matsumotoYorPrimitive p (a n)| ≤ ε*(T:ℝ) := by
  let B := Icc (0:ℝ≥0) T ×ˢ Icc (0:ℝ≥0) T
  let f (z : ℝ≥0 × ℝ≥0) := exp (p z.1+p z.2)
  have hfc : Continuous f := continuous_exp.comp ((p.continuous.comp continuous_fst).add
    (p.continuous.comp continuous_snd))
  have hUB := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (s := B) hfc.continuousOn) ε hε
  obtain ⟨δ,hδ,hU⟩ := hUB
  refine ⟨δ,hδ,?_⟩
  intro a n h₀ hMono hT hMesh
  let g (x : ℝ) := exp (2*p x.toNNReal)
  have hgc : Continuous g := continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).const_mul _)
  let d (j : ℕ) := (a (j+1):ℝ)-a j
  let v (j : ℕ) := exp (p (a j)+p (a (j+1)))
  have hStep (j : ℕ) : (a j:ℝ) ≤ a (j+1) := hMono (Nat.le_succ _)
  have hDet (j : ℕ) (hj : j < n) :
      |d j*v j-(∫ x in (a j:ℝ)..(a (j+1):ℝ),g x)| ≤ ε*d j := by
    have hInt : (∫ x in (a j:ℝ)..(a (j+1):ℝ), v j-g x) =
        d j*v j-(∫ x in (a j:ℝ)..(a (j+1):ℝ),g x) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hgc.intervalIntegrable _ _),
        intervalIntegral.integral_const,smul_eq_mul]
    rw [←hInt,←Real.norm_eq_abs]
    have hNear (x : ℝ) (hx : x ∈ Ι (a j:ℝ) (a (j+1):ℝ)) : ‖v j-g x‖ ≤ ε := by
      rw [uIoc_of_le (hStep j)] at hx
      have hx₀ : 0 ≤ x := (a j).coe_nonneg.trans hx.1.le
      have hX : (x.toNNReal:ℝ) = x := Real.coe_toNNReal x hx₀
      have hjT : a j ≤ T := (hMono hj.le).trans hT
      have hjT' : a (j+1) ≤ T := (hMono hj).trans hT
      have hxT : x.toNNReal ≤ T := by
        exact_mod_cast (show (x.toNNReal:ℝ) ≤ (T:ℝ) by rw [hX]; exact hx.2.trans hjT')
      have hPair : ((a j,a (j+1)) : ℝ≥0 × ℝ≥0) ∈ B := ⟨⟨zero_le,hjT⟩,⟨zero_le,hjT'⟩⟩
      have hDiag : ((x.toNNReal,x.toNNReal) : ℝ≥0 × ℝ≥0) ∈ B :=
        ⟨⟨zero_le,hxT⟩,⟨zero_le,hxT⟩⟩
      have hDist : dist ((a j,a (j+1)) : ℝ≥0 × ℝ≥0) (x.toNNReal,x.toNNReal) < δ := by
        rw [Prod.dist_eq,NNReal.dist_eq,NNReal.dist_eq,hX,
          abs_of_nonpos (sub_nonpos.mpr hx.1.le),abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact max_lt (by linarith only [hMesh j hj,hx.2]) (by linarith only [hMesh j hj,hx.1])
      have hNorm := (hU _ hPair _ hDiag hDist).le
      simpa only [Real.dist_eq,v,g,f,two_mul,Real.norm_eq_abs] using hNorm
    have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const hNear
    rw [abs_of_nonneg (sub_nonneg.mpr (hStep j))] at hNorm
    exact hNorm
  have hSum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun j ↦ (a j:ℝ)) (n := n)
    (fun k _ ↦ hgc.intervalIntegrable (a k:ℝ) (a (k+1):ℝ))
  unfold matsumotoYorMidpointMass matsumotoYorPrimitive
  change |(∑ j ∈ Finset.range n, d j*v j)-(∫ x in (0:ℝ)..(a n:ℝ),g x)| ≤ ε*(T:ℝ)
  have h₀' : (a 0 : ℝ) = 0 := by exact_mod_cast h₀
  rw [h₀'] at hSum
  rw [←hSum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |d j*v j-(∫ x in (a j:ℝ)..(a (j+1):ℝ),g x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, ε*d j := Finset.sum_le_sum fun j hj ↦ hDet j (Finset.mem_range.mp hj)
    _ = ε*(a n:ℝ) := by
      rw [←Finset.mul_sum]
      have hΔ := Finset.sum_range_sub (fun i ↦ (a i:ℝ)) n
      change (∑ j ∈ Finset.range n, d j) = (a n:ℝ)-(a 0:ℝ) at hΔ
      rw [hΔ,h₀',sub_zero]
    _ ≤ ε*(T:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hT) hε.le

end HalfSpaceKPZ.Polymer
