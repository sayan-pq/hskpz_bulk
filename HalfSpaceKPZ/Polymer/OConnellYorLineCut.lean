module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
import Mathlib.MeasureTheory.Integral.Prod

/-! # The exact finite-temperature cut at a fixed rank -/

public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem integral_ordered_pair_swap {s t : ℝ} {F : ℝ × ℝ → ℝ} (cF : Continuous F) :
    (∫ v in Ioo s t, ∫ u in Ioo v t, F (v,u)) = ∫ u in Ioo s t, ∫ v in Ioo s u, F (v,u) := by
  let μ := volume.restrict (Ioo s t : Set ℝ)
  let O : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have mO : MeasurableSet O := measurableSet_lt measurable_fst measurable_snd
  have hInt : Integrable F (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (cF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h := integral_integral_swap (f := fun v u ↦ O.indicator F (v,u)) (hInt.indicator mO)
  have hLeft : (∫ v, ∫ u, O.indicator F (v,u) ∂μ ∂μ) = ∫ v in Ioo s t, ∫ u in Ioo v t, F (v,u) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with v hv
    have he : (fun u ↦ O.indicator F (v,u)) = (Ioi v).indicator (fun u ↦ F (v,u)) := by
      funext u
      rfl
    have hSet : Ioi v ∩ Ioo s t = Ioo v t := by
      ext u
      simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hv.1.trans h.1,h.2⟩⟩
    rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hSet]
  have hRight : (∫ u, ∫ v, O.indicator F (v,u) ∂μ ∂μ) = ∫ u in Ioo s t, ∫ v in Ioo s u, F (v,u) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
    have he : (fun v ↦ O.indicator F (v,u)) = (Iio u).indicator (fun v ↦ F (v,u)) := by
      funext v
      rfl
    have hSet : Iio u ∩ Ioo s t = Ioo s u := by
      ext v
      simp only [mem_inter_iff,mem_Iio,mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,h.2.trans hu.2⟩⟩
    rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hSet]
  rw [hLeft,hRight] at h
  exact h

/-- Integrating over the time when a path enters the lower block splits
its partition function into the two contiguous block partition functions. -/
theorem oyPartition_lineCut (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (s t : ℝ) :
    oyPartition β f base (k+1+l) s t =
      ∫ u in Ioo s t, oyPartition β f (base+k+1) l s u * oyPartition β f base k u t := by
  induction l generalizing s with
  | zero =>
    simpa only [Nat.add_zero,oyPartition_zero,add_assoc] using oyPartition_succ β f base k s t
  | succ l ih =>
    let A (v : ℝ) := exp (β*(f (base+(k+1+(l+1))) v-f (base+(k+1+(l+1))) s))
    let F (p : ℝ × ℝ) := A p.1*oyPartition β f (base+k+1) l p.1 p.2*oyPartition β f base k p.2 t
    have cA : Continuous A := continuous_exp.comp
      ((f (base+(k+1+(l+1)))).continuous.sub continuous_const |>.const_mul β)
    have cF : Continuous F := (cA.comp continuous_fst).mul
      ((continuous_oyPartition (base+k+1) l).comp (f := fun p : ℝ × ℝ ↦ (β,f,p)) (by fun_prop)) |>.mul
      ((continuous_oyPartition base k).comp (f := fun p : ℝ × ℝ ↦ (β,f,(p.2,t))) (by fun_prop))
    have hbase : base+(k+1+(l+1)) = (base+k+1)+(l+1) := by omega
    rw [show k+1+(l+1)=k+1+l+1 by omega,oyPartition_succ β f base (k+1+l)]
    calc
      _ = ∫ v in Ioo s t, ∫ u in Ioo v t, F (v,u) := by
        apply integral_congr_ae
        filter_upwards with v
        change A v*oyPartition β f base (k+1+l) v t = _
        rw [ih v,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with u
        exact (mul_assoc _ _ _).symm
      _ = ∫ u in Ioo s t, ∫ v in Ioo s u, F (v,u) := integral_ordered_pair_swap cF
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with u
        rw [oyPartition_succ β f (base+k+1) l s u,← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with v
        simp only [F,A,hbase]

end HalfSpaceKPZ.Polymer
