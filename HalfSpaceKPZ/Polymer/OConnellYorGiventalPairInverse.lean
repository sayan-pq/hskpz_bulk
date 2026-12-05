module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEnergy
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Recover the stopped inputs of one adjacent insertion -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- The positive inverse mass from an observed pair and its terminal
hidden lower value. -/
@[expose] def oyGiventalPairInverseMass (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y : ℝ) (s : ℝ) : ℝ :=
  exp (v T-y)+∫ r in min (max 0 s) (T:ℝ)..(T:ℝ), exp (v r-u r)

theorem oyGiventalPairInverseMass_pos (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y s : ℝ) :
    0 < oyGiventalPairInverseMass T u v y s :=
  add_pos_of_pos_of_nonneg (exp_pos _)
    (intervalIntegral.integral_nonneg (min_le_right _ _) fun _ _ ↦ exp_nonneg _)

theorem continuous_oyGiventalPairInverseMass (T : ℝ≥0) :
    Continuous (fun p : (C(ℝ,ℝ) × C(ℝ,ℝ) × ℝ) × ℝ ↦
      oyGiventalPairInverseMass T p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let D := C(ℝ,ℝ) × C(ℝ,ℝ) × ℝ
  let G (p : D) (s : ℝ) := exp (p.2.1 s-p.1 s)
  have cG : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    change Continuous (fun p : (C(ℝ,ℝ) × C(ℝ,ℝ) × ℝ) × ℝ ↦ exp (p.1.2.1 p.2-p.1.1 p.2))
    fun_prop
  have hI := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := (T:ℝ)) cG
  have hJ : Continuous (fun p : D × ℝ ↦ min (max 0 p.2) (T:ℝ)) :=
    (continuous_const.max continuous_snd).min continuous_const
  have hW : Continuous (fun p : D × ℝ ↦ exp (p.1.2.1 T-p.1.2.2)) := by
    change Continuous (fun p : (C(ℝ,ℝ) × C(ℝ,ℝ) × ℝ) × ℝ ↦ exp (p.1.2.1 T-p.1.2.2))
    fun_prop
  have hEq (p : D × ℝ) : oyGiventalPairInverseMass T p.1.1 p.1.2.1 p.1.2.2 p.2 =
      exp (p.1.2.1 T-p.1.2.2) -
        (∫ r in (T:ℝ)..min (max 0 p.2) (T:ℝ), G p.1 r) := by
    rw [oyGiventalPairInverseMass,intervalIntegral.integral_symm (T:ℝ) (min (max 0 p.2) (T:ℝ)),
      sub_eq_add_neg]
    rfl
  simp_rw [hEq]
  exact hW.sub (hI.comp (continuous_fst.prodMk hJ))

/-- The lower input path is recovered from the terminal lower value
and the two transformed paths. -/
@[expose] def oyGiventalPairRecoverLower (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y : ℝ) : C(ℝ,ℝ) :=
  ⟨fun s ↦ v s-log (oyGiventalPairInverseMass T u v y s),by
    have cA : Continuous (oyGiventalPairInverseMass T u v y) :=
      (continuous_oyGiventalPairInverseMass T).comp (continuous_const (y := (u,v,y)) |>.prodMk continuous_id)
    exact v.continuous.sub (cA.log fun s ↦ (oyGiventalPairInverseMass_pos T u v y s).ne')⟩

/-- The first input path is recovered by subtracting the logarithm of
the inverse mass ratio from the first transformed path. -/
@[expose] def oyGiventalPairRecoverFresh (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y : ℝ) : C(ℝ,ℝ) :=
  ⟨fun s ↦ u s-log (oyGiventalPairInverseMass T u v y 0/oyGiventalPairInverseMass T u v y s), by
    have cA : Continuous (oyGiventalPairInverseMass T u v y) :=
      (continuous_oyGiventalPairInverseMass T).comp (continuous_const (y := (u,v,y)) |>.prodMk continuous_id)
    exact u.continuous.sub ((continuous_const.div cA fun s ↦ (oyGiventalPairInverseMass_pos T u v y s).ne').log
      fun s ↦ (div_pos (oyGiventalPairInverseMass_pos T u v y 0)
        (oyGiventalPairInverseMass_pos T u v y s)).ne')⟩

/-- The inverse recovers the original paths on the observed window. -/
theorem oyGiventalPairRecover_forward (T : ℝ≥0) (x₂ : ℝ) (d y : C(ℝ,ℝ))
    {s : ℝ} (hs : s ∈ Icc 0 (T:ℝ)) :
    let L := finiteInsertionCorrection d y
    let U := d+L
    let V := finiteInsertionDriver x₂ (y-L)
    oyGiventalPairRecoverLower T U V (y T) s = y s ∧
      oyGiventalPairRecoverFresh T U V (y T) s = d s := by
  intro L U V
  have hEval (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) :
      oyGiventalPairInverseMass T U V (y T) t = exp (V t-y t) := by
    have hT := oyGiventalFiniteInsertion_lastLinkAction x₂ d y T.coe_nonneg
    have ht' := oyGiventalFiniteInsertion_lastLinkAction x₂ d y ht.1
    change exp (x₂-y 0) = exp (V T-y T)+(∫ r in 0..(T:ℝ),exp (V r-U r)) at hT
    change exp (x₂-y 0) = exp (V t-y t)+(∫ r in 0..t,exp (V r-U r)) at ht'
    have cF : Continuous (fun r ↦ exp (V r-U r)) := continuous_exp.comp (V.continuous.sub U.continuous)
    have hAdd : (∫ r in 0..t,exp (V r-U r)) +(∫ r in t..(T:ℝ),exp (V r-U r)) =
        ∫ r in 0..(T:ℝ),exp (V r-U r) :=
      intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable _ _) (cF.intervalIntegrable _ _)
    rw [oyGiventalPairInverseMass,max_eq_right ht.1,min_eq_left ht.2]
    linarith
  constructor
  · change V s-log (oyGiventalPairInverseMass T U V (y T) s) = y s
    rw [hEval s hs,log_exp]
    ring
  · change U s-log (oyGiventalPairInverseMass T U V (y T) 0/oyGiventalPairInverseMass T U V (y T) s) = d s
    rw [hEval 0 ⟨le_rfl,T.coe_nonneg⟩,hEval s hs,←exp_sub,log_exp]
    have hV (t : ℝ) : V t = x₂+y t-y 0-L t := by
      unfold V
      rw [finiteInsertionDriver_apply]
      simp only [sub_apply,L,finiteInsertionCorrection_zero,sub_zero]
      ring
    have hL₀ : L 0 = 0 := finiteInsertionCorrection_zero _ _
    change d s+L s-(V 0-y 0-(V s-y s)) = d s
    rw [hV 0,hV s,hL₀]
    ring

/-- Applying the forward correction to the recovered inputs returns
the transformed pair throughout the same observation window. -/
theorem oyGiventalPairRecover_backward (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 (T:ℝ)) :
    let d := oyGiventalPairRecoverFresh T u v y
    let h := oyGiventalPairRecoverLower T u v y
    let L := finiteInsertionCorrection d h
    let U := d+L
    let V := finiteInsertionDriver (v 0) (h-L)
    U s = u s ∧ V s = v s ∧ h T = y := by
  intro d h L U V
  let B (s : ℝ) := exp (v T-y)+∫ r in s..(T:ℝ), exp (v r-u r)
  have cE : Continuous (fun r ↦ exp (v r-u r)) := continuous_exp.comp (v.continuous.sub u.continuous)
  have hB (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) : oyGiventalPairInverseMass T u v y t = B t := by
    rw [oyGiventalPairInverseMass,max_eq_right ht.1,min_eq_left ht.2]
  have hP (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) : 0 < B t :=
    hB t ht ▸ oyGiventalPairInverseMass_pos T u v y t
  have h0 : 0 ∈ Icc (0:ℝ) (T:ℝ) := ⟨le_rfl,T.coe_nonneg⟩
  have h'' (r : ℝ) (hr : r ∈ Icc 0 (T:ℝ)) : h r = v r-log (B r) := by
    change v r-log (oyGiventalPairInverseMass T u v y r) = _
    rw [hB r hr]
  have hd (r : ℝ) (hr : r ∈ Icc 0 (T:ℝ)) : d r = u r-log (B 0/B r) := by
    change u r-log (oyGiventalPairInverseMass T u v y 0/oyGiventalPairInverseMass T u v y r) = _
    rw [hB 0 h0,hB r hr]
  have hE (r : ℝ) (hr : r ∈ Icc 0 (T:ℝ)) : exp (h r-d r) = B 0 * exp (v r-u r)/(B r)^2 := by
    have hDiff : h r-d r = ((v r-u r)+log (B 0))-(log (B r)+log (B r)) := by
      rw [h'' r hr,hd r hr,log_div (hP 0 h0).ne' (hP r hr).ne']
      ring
    rw [hDiff,exp_sub,exp_add,exp_log (hP 0 h0),exp_add,exp_log (hP r hr),pow_two,mul_comm (exp _)]
  let K (r : ℝ) := B 0/B r
  have hK (r : ℝ) (hr : r ∈ uIcc 0 s) : HasDerivAt K (exp (h r-d r)) r := by
    rw [uIcc_of_le hs.1] at hr
    have hr' : r ∈ Icc 0 (T:ℝ) := ⟨hr.1,hr.2.trans hs.2⟩
    have hB' : HasDerivAt B (-exp (v r-u r)) r :=
      (intervalIntegral.integral_hasDerivAt_left (cE.intervalIntegrable r T)
        cE.stronglyMeasurable.stronglyMeasurableAtFilter cE.continuousAt).const_add _
    rw [hE r hr']
    convert ((hasDerivAt_const r (B 0)).div hB' (hP r hr').ne') using 1
    ring
  have hK₀ : K 0 = 1 := div_self (hP 0 h0).ne'
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hK
    ((continuous_exp.comp (h.continuous.sub d.continuous)).intervalIntegrable _ _)
  rw [hK₀] at hInt
  have hL : L s = log (B 0/B s) := by
    unfold L
    rw [finiteInsertionCorrection_apply,max_eq_right hs.1,hInt]
    congr 1
    change 1+(B 0/B s-1) = _
    ring
  refine ⟨?_,?_,?_⟩
  · change d s+L s = u s
    rw [hd s hs,hL,sub_add_cancel]
  · unfold V
    rw [finiteInsertionDriver_apply]
    simp only [sub_apply,L,finiteInsertionCorrection_zero,sub_zero]
    rw [h'' s hs,h'' 0 h0,hL,log_div (hP 0 h0).ne' (hP s hs).ne']
    ring
  · rw [h'' T ⟨T.coe_nonneg,le_rfl⟩]
    unfold B
    rw [intervalIntegral.integral_same,add_zero,log_exp]
    ring

end HalfSpaceKPZ.Polymer
