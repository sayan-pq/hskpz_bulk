module

public import HalfSpaceKPZ.Polymer.AiryRankedOneTimeTails
public import HalfSpaceKPZ.Polymer.AiryDiagonalLaplace
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Probability.DyadicEighthOscillation

/-! # Quantitative oscillation bounds for the stationary top Airy path -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def airyDiagonalExponentialIntegral : ℝ :=
  ∫ x : ℝ, exp x * airyKernel x x

private theorem airyDiagonal_nonneg (x : ℝ) : 0 ≤ airyKernel x x := by
  unfold airyKernel
  exact integral_nonneg fun z ↦ mul_self_nonneg _

private theorem airyDiagonalTrace_le_exp_tail (b : ℝ) :
    exp b * (∫ x in Ioi b, airyKernel x x) ≤ airyDiagonalExponentialIntegral := by
  have hI : Integrable (fun x : ℝ ↦ exp x * airyKernel x x) := by
    simpa only [one_mul] using (integral_exp_mul_airyKernel_diagonal one_pos).1
  rw [← integral_const_mul]
  exact (setIntegral_mono_on ((integrableOn_airyKernel_diagonal _).const_mul _)
    hI.integrableOn measurableSet_Ioi fun x hx ↦
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx.le) (airyDiagonal_nonneg x)).trans
    (setIntegral_le_integral hI (ae_of_all _ fun x ↦ mul_nonneg (exp_pos _).le (airyDiagonal_nonneg x)))

private theorem airyDiagonalTrace_ge_linear_left {b : ℝ} (hb : 0 ≤ b) :
    airyKernel 0 0 * b ≤ ∫ x in Ioi (-b), airyKernel x x := by
  calc
    _ = ∫ x in Ioc (-b) (0:ℝ), airyKernel 0 0 := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (neg_nonpos.mpr hb),zero_sub,neg_neg,mul_comm]
    _ ≤ ∫ x in Ioc (-b) 0, airyKernel x x :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        ((integrableOn_airyKernel_diagonal _).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc (fun x hx ↦ airyKernel_zero_le_diagonal hx.2)
    _ ≤ _ := setIntegral_mono_set (integrableOn_airyKernel_diagonal _)
      (Eventually.of_forall airyDiagonal_nonneg) (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)

/-- Two explicit exponential tail bounds for the actual stationary Airy
top path, uniform in its time coordinate. -/
theorem airyTop_oneTime_exponentialTails (s b : ℝ) (hb : 0 ≤ b) :
    airyRankedContinuousPathLaw {f | b < f 0 s} ≤ ENNReal.ofReal (exp (airyDiagonalExponentialIntegral-b)) ∧
    airyRankedContinuousPathLaw {f | f 0 s ≤ -b} ≤ ENNReal.ofReal (exp (-(airyKernel 0 0/2)*b)) := by
  have hEval (Q : Set ℝ) (mQ : MeasurableSet Q) :
      airyRankedContinuousPathLaw {f | f 0 s ∈ Q} =
        airyRankedProcessLaw {f | f (0,s) ∈ Q} := by
    let A := (fun f : ℕ × ℝ → ℝ ↦ f (0,s)) ⁻¹' Q
    have mA : MeasurableSet A := (measurable_pi_apply _) mQ
    change airyRankedContinuousPathLaw (airyRankedPathEvaluation ⁻¹' A) = airyRankedProcessLaw A
    rw [← Measure.map_apply measurable_airyRankedPathEvaluation mA,airyRankedContinuousPathLaw_map_eval]
  have hRight := (airyRankedProcessLaw_oneTime_tilt_tail_trace 0 s b 1 (exp b)
    zero_le_one le_rfl (one_le_exp_iff.mpr hb)).2
  have hA := airyDiagonalTrace_le_exp_tail b
  have hNN : 0 ≤ ∫ x in Ioi b, airyKernel x x := integral_nonneg airyDiagonal_nonneg
  have hRt : airyRankedProcessLaw.real {f | b < f (0,s)} ≤ exp (airyDiagonalExponentialIntegral-b) := by
    simp only [Nat.zero_add,pow_one] at hRight
    have hE : (exp b-1)*(∫ x in Ioi b, airyKernel x x) ≤ airyDiagonalExponentialIntegral :=
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hNN).trans hA
    have h := (le_div_iff₀ (exp_pos b)).mpr (hRight.trans (exp_le_exp.mpr hE))
    rwa [← exp_sub] at h
  have hLeft := (airyRankedProcessLaw_oneTime_tail_trace 0 s (-b)).1
  have hLt : airyRankedProcessLaw.real {f | f (0,s) ≤ -b} ≤ exp (-(airyKernel 0 0/2)*b) := by
    simp only [pow_zero,mul_one] at hLeft
    exact hLeft.trans (exp_le_exp.mpr (by linarith only [airyDiagonalTrace_ge_linear_left hb]))
  rw [show airyRankedContinuousPathLaw {f | b < f 0 s} = _ from hEval (Ioi b) measurableSet_Ioi,
    show airyRankedContinuousPathLaw {f | f 0 s ≤ -b} = _ from hEval (Iic (-b)) measurableSet_Iic]
  exact ⟨(ofReal_measureReal).symm.le.trans (ENNReal.ofReal_le_ofReal hRt),
    (ofReal_measureReal).symm.le.trans (ENNReal.ofReal_le_ofReal hLt)⟩

private theorem exists_windowAnchor (n : ℕ) {s : ℝ} (hs : |s| ≤ (n:ℝ)) :
    ∃ i : Fin (2*n+1), s ∈ Icc ((i.val:ℝ)-(n:ℝ)) ((i.val:ℝ)-(n:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  let j := ⌊s⌋
  have hJLo : -((n:ℕ):ℤ) ≤ j := Int.le_floor.mpr (by exact_mod_cast hl)
  have hJUp : j ≤ (n:ℤ) := by exact_mod_cast (Int.floor_le s).trans hu
  let k := (j+(n:ℤ)).toNat
  have hK : (k:ℤ) = j+(n:ℤ) := Int.toNat_of_nonneg (by omega)
  let i : Fin (2*n+1) := ⟨k,by omega⟩
  have he : (i.val:ℝ)-(n:ℝ) = (j:ℝ) := by
    have e : (k:ℝ) = (j:ℝ)+n := by exact_mod_cast hK
    change (k:ℝ)-(n:ℝ) = _
    linarith only [e]
  exact ⟨i, by rw [he]; exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩⟩

/-- The probability of an absolute excursion above twice a given level on
a window of radius `n` is bounded by the number of unit intervals times
one-time exponential tails and the eighth-moment modulus. -/
theorem exists_airyTop_growingWindow_tail_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (b : ℝ), 0 < b →
      airyRankedContinuousPathLaw {f | ∃ s ∈ Icc (-(n:ℝ)) n, 2*b < |f 0 s|} ≤
        ENNReal.ofReal (((2*n+1:ℕ):ℝ) *
          (exp (airyDiagonalExponentialIntegral-b) + exp (-(airyKernel 0 0/2)*b) + D/b^8)) := by
  obtain ⟨D,hD,hOsc⟩ := exists_measure_unitOscillation_le_of_eighthMoment
  let C := (549755814016:ℝ)*ouLocalAbsMomentConstant 4
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)
  refine ⟨D*C,mul_nonneg hD hC,fun n b hb ↦ ?_⟩
  let A (i : Fin (2*n+1)) : ℝ := (i.val:ℝ)-(n:ℝ)
  let E (i : Fin (2*n+1)) : Set (ℕ → C(ℝ,ℝ)) :=
    ({f | b < f 0 (A i)} ∪ {f | f 0 (A i) ≤ -b}) ∪
      {f | ∃ s ∈ Icc (A i) (A i+1), b < |f 0 s-f 0 (A i)|}
  have ht (i : Fin (2*n+1)) : airyRankedContinuousPathLaw (E i) ≤
      ENNReal.ofReal (exp (airyDiagonalExponentialIntegral-b) + exp (-(airyKernel 0 0/2)*b) + D*C/b^8) := by
    have hTail := airyTop_oneTime_exponentialTails (A i) b hb.le
    have hOsc' := hOsc (P := airyRankedContinuousPathLaw) (X := fun t f ↦ f 0 t)
      (ae_of_all _ fun f ↦ (f 0).continuous) (A i) C hC
      (fun s _ t _ ↦ airyRankedContinuousPathLaw_eighthMoment 0 s t) b hb
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hTail.1 hTail.2)) hOsc') |>.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  have hSub : {f : ℕ → C(ℝ,ℝ) | ∃ s ∈ Icc (-(n:ℝ)) n, 2*b < |f 0 s|} ⊆ ⋃ i, E i := by
    rintro f ⟨s,hs,h⟩
    obtain ⟨i,hi⟩ := exists_windowAnchor n (abs_le.mpr hs)
    refine mem_iUnion.mpr ⟨i,?_⟩
    by_cases h1 : b < f 0 (A i)
    · exact Or.inl (Or.inl h1)
    by_cases h2 : f 0 (A i) ≤ -b
    · exact Or.inl (Or.inr h2)
    refine Or.inr ⟨s,hi,?_⟩
    have ha : |f 0 (A i)| ≤ b := abs_le.mpr ⟨le_of_not_ge h2,le_of_not_gt h1⟩
    have hh := abs_sub_abs_le_abs_sub (f 0 s) (f 0 (A i))
    linarith only [ha,hh,h]
  refine (measure_mono hSub).trans ((measure_iUnion_le E).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ ↦ ht i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
  norm_cast

end HalfSpaceKPZ.Polymer
