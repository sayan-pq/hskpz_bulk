module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepFreezeBound
public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionTail
import HalfSpaceKPZ.Probability.ExponentialTailFirstMoment

/-! # Expected terminal charge on a frozen sweep step -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Brownian drivers on which the last sweep maximum is already final
at `s`, restricted to a terminal diameter cap `D`. -/
@[expose] def brownianMelonDriverCappedFrozen (j : ℕ) (s t : ℝ≥0) (D : ℝ) :
    Set (ℕ → C(ℝ≥0,ℝ)) := {p |
  let g := lineEnsembleTropicalPitmanSequence (brownianMelonDriverLines p) 0
    (lineEnsembleTropicalSweepOrder 1 j)
  brownianMelonDriverTerminalDiameter j t p ≤ D ∧
    pitmanRunningMaximum (g 1-g 0) 0 (t:ℝ) = pitmanRunningMaximum (g 1-g 0) 0 (s:ℝ)}

/-- The final sweep event can be read using measurable endpoint values. -/
theorem measurableSet_brownianMelonDriverCappedFrozen (j : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (D : ℝ) :
    MeasurableSet (brownianMelonDriverCappedFrozen j s t D) := by
  let L (u : ℝ≥0) (p : ℕ → C(ℝ≥0,ℝ)) :=
    lineEnsembleLastPassage (brownianMelonDriverLines p) 0 (j+1) 0 (u:ℝ)
  let I (u : ℝ≥0) (p : ℕ → C(ℝ≥0,ℝ)) := p 0 u
  have mL (u : ℝ≥0) : Measurable (L u) := measurable_brownianMelonDriverLastPassage ..
  have mI (u : ℝ≥0) : Measurable (I u) := (ContinuousMap.measurable_eval u).comp (measurable_pi_apply 0)
  have mDiameter : Measurable (brownianMelonDriverTerminalDiameter j t) :=
    ((measurable_pi_apply (Fin.last (j+1))).comp (measurable_brownianMelonDriverTimeRow (j+1) t)).sub
      ((measurable_pi_apply (0 : Fin (j+2))).comp (measurable_brownianMelonDriverTimeRow (j+1) t))
  have hSet : brownianMelonDriverCappedFrozen j s t D =
      {p | brownianMelonDriverTerminalDiameter j t p ≤ D} ∩
        {p | L t p-L s p = I t p-I s p} := by
    ext p
    have h := pitmanRunningMaximum_lineEnsembleTropicalSweep_frozen_iff
      (brownianMelonDriverLines p) 0 j s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
    exact and_congr_right fun _ ↦ by
      simpa only [L,I,Nat.zero_add,mem_ofPred_eq,brownianMelonDriverLines,
        ContinuousMap.coe_mk,Real.toNNReal_coe] using h
  rw [hSet]
  exact (measurableSet_le mDiameter measurable_const).inter
    (measurableSet_eq_fun (mL t |>.sub (mL s)) (mI t |>.sub (mI s)))

theorem measurable_brownianMelonDriverTopDeletionGap (j : ℕ) (t : ℝ≥0) :
    Measurable (brownianMelonDriverDeletionGap j t (Fin.last j)) := by
  let f (p : ℕ → C(ℝ≥0,ℝ)) (k : ℕ) := brownianMelonDriverLines p (k+1)
  have mf : Measurable f := Measurable.of_eval fun k ↦
    (measurable_pi_apply (k+1)).comp measurable_brownianMelonDriverLines
  have mTop : Measurable (fun p ↦ brownianMelonDriverTimeRow (j+1) t p (Fin.last (j+1))) :=
    (measurable_pi_apply (Fin.last (j+1))).comp (measurable_brownianMelonDriverTimeRow (j+1) t)
  have mSuffix : Measurable (fun p ↦ lineEnsembleTropicalMelon (f p) 0 j 0 0 (t:ℝ)) :=
    ((((continuous_eval_const (t:ℝ)).comp (continuous_apply (0:ℕ))).comp
      (continuous_lineEnsembleTropicalMelon 0 0 j)).measurable).comp mf
  have hRead (p : ℕ → C(ℝ≥0,ℝ)) : brownianMelonDriverDeletionGap j t (Fin.last j) p =
      brownianMelonDriverTimeRow (j+1) t p (Fin.last (j+1))-
        lineEnsembleTropicalMelon (f p) 0 j 0 0 (t:ℝ) := by
    simp only [brownianMelonDriverDeletionGap,Fin.succ_last,Fin.rev_last,Fin.val_zero]
    rfl
  rw [funext hRead]
  exact mTop.sub mSuffix

/-- The expected top deletion gap carried by a frozen final step is at
most `4D/j` times the square root of its capped freeze probability bound. -/
theorem lintegral_brownianMelonDriverTopDeletionGap_cappedFrozen_le
    {j : ℕ} (hj : 0 < j) {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) {D : ℝ} (hD : 0 < D)
    (hScale : ((j:ℝ)+1)*((t:ℝ)-(s:ℝ)) ≤ 4*D^2) :
    let Δ := (t:ℝ)-(s:ℝ)
    let b := ((j:ℝ)+1)*Δ/(8*D)
    let P := min 1 (Real.exp (-(((j:ℝ)+1)^2*Δ/(16*D^2)))+Δ^2*gaussianFourthMoment/b^4)
    ∫⁻ p in brownianMelonDriverCappedFrozen j s t D,
      ENNReal.ofReal (brownianMelonDriverDeletionGap j t (Fin.last j) p) ∂brownianMelonDriverLaw ≤
      ENNReal.ofReal (4*D*√P/(j:ℝ)) := by
  intro Δ b P
  let A := brownianMelonDriverCappedFrozen j s t D
  let μ := brownianMelonDriverLaw
  let G := brownianMelonDriverDeletionGap j t (Fin.last j)
  let a := (j:ℝ)/(2*D)
  have hP : 0 ≤ P := by
    unfold P
    exact le_min zero_le_one (add_nonneg (Real.exp_nonneg _) (by positivity [gaussianFourthMoment_nonneg]))
  have ha : 0 < a := by unfold a; positivity
  have mG : Measurable G := measurable_brownianMelonDriverTopDeletionGap j t
  have hMass : μ.restrict A univ ≤ ENNReal.ofReal P := by
    rw [Measure.restrict_apply_univ]
    have h := measure_brownianMelonDriver_lastSweepStep_frozen_le j hs hst hD hScale
    change μ A ≤ ENNReal.ofReal (Real.exp (-(((j:ℝ)+1)^2*Δ/(16*D^2))))+
      ENNReal.ofReal (Δ^2*gaussianFourthMoment/b^4) at h
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity [gaussianFourthMoment_nonneg])] at h
    unfold P
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
    exact le_min (show μ A ≤ 1 from prob_le_one) h
  have ht : 0 < t := hs.trans hst
  have hPos : 0 ≤ᵐ[μ.restrict A] G := ae_restrict_of_ae
    (ae_brownianMelonDriver_deletionGap_nonneg j ht (Fin.last j))
  have hTail (u : ℝ) (hu : 0 < u) :
      μ.restrict A {p | u < G p} ≤ ENNReal.ofReal (Real.exp (-a*u)) := by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const mG)]
    have hSub : {p | u < G p} ∩ A ⊆ {p | brownianMelonDriverTerminalDiameter j t p ≤ D ∧ u < G p} := by
      rintro p ⟨hu,hA⟩
      exact ⟨hA.1,hu⟩
    refine (measure_mono hSub).trans ?_
    have h := measure_brownianMelonDriver_deletionGap_le j ht (Fin.last j) (L := D) hu.le
    simp only [Fin.val_last,Nat.sub_self,pow_zero,one_mul] at h
    have he : -((j:ℝ)*u/(2*D)) = -a*u := by unfold a; ring
    rwa [he] at h
  refine (lintegral_ofReal_le_sqrt_mass_of_exp_tail (μ.restrict A) mG.aemeasurable hPos hP ha hMass hTail).trans_eq ?_
  congr 1
  unfold a
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  field_simp
  ring

end HalfSpaceKPZ.Polymer
