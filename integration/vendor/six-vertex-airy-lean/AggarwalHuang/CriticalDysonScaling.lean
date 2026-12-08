import AggarwalHuang.CriticalUpperLimit
import AggarwalHuang.DysonGapComparison
import SixVertexJams.BrownianCompactInterval

/-!
# Exact time and particle scales in the Dyson upper comparison
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem criticalTimeScale_cube (m : ℕ) : criticalTimeScale m^3 = criticalCount m := by
  unfold criticalTimeScale
  rw [← Real.rpow_mul_natCast (criticalCount_pos m).le]
  norm_num

theorem criticalTimeScale_sq_eq_rpow (m : ℕ) :
    criticalTimeScale m^2 = criticalCount m^(2/3:ℝ) := by
  unfold criticalTimeScale
  rw [← Real.rpow_mul_natCast (criticalCount_pos m).le]
  congr 1
  norm_num

/-- Dyson starting coordinates obtained from the physical cut data, in
ascending order and shifted so that the bottom normalized height is -C. -/
def criticalDysonInitial {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  criticalTimeScale m*(x i.rev-x (Fin.last m))-criticalCount m*dysonSquareRootCutoff

theorem criticalDysonInitial_div_count {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    criticalDysonInitial x i / criticalCount m =
      (x i.rev-x (Fin.last m))/criticalCount m^(2/3:ℝ)-dysonSquareRootCutoff := by
  have hN := criticalCount_pos m
  have hT := criticalTimeScale_pos m
  rw [← criticalTimeScale_sq_eq_rpow,criticalDysonInitial,← criticalTimeScale_cube]
  field_simp [hT.ne']

/-- The support and interval hypotheses of (4.19) for the translated
and scaled starting configuration of the Dyson motion. -/
def HasSquareRootDysonEmpirical {m : ℕ} (η : ℝ) (x : Fin (m+1) → ℝ) : Prop :=
  let N := criticalCount m
  (∀ i, ∃ y ∈ squareRootEdgeMeasure.support, |x i/N-y| ≤ η) ∧
    ∀ p q : ℝ, p ≤ q →
      |((Finset.univ.filter fun i => x i/N ∈ Icc p q).card:ℝ)/N -
        squareRootEdgeMeasure.real (Icc p q)| ≤ η

theorem hasSquareRootDysonEmpirical_of_criticalData {m : ℕ} {δ : ℝ}
    {x : Fin (m+1) → ℝ} (hData : HasCriticalDysonData m δ x) :
    HasSquareRootDysonEmpirical
      (max (2*δ) (2*((3/(2*dysonSquareRootCutoff))*(2*δ)+1/criticalCount m)))
      (criticalDysonInitial x) := by
  classical
  have hV (i : Fin (m+1)) := criticalDysonInitial_div_count x i
  unfold HasSquareRootDysonEmpirical
  simp_rw [hV]
  refine ⟨fun i => ?_, fun p q hpq => ?_⟩
  · obtain ⟨y,hy,hNear⟩ := hData.1 i.rev
    exact ⟨y,hy,hNear.trans (le_max_left _ _)⟩
  · let w (i : Fin (m+1)) :=
      (x i-x (Fin.last m))/criticalCount m^(2/3:ℝ)-dysonSquareRootCutoff
    have he : (Finset.univ.filter fun (i : Fin (m+1)) => w i.rev ∈ Icc p q).card =
        (Finset.univ.filter fun (i : Fin (m+1)) => w i ∈ Icc p q).card := by
      apply Finset.card_bij (fun i _ => i.rev)
      · intro i h
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h
      · intro i _ j _ he
        exact Fin.rev_injective he
      · intro j hj
        refine ⟨j.rev,?_,Fin.rev_rev _⟩
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_rev] using hj
    change |((Finset.univ.filter fun (i : Fin (m+1)) => w i.rev ∈ Icc p q).card:ℝ)/criticalCount m -
      squareRootEdgeMeasure.real (Icc p q)| ≤ _
    rw [he]
    exact (hData.2 p q hpq).trans (le_max_right _ _)

theorem criticalUnitTime_coe_of_mem {s b t : ℝ} (hsb : s < b) (ht : t ∈ Icc s b) :
    (criticalUnitTime s b t : ℝ) = (t-s)/(b-s) := by
  rw [criticalUnitTime,dif_pos hsb,dif_pos ht,unitTimeOfInterval_val]

/-- The unit-window Dyson law, expressed at time εN and at physical
height scale N^(-1/3). The common height shift cancels in each gap. -/
theorem dysonCut_gapTail_eq_criticalInitial {m k : ℕ} (hk : k ≤ m)
    {s b t ε : ℝ} (hst : s < t) (htb : t < b)
    (hTime : t-s = ε*criticalTimeScale m)
    (x : Fin (m+1) → ℝ) (hx : StrictAnti x) (σ : ℝ) (r : Fin k → ℝ) :
    let u := criticalUnitTime s b t
    let d := Real.sqrt (b-s)
    let X : closedChamber (m+1) := ⟨fun i => x i.rev/d,
      fun _ _ hij => div_le_div_of_nonneg_right (hx.antitone (Fin.rev_le_rev.mpr hij)) (Real.sqrt_nonneg _)⟩
    let Z : closedChamber (m+1) := ⟨criticalDysonInitial x,fun _ _ hij =>
      add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
        (hx.antitone (Fin.rev_le_rev.mpr hij)) _) (criticalTimeScale_pos m).le) _⟩
    dysonMotionMeasure u X (dysonGapObservation (σ*d) hk ⁻¹' Ici r) =
      dysonMotionMeasure (ε*criticalCount m) Z
        (dysonGapObservation (σ/criticalTimeScale m) hk ⁻¹' Ici r) := by
  intro u d X Z
  let N := criticalCount m
  let S := criticalTimeScale m
  have hsb : s < b := hst.trans htb
  have htu : (u:ℝ) = (t-s)/(b-s) := criticalUnitTime_coe_of_mem hsb ⟨hst.le,htb.le⟩
  have hu : 0 < (u:ℝ) := by rw [htu]; exact div_pos (sub_pos.mpr hst) (sub_pos.mpr hsb)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hsb)
  have hS : 0 < S := criticalTimeScale_pos m
  let c := d*S
  have hc : 0 < c := mul_pos hd hS
  have hD : d^2 = b-s := Real.sq_sqrt (sub_nonneg.mpr hsb.le)
  have hT : c^2*(u:ℝ) = ε*N := by
    rw [htu, hTime, show c^2 = d^2*S^2 by dsimp only [c]; ring, hD]
    change (b-s)*S^2*(ε*S/(b-s)) = ε*N
    calc
      _ = ε*S^3 := by
        field_simp [(sub_pos.mpr hsb).ne']
      _ = _ := by rw [show S^3 = N from criticalTimeScale_cube m]
  let Y := scaleChamberPoint c hc.le X
  let q := -S*x (Fin.last m)-N*dysonSquareRootCutoff
  have hXZ : shiftDysonChamber q Y = Z := by
    apply Subtype.ext
    funext i
    change d*S*(x i.rev/d)+(-S*x (Fin.last m)-N*dysonSquareRootCutoff) =
      S*(x i.rev-x (Fin.last m))-N*dysonSquareRootCutoff
    field_simp [hd.ne']
    ring
  have hShift := dysonMotionMeasure_map_shift (show 0 < ε*N from hT ▸ mul_pos (sq_pos_of_pos hc) hu)
    q Y
  rw [hXZ] at hShift
  have hScale := dysonMotionMeasure_map_mul hc hu X
  rw [hT] at hScale
  let E := dysonGapObservation (σ/S) hk ⁻¹' Ici r
  have hE : MeasurableSet E := measurable_dysonGapObservation _ _ measurableSet_Ici
  rw [← hShift, Measure.map_apply (continuous_shiftDysonCoordinates q).measurable hE]
  have hPre : shiftDysonCoordinates q ⁻¹' E = E := by
    ext z
    change dysonGapObservation (σ/S) hk (shiftDysonCoordinates q z) ∈ Ici r ↔
      dysonGapObservation (σ/S) hk z ∈ Ici r
    rw [dysonGapObservation_shift]
  rw [hPre, ← hScale, Measure.map_apply
    (show Measurable (fun (z : Fin (m+1) → ℝ) i => c*z i) from
      Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)) hE]
  congr 1
  ext z
  change dysonGapObservation (σ*d) hk z ∈ Ici r ↔ dysonGapObservation (σ/S) hk
    (fun i => c*z i) ∈ Ici r
  rw [dysonGapObservation_mul, show σ/S*c = σ*d by dsimp only [c]; field_simp [hS.ne']]

end

end AggarwalHuang
