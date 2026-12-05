module

public import HalfSpaceKPZ.Polymer.OConnellYorEntranceRankTilt
public import HalfSpaceKPZ.Polymer.OConnellYorRankedPartitionInvariance
public import HalfSpaceKPZ.Polymer.OConnellYorRankedTemperature

/-! # Exact affine transport of ordinary line partitions -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Time dilation, a common time slope and arbitrary line-wise offsets
have explicit additive effects on the log partition. -/
theorem log_oyPartition_affineRescale (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (u : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (scale b : ℝ) (c : ℕ → ℝ) (base k : ℕ) {s t : ℝ} (hst : s < t) :
    log (oyPartition β (lineEnsembleAffineRescale f u τ scale b c) base k s t) =
      log (oyPartition (β*scale) f base k (u+τ*s) (u+τ*t)) - (k:ℝ)*log τ + β*b*(t-s) := by
  let a := u+τ*s
  let v := t-s
  have hv : 0 < v := sub_pos.mpr hst
  let g := lineEnsembleAffineRescale f u τ scale b c
  let G (j : ℕ) := (g j).comp ⟨fun q ↦ s+q,continuous_const.add continuous_id⟩
  let F (j : ℕ) := (f j).comp ⟨fun q ↦ a+q,continuous_const.add continuous_id⟩
  let S := oyScaledLines scale τ F
  let H := lineEnsembleAffineRescale S 0 1 1 b (fun _ ↦ 0)
  have hShift : oyPartition β G base k 0 v = oyPartition β g base k s t := by
    have h := oyPartition_translateTime β g base k s hv.le
    simpa only [G,v,add_zero,add_sub_cancel] using h
  have hGauge : oyPartition β G base k 0 v = oyPartition β H base k 0 v := by
    apply oyPartition_eq_of_lineIncrements β _ _ _ _ hv
    intro i _ p _ q _
    have hC (x : ℝ) : G i x = H i x+b*s+c i := by
      simp only [G,H,S,F,g,ContinuousMap.comp_apply,ContinuousMap.coe_mk,lineEnsembleAffineRescale,
        oyScaledLines,one_mul,zero_add,add_zero]
      rw [show u+τ*(s+x) = a+τ*x by unfold a; ring]
      ring
    rw [hC,hC]
    ring
  have hTemp : oyPartition β S base k 0 v = oyPartition 1 (oyScaledLines (β*scale) τ F) base k 0 v := by
    apply oyPartition_eq_of_eqOn_exponents β 1 _ _ _ _ _ _
    intro i _ _ p
    simp only [S,oyScaledLines,ContinuousMap.coe_mk,one_mul]
    rw [mul_assoc]
  have hvτ : 0 < τ*v := mul_pos hτ hv
  have hScale := oyRankedLogPartition_dilation k (0 : Fin (k+1)) hτ (β*scale)
    (fun i ↦ F (base+i)) hv
  rw [oyRankedLogPartition_top _ _ _ hvτ.le,oyRankedLogPartition_top _ _ _ hv.le] at hScale
  have hEq : oyScaledLines (β*scale) τ (fun i ↦ F (base+i)) =
      (fun i ↦ oyScaledLines (β*scale) τ F (base+i)) := rfl
  rw [hEq,oyPartition_shiftLines,oyPartition_shiftLines] at hScale
  simp only [Nat.add_zero,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero] at hScale
  have hEnd : a+τ*v = u+τ*t := by unfold a v; ring
  have hStart : oyPartition (β*scale) F base k 0 (τ*v) =
      oyPartition (β*scale) f base k (u+τ*s) (u+τ*t) := by
    have h := oyPartition_translateTime (β*scale) f base k a hvτ.le
    rw [add_zero,hEnd] at h
    exact h
  change log (oyPartition β g base k s t) = _
  rw [←hShift,hGauge,oyPartition_affineSlope β S b base k hv,
    log_mul (exp_ne_zero _) (oyPartition_pos β S base k hv).ne',log_exp,hTemp,←hStart]
  rw [sub_zero]
  change _ = log (oyPartition (β*scale) F base k 0 (τ*v))-(k:ℝ)*log τ+β*b*v
  linarith only [hScale]

/-- The log-partition increment loses the common clock Jacobian. -/
theorem log_oyPartition_affineRescale_increment (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (u : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (scale b : ℝ) (c : ℕ → ℝ) (base k : ℕ) {s y z : ℝ} (hy : s < y) (hz : s < z) :
    let g := lineEnsembleAffineRescale f u τ scale b c
    log (oyPartition β g base k s z)-log (oyPartition β g base k s y) =
      log (oyPartition (β*scale) f base k (u+τ*s) (u+τ*z))-
        log (oyPartition (β*scale) f base k (u+τ*s) (u+τ*y)) + β*b*(z-y) := by
  intro g
  dsimp only [g]
  rw [log_oyPartition_affineRescale β f u hτ scale b c base k hz,
    log_oyPartition_affineRescale β f u hτ scale b c base k hy]
  ring

end HalfSpaceKPZ.Polymer
