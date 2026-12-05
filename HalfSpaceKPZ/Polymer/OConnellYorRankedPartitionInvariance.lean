module

public import HalfSpaceKPZ.Polymer.OConnellYorFiniteInsertionInvariance
public import HalfSpaceKPZ.Polymer.OConnellYorRankedGiventalRestart

/-! # The actual ranked O’Connell–Yor lines preserve arbitrary positive-start partition ratios -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Translate the clock of a line partition and both temporal endpoints. -/
theorem oyPartition_translateTime (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (a : ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    oyPartition β (fun i ↦ (f i).comp ⟨fun u ↦ a+u,continuous_const.add continuous_id⟩) base n s t =
      oyPartition β f base n (a+s) (a+t) := by
  induction n generalizing s t with
  | zero => simp only [oyPartition_zero,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  | succ n ih =>
    let g (i : ℕ) := (f i).comp ⟨fun u ↦ a+u,continuous_const.add continuous_id⟩
    have hst' : a+s ≤ a+t := add_le_add_right hst a
    rw [oyPartition_succ,oyPartition_succ,restrict_Ioo_eq_restrict_Ioc,restrict_Ioo_eq_restrict_Ioc,
      ←intervalIntegral.integral_of_le hst,←intervalIntegral.integral_of_le hst']
    let F (v : ℝ) := exp (β*(f (base+n+1) v-f (base+n+1) (a+s)))*oyPartition β f base n v (a+t)
    change _ = ∫ v in (a+s)..(a+t), F v
    have h := intervalIntegral.integral_comp_add_left (a := s) (b := t) F a
    rw [←h]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hst] at hv
    change exp (β*(g (base+n+1) v-g (base+n+1) s))*oyPartition β g base n v t = F (a+v)
    rw [ih hv.2]
    rfl

/-- The exact finite partition in the original drivers equals the
partition on the actual transformed ranked lines after a positive restart. -/
theorem oyPartition_rankedRestartedRow (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    oyPartition 1 (oyFiniteLineExtension (oyRankedRestartedRow n f ha)) 0 n s t =
      oyPartition 1 f 0 n (a+s) (a+t) := by
  let g (i : ℕ) := (f i).comp ⟨fun u ↦ a+u,continuous_const.add continuous_id⟩
  have hTime := oyPartition_translateTime 1 f 0 n a hst.le
  change oyPartition 1 g 0 n s t = oyPartition 1 f 0 n (a+s) (a+t) at hTime
  rw [←hTime]
  induction n generalizing f s t with
  | zero =>
    rw [oyPartition_zero,oyPartition_zero,
      show oyFiniteLineExtension (oyRankedRestartedRow 0 f ha) 0 = oyRankedRestartedRow 0 f ha 0 from
        oyFiniteLineExtension_at _ (0 : Fin 1)]
    have h (u : ℝ) (hu : 0 ≤ u) : oyRankedRestartedRow 0 f ha 0 u = g 0 u := by
      rw [oyRankedRestartedRow_apply_of_nonneg _ _ ha _ hu,oyRankedLogPartition_top 0 1 _
        (le_of_lt (add_pos_of_pos_of_nonneg ha hu)),oyPartition_zero,log_exp,one_mul,h₀,sub_zero]
      rfl
    rw [h s hs,h t (hs.trans hst.le)]
  | succ n ih =>
    let X := oyRankedRestartedRow (n+1) f ha
    let Y := oyRankedRestartedRow n (fun i ↦ f (i+1)) ha
    let x (i : Fin (n+2)) := X i 0
    let W := oyGiventalFiniteInsertion (n+1) x Y (g 0)
    have hEq : oyPartition 1 (oyFiniteLineExtension X) 0 (n+1) s t =
        oyPartition 1 (oyFiniteLineExtension W) 0 (n+1) s t := by
      apply oyPartition_eq_of_lineIncrements 1 _ _ _ _ hst
      intro j hj u hu v hv
      let i : Fin (n+2) := ⟨j,by have h := hj.2; omega⟩
      change (oyFiniteLineExtension X i.val) v-(oyFiniteLineExtension X i.val) u =
        (oyFiniteLineExtension W i.val) v-(oyFiniteLineExtension W i.val) u
      rw [oyFiniteLineExtension_at,oyFiniteLineExtension_at]
      exact congrArg₂ Sub.sub
        (oyRankedRestartedRow_eq_finiteInsertion n f h₀ ha v (hs.trans hv.1) i)
        (oyRankedRestartedRow_eq_finiteInsertion n f h₀ ha u (hs.trans hu.1) i)
    change oyPartition 1 (oyFiniteLineExtension X) 0 (n+1) s t = oyPartition 1 g 0 (n+1) s t
    rw [hEq,oyPartition_finiteInsertion (n+1) x (g 0) Y hs hst,
      oyPartition_succ_last,oyPartition_succ_last,oyFiniteLineExtension_cons_head]
    have hLeft (v : ℝ) : oyPartition 1 (oyFiniteLineExtension (Fin.cons (g 0) Y)) 1 n s v =
        oyPartition 1 (oyFiniteLineExtension Y) 0 n s v := by
      rw [←oyPartition_shiftLines 1 (oyFiniteLineExtension (Fin.cons (g 0) Y)) 1 0 n s v]
      simp only [Nat.add_comm 1,oyFiniteLineExtension_cons_tail]
    simp_rw [hLeft]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have hTail : oyPartition 1 (oyFiniteLineExtension Y) 0 n s v = oyPartition 1 g 1 n s v := by
      rw [←oyPartition_shiftLines 1 g 1 0 n s v]
      simpa only [Nat.add_comm 1] using ih (fun i ↦ f (i+1)) (fun i ↦ h₀ (i+1)) hs hv.1
        (oyPartition_translateTime 1 (fun i ↦ f (i+1)) 0 n a hv.1.le)
    dsimp only
    rw [hTail]

/-- Two endpoints for one source can be compared on the actual
ranked curves without a partition-normalization error. -/
theorem oyPartition_rankedRestartedRow_logIncrement (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) {a : ℝ} (ha : 0 < a) {s y z : ℝ} (hs : 0 ≤ s)
    (hsy : s < y) (hyz : y ≤ z) :
    log (oyPartition 1 f 0 n (a+s) (a+z))-log (oyPartition 1 f 0 n (a+s) (a+y)) =
      log (oyPartition 1 (oyFiniteLineExtension (oyRankedRestartedRow n f ha)) 0 n s z)-
        log (oyPartition 1 (oyFiniteLineExtension (oyRankedRestartedRow n f ha)) 0 n s y) := by
  rw [oyPartition_rankedRestartedRow n f h₀ ha hs hsy,
    oyPartition_rankedRestartedRow n f h₀ ha hs (hsy.trans_le hyz)]

end HalfSpaceKPZ.Polymer
