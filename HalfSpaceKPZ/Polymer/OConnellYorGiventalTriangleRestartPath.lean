module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceTriangle
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteStability
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerPathRestart
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalPairWindow

/-! # Restart an arbitrary finite Givental triangle with common Brownian drivers -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Restart one row of an arbitrary finite triangle. The first driver
enters the top row and the tail drivers restart its hidden subtriangle. -/
@[expose] def oyGiventalRestartTrianglePath : (n : ℕ) → (Fin (n+1) → ℝ) →
    OYEntranceTriangle n → (Fin (n+1) → C(ℝ≥0,ℝ)) → (Fin (n+1) → C(ℝ,ℝ))
  | 0, x, _, B => oyRankOneFiniteDriver (x 0) (B 0)
  | n+1, x, p, B => oyGiventalClampFuture (oyGiventalFiniteInsertionPath n x
      (oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p) (oyEntranceTrianglePrefix p) (Fin.tail B),
        B 0))

theorem measurable_oyGiventalRestartTrianglePath (n : ℕ) :
    Measurable (fun p : (Fin (n+1) → ℝ) × OYEntranceTriangle n × (Fin (n+1) → C(ℝ≥0,ℝ)) ↦
      oyGiventalRestartTrianglePath n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero =>
    have m : Measurable (fun p : (Fin 1 → ℝ) × OYEntranceTriangle 0 × (Fin 1 → C(ℝ≥0,ℝ)) ↦
        (p.1 0,p.2.2 0)) := ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd.snd)
    exact measurable_oyRankOneFiniteDriver.comp m
  | succ n ih =>
    have mLower : Measurable (fun p : (Fin (n+2) → ℝ) × OYEntranceTriangle (n+1) ×
        (Fin (n+2) → C(ℝ≥0,ℝ)) ↦
        oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p.2.1)
          (oyEntranceTrianglePrefix p.2.1) (Fin.tail p.2.2)) :=
      ih.comp (((continuous_oyEntranceTriangleLast n).measurable.comp measurable_snd.fst).prodMk
        (((continuous_oyEntranceTrianglePrefix n).measurable.comp measurable_snd.fst).prodMk
          (Measurable.of_eval fun j ↦ (measurable_pi_apply j.succ).comp measurable_snd.snd)))
    exact (measurable_oyGiventalClampFuture (n+1)).comp
      ((measurable_oyGiventalFiniteInsertionPath n).comp
        (measurable_fst.prodMk (mLower.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd))))

/-- At a common terminal time, read both the top row and the first
hidden row of a restarted finite triangle. -/
@[expose] def oyGiventalRestartTriangleRows (T : ℝ≥0) (n : ℕ) (x : Fin (n+2) → ℝ)
    (p : OYEntranceTriangle (n+1)) (B : Fin (n+2) → C(ℝ≥0,ℝ)) :
    (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) :=
  (fun i ↦ oyGiventalRestartTrianglePath (n+1) x p B i T,
    fun i ↦ oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p)
      (oyEntranceTrianglePrefix p) (Fin.tail B) i T)

theorem measurable_oyGiventalRestartTriangleRows (T : ℝ≥0) (n : ℕ) :
    Measurable (fun p : (Fin (n+2) → ℝ) × OYEntranceTriangle (n+1) × (Fin (n+2) → C(ℝ≥0,ℝ)) ↦
      oyGiventalRestartTriangleRows T n p.1 p.2.1 p.2.2) := by
  have mLower : Measurable (fun p : (Fin (n+2) → ℝ) × OYEntranceTriangle (n+1) ×
      (Fin (n+2) → C(ℝ≥0,ℝ)) ↦
      oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p.2.1)
        (oyEntranceTrianglePrefix p.2.1) (Fin.tail p.2.2)) :=
    (measurable_oyGiventalRestartTrianglePath n).comp
      (((continuous_oyEntranceTriangleLast n).measurable.comp measurable_snd.fst).prodMk
        (((continuous_oyEntranceTrianglePrefix n).measurable.comp measurable_snd.fst).prodMk
          (Measurable.of_eval fun j ↦ (measurable_pi_apply j.succ).comp measurable_snd.snd)))
  have mLow (i : Fin (n+1)) : Measurable (fun p : (Fin (n+2) → ℝ) × OYEntranceTriangle (n+1) ×
      (Fin (n+2) → C(ℝ≥0,ℝ)) ↦ (oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p.2.1)
        (oyEntranceTrianglePrefix p.2.1) (Fin.tail p.2.2) i) T) :=
    (ContinuousMap.measurable_eval (T:ℝ)).comp ((measurable_pi_apply i).comp mLower)
  have mUp (i : Fin (n+2)) : Measurable (fun p : (Fin (n+2) → ℝ) × OYEntranceTriangle (n+1) ×
      (Fin (n+2) → C(ℝ≥0,ℝ)) ↦ oyGiventalRestartTrianglePath (n+1) p.1 p.2.1 p.2.2 i T) :=
    (ContinuousMap.measurable_eval (T:ℝ)).comp
      ((measurable_pi_apply i).comp (measurable_oyGiventalRestartTrianglePath (n+1)))
  exact (Measurable.of_eval mUp).prodMk (Measurable.of_eval mLow)

/-- A rank-dependent bound that is uniform in elapsed time and the
actual numerical starting row. -/
@[expose] def oyGiventalRestartStabilityConstant : ℕ → ℝ
  | 0 => 1
  | n+1 => 4^(n+2)*(1+oyGiventalRestartStabilityConstant n)

theorem oyGiventalRestartStabilityConstant_nonneg (n : ℕ) :
    0 ≤ oyGiventalRestartStabilityConstant n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [oyGiventalRestartStabilityConstant]
    positivity

theorem oyGiventalRestartStabilityConstant_mono_succ (n : ℕ) :
    oyGiventalRestartStabilityConstant n ≤ oyGiventalRestartStabilityConstant (n+1) := by
  rw [oyGiventalRestartStabilityConstant]
  have h : 1 ≤ (4:ℝ)^(n+2) := one_le_pow₀ (by norm_num)
  nlinarith only [h,oyGiventalRestartStabilityConstant_nonneg n,
    mul_nonneg (sub_nonneg.mpr h) (oyGiventalRestartStabilityConstant_nonneg n)]

/-- Under identical noise, changing all initial entries by at most
one amount bounds the restarted path uniformly at every positive time. -/
theorem oyGiventalRestartTrianglePath_stability (n : ℕ) (x x' : Fin (n+1) → ℝ)
    (p p' : OYEntranceTriangle n) (B : Fin (n+1) → C(ℝ≥0,ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hX : ∀ i, |x i-x' i| ≤ δ) (hP : ∀ j i, |p j i-p' j i| ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin (n+1)) :
    |oyGiventalRestartTrianglePath n x p B i t-oyGiventalRestartTrianglePath n x' p' B i t| ≤
      oyGiventalRestartStabilityConstant n*δ := by
  induction n generalizing t with
  | zero =>
    change |x 0+B 0 t.toNNReal-(x' 0+B 0 t.toNNReal)| ≤ 1*δ
    rw [add_sub_add_right_eq_sub,one_mul]
    exact hX 0
  | succ n ih =>
    let y := oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p)
      (oyEntranceTrianglePrefix p) (Fin.tail B)
    let y' := oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p')
      (oyEntranceTrianglePrefix p') (Fin.tail B)
    let w := (B 0).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
    let C := oyGiventalRestartStabilityConstant n
    have hL (j : Fin (n+1)) (s : ℝ) (hs : s ∈ Icc 0 t) : |y j s-y' j s| ≤ C*δ :=
      ih _ _ _ _ _ (hP (Fin.last n)) (fun i k ↦ hP i.castSucc k) hs.1 j
    simp only [oyGiventalRestartTrianglePath,oyGiventalClampFuture_of_nonneg _ _ ht]
    change |oyGiventalFiniteInsertion (n+1) x y w i t-
      oyGiventalFiniteInsertion (n+1) x' y' w i t| ≤ _
    have h := oyGiventalFiniteInsertion_stability (n+1) x x' y y' w w
      (δ := δ) (β := C*δ) (γ := 0) hδ
      (mul_nonneg (oyGiventalRestartStabilityConstant_nonneg n) hδ) le_rfl hX hL
      (fun _ _ ↦ by rw [sub_self,abs_zero]) ⟨ht,le_rfl⟩ i
    refine h.trans_eq ?_
    rw [oyGiventalRestartStabilityConstant]
    unfold C
    ring

theorem oyGiventalRestartTriangleRows_stability (T : ℝ≥0) (n : ℕ) (x : Fin (n+2) → ℝ)
    (p p' : OYEntranceTriangle (n+1)) (B : Fin (n+2) → C(ℝ≥0,ℝ)) :
    dist (oyGiventalRestartTriangleRows T n x p B) (oyGiventalRestartTriangleRows T n x p' B) ≤
      oyGiventalRestartStabilityConstant (n+1)*‖p-p'‖ := by
  have hδ : 0 ≤ ‖p-p'‖ := norm_nonneg _
  have hP (j : Fin (n+1)) (i : Fin (j.val+1)) : |p j i-p' j i| ≤ ‖p-p'‖ :=
    (norm_le_pi_norm ((p-p') j) i).trans (norm_le_pi_norm (p-p') j)
  have hC : 0 ≤ oyGiventalRestartStabilityConstant (n+1)*‖p-p'‖ :=
    mul_nonneg (oyGiventalRestartStabilityConstant_nonneg _) hδ
  rw [dist_eq_norm,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    exact oyGiventalRestartTrianglePath_stability (n+1) x x p p' B hδ
      (fun j ↦ by rw [sub_self,abs_zero]; exact hδ) hP T.coe_nonneg i
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    exact (oyGiventalRestartTrianglePath_stability n (oyEntranceTriangleLast p) (oyEntranceTriangleLast p')
      (oyEntranceTrianglePrefix p) (oyEntranceTrianglePrefix p') (Fin.tail B) hδ
      (hP (Fin.last n)) (fun j k ↦ hP j.castSucc k) T.coe_nonneg i).trans
      (mul_le_mul_of_nonneg_right (oyGiventalRestartStabilityConstant_mono_succ n) hδ)

end HalfSpaceKPZ.Polymer
