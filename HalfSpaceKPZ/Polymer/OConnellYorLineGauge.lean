module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingDet
import Mathlib.Order.Fin.InsertNth

/-! # Endpoint gauge for the O'Connell–Yor nonintersecting determinant -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

theorem oyJumpSimplex_snoc {k : ℕ} (s t v : ℝ) (u : Fin k → ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) u v ∈ oyJumpSimplex (k+1) s t ↔
      v ∈ Ioo s t ∧ u ∈ oyJumpSimplex k s v := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa only [Fin.snoc_last] using h.2 (Fin.last k)
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using h.1 (show i.castSucc < j.castSucc from hij)
    · intro i
      have hu := h.2 i.castSucc
      have hv := h.1 (Fin.castSucc_lt_last i)
      exact ⟨by simpa only [Fin.snoc_castSucc] using hu.1,
        by simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hv⟩
  · rintro ⟨hv,hmono,hu⟩
    refine ⟨?_,?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      rcases i.succ.eq_castSucc_or_eq_last with ⟨j,hj⟩ | hj
      · rw [hj,Fin.snoc_castSucc,Fin.snoc_castSucc]
        apply hmono
        have hval := congrArg Fin.val hj
        simp only [Fin.val_succ,Fin.val_castSucc] at hval
        exact Fin.lt_def.mpr (by omega)
      · rw [hj,Fin.snoc_castSucc,Fin.snoc_last]
        exact (hu i).2
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last] using hv
      · simpa only [Fin.snoc_castSucc] using ⟨(hu j).1,(hu j).2.trans hv.2⟩

theorem oyPathTimes_snoc {k : ℕ} (s t v : ℝ) (u : Fin k → ℝ) :
    oyPathTimes s t (Fin.snoc (α := fun _ ↦ ℝ) u v) =
      Fin.snoc (α := fun _ ↦ ℝ) (oyPathTimes s v u) t := by
  exact Fin.cons_snoc_eq_snoc_cons s (Fin.snoc (α := fun _ ↦ ℝ) u v) t

private theorem lineEnsemblePathWeight_snoc (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (s t v : ℝ) (u : Fin k → ℝ) :
    lineEnsemblePathWeight f base (k+1) (oyPathTimes s t (Fin.snoc (α := fun _ ↦ ℝ) u v)) =
      lineEnsemblePathWeight f (base+1) k (oyPathTimes s v u)+(f base t-f base v) := by
  rw [oyPathTimes_snoc]
  unfold lineEnsemblePathWeight
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have hJ : base+(k+1-(j.castSucc : Fin (k+2)).val) = base+1+(k-j.val) := by
      simp only [Fin.val_castSucc]
      omega
    rw [hJ,Fin.succ_castSucc]
    simp only [Fin.snoc_castSucc]
  · simp [oyPathTimes]

/-- Exact factorization of the continuous-line partition at its last jump. -/
theorem oyPartition_succ_last (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) :
    oyPartition β f base (k+1) s t =
      ∫ v in Ioo s t, oyPartition β f (base+1) k s v * exp (β*(f base t-f base v)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) (Fin.last k)
  have he : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) (Fin.last k)).symm e
  let J (b j : ℕ) (v : ℝ) := (oyJumpSimplex j s v).indicator
    (fun u ↦ exp (β*lineEnsemblePathWeight f b j (oyPathTimes s v u)))
  have hE (p : ℝ × (Fin k → ℝ)) : e.symm p = Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_last']
  let A (v : ℝ) := exp (β*(f base t-f base v))
  have hFactor (v : ℝ) (u : Fin k → ℝ) :
      J base (k+1) t (e.symm (v,u)) = (Ioo s t).indicator (fun w ↦ J (base+1) k w u*A w) v := by
    rw [hE]
    by_cases h : v ∈ Ioo s t ∧ u ∈ oyJumpSimplex k s v
    · have hu := (oyJumpSimplex_snoc s t v u).2 h
      simp only [J,A,indicator_of_mem hu,indicator_of_mem h.1,indicator_of_mem h.2,
        lineEnsemblePathWeight_snoc,mul_add,exp_add]
    · have hu : Fin.snoc (α := fun _ ↦ ℝ) u v ∉ oyJumpSimplex (k+1) s t :=
        fun hh ↦ h ((oyJumpSimplex_snoc s t v u).1 hh)
      simp only [J,indicator_of_notMem hu]
      by_cases hv : v ∈ Ioo s t
      · simp only [indicator_of_mem hv,indicator_of_notMem (fun hh ↦ h ⟨hv,hh⟩),zero_mul]
      · exact (indicator_of_notMem hv _).symm
  have hI : Integrable (J base (k+1) t) :=
    (integrableOn_oyPartition β f base (k+1) s t).integrable_indicator (isOpen_oyJumpSimplex _ _ _).measurableSet
  unfold oyPartition
  rw [← integral_indicator (isOpen_oyJumpSimplex (k+1) s t).measurableSet]
  change (∫ u, J base (k+1) t u) = _
  rw [← he.integral_comp' (J base (k+1) t)]
  change (∫ p, (J base (k+1) t ∘ e.symm) p ∂volume.prod volume) = _
  rw [integral_prod _ (he.integrable_comp_of_integrable hI),← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  change (∫ u : Fin k → ℝ, J base (k+1) t (e.symm (v,u))) =
    (Ioo s t).indicator (fun w ↦ oyPartition β f (base+1) k s w*A w) v
  by_cases hv : v ∈ Ioo s t
  · simp only [hFactor,indicator_of_mem hv,integral_mul_const,J,oyPartition,
      integral_indicator (isOpen_oyJumpSimplex k s v).measurableSet]
  · simp only [hFactor,indicator_of_notMem hv,integral_zero]

/-- At level (j), the pure-birth jump of the endpoint-gauged kernel moves
from O'Connell–Yor line (L-j) to the next lower numbered line. -/
@[expose] def oyLineJumpWeight (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ) (j : ℕ) : C(ℝ,ℝ) :=
  ⟨fun q ↦ exp (β*(f (L-j) q-f (L-(j+1)) q)),
    continuous_exp.comp (Continuous.const_mul ((f _).continuous.sub (f _).continuous) β)⟩

/-- The gauged weighted jump kernel is exactly the continuous-line
O'Connell–Yor partition between the corresponding reversed levels. -/
theorem oyWeightedJumpKernel_eq_gauge_oyPartition (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L a k : ℕ)
    {s t : ℝ} (hst : s ≤ t) (hL : a+k ≤ L) :
    oyWeightedJumpKernel (oyLineJumpWeight β f L) s a (a+k) t =
      exp (β*(f (L-a) s-f (L-(a+k)) t))*oyPartition β f (L-(a+k)) k s t := by
  induction k generalizing t with
  | zero =>
    have hId : oyWeightedJumpKernel (oyLineJumpWeight β f L) s a a t = 1 := by
      cases a with
      | zero => simp [oyWeightedJumpKernel]
      | succ a =>
        simp only [oyWeightedJumpKernel,ite_true,
          oyWeightedJumpKernel_zero_of_lt _ _ _ (Nat.lt_succ_self a),mul_zero,intervalIntegral.integral_zero,add_zero]
    rw [Nat.add_zero,hId,oyPartition_zero,← exp_add]
    rw [show β*(f (L-a) s-f (L-a) t)+β*(f (L-a) t-f (L-a) s) = 0 by ring,exp_zero]
  | succ k ih =>
    rw [oyPartition_succ_last,← integral_const_mul]
    rw [show a+(k+1) = Nat.succ (a+k) by omega,oyWeightedJumpKernel,
      ite_eq_right (show a ≠ (a+k)+1 by omega),zero_add,
      intervalIntegral.integral_of_le hst,← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo s t)) fun q hq ↦ ?_
    have hBase : L-(a+k+1)+1 = L-(a+k) := by omega
    rw [hBase,ih hq.1.le (by omega)]
    simp only [oyLineJumpWeight,ContinuousMap.coe_mk]
    rw [← mul_assoc,← exp_add,mul_comm (oyPartition β f (L-(a+k)) k s q),
      ← mul_assoc,← exp_add]
    congr 2
    change β*(f (L-(a+k)) q-f (L-(a+k+1)) q)+β*(f (L-a) s-f (L-(a+k)) q) =
      β*(f (L-a) s-f (L-(a+k+1)) t)+β*(f (L-(a+k+1)) t-f (L-(a+k+1)) q)
    ring

private theorem oyWeightedJumpKernel_eq_gauge_entry (β : ℝ) (f : ℕ → C(ℝ,ℝ))
    (L a b : ℕ) {s t : ℝ} (hst : s ≤ t) (hL : b ≤ L) :
    exp (-β*f (L-a) s)*oyWeightedJumpKernel (oyLineJumpWeight β f L) s a b t*exp (β*f (L-b) t) =
      if a ≤ b then oyPartition β f (L-b) (b-a) s t else 0 := by
  by_cases hab : a ≤ b
  · have he : a+(b-a) = b := Nat.add_sub_of_le hab
    have hK := oyWeightedJumpKernel_eq_gauge_oyPartition β f L a (b-a) hst
      (show a+(b-a) ≤ L by simpa only [he] using hL)
    simp only [he] at hK
    rw [ite_eq_left hab,hK]
    calc
      _ = (exp (-β*f (L-a) s)*exp (β*(f (L-a) s-f (L-b) t))*exp (β*f (L-b) t))*
          oyPartition β f (L-b) (b-a) s t := by ring
      _ = _ := by
        rw [← exp_add,← exp_add,
          show -β*f (L-a) s+β*(f (L-a) s-f (L-b) t)+β*f (L-b) t = 0 by ring,exp_zero,one_mul]
  · rw [ite_eq_right hab,oyWeightedJumpKernel_zero_of_lt _ _ _ (lt_of_not_ge hab),mul_zero,zero_mul]

/-- The continuous-line multipath partition, obtained from the strictly
ordered last-jump sum by restoring the start and end line values. -/
@[expose] def oyNonintersectingLinePartition {m : ℕ} (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (a b : OYParticleConfiguration m) (s t : ℝ) : ℝ :=
  (∏ i, exp (-β*f (L-a.level i) s)) *
    oyNonintersectingJumpKernel (oyLineJumpWeight β f L) s a b t *
    (∏ j, exp (β*f (L-b.level j) t))

/-- The finite nonintersecting continuous-line O'Connell–Yor partition equals
the determinant of the original one-path partitions. Backward single-path
entries are zero. The chosen orientation numbers reversed levels from zero. -/
theorem det_oyPartition_eq_nonintersecting {m : ℕ} (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (a b : OYParticleConfiguration m) {s t : ℝ} (hst : s ≤ t) (hL : ∀ j, b.level j ≤ L) :
    (Matrix.of fun i j ↦
      if a.level i ≤ b.level j then oyPartition β f (L-b.level j) (b.level j-a.level i) s t else 0).det =
      oyNonintersectingLinePartition β f L a b s t := by
  let A := Matrix.diagonal fun i : Fin m ↦ exp (-β*f (L-a.level i) s)
  let B := Matrix.diagonal fun j : Fin m ↦ exp (β*f (L-b.level j) t)
  let K := Matrix.of fun i j ↦ oyWeightedJumpKernel (oyLineJumpWeight β f L) s (a.level i) (b.level j) t
  have hM : A*K*B = Matrix.of fun i j ↦
      if a.level i ≤ b.level j then oyPartition β f (L-b.level j) (b.level j-a.level i) s t else 0 := by
    ext i j
    simp only [A,B,K,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply]
    exact oyWeightedJumpKernel_eq_gauge_entry β f L (a.level i) (b.level j) hst (hL j)
  rw [← hM,Matrix.det_mul,Matrix.det_mul,show K.det = _ from
    det_oyWeightedJumpKernel_eq_nonintersecting (oyLineJumpWeight β f L) s a b t]
  simp only [A,B,Matrix.det_diagonal,oyNonintersectingLinePartition]

end HalfSpaceKPZ.Polymer
