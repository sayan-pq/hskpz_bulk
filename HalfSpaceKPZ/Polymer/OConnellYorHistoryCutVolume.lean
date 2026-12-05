module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutOccupation
public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingTimeCut

/-! # Exact cut composition of the finite history simplex volumes -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

variable {m r : ℕ} {a b : OYParticleConfiguration m}

/-- Volume of the time vectors of one history that visit the prescribed
configurations at all listed times. -/
@[expose] def OYJumpHistory.cutVolume (p : OYJumpHistory a b) (c : Fin r → OYParticleConfiguration m)
    (q : Fin r → ℝ) (s t : ℝ) : ℝ :=
  ∫ u in oyJumpSimplex p.length s t, p.cutIndicator c q u

/-- Total ordered clock volume for the prescribed history cylinder. -/
@[expose] def oyHistoryCutVolume (a b : OYParticleConfiguration m) (c : Fin r → OYParticleConfiguration m)
    (q : Fin r → ℝ) (s t : ℝ) : ℝ :=
  ∑ p : OYJumpHistory a b, p.cutVolume c q s t

private theorem OYJumpHistory.cutVolume_empty (a : OYParticleConfiguration m)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ) (s u t : ℝ) :
    (OYJumpHistory.empty (a := a)).cutVolume c q s t =
      (OYJumpHistory.empty (a := a)).cutVolume c q s u := by
  have hSet (v : ℝ) : oyJumpSimplex 0 s v = Set.univ := by
    ext x
    simp only [oyJumpSimplex,mem_ofPred_eq,mem_univ,iff_true]
    exact ⟨fun {i} ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  change (∫ x in oyJumpSimplex 0 s t, (OYJumpHistory.empty (a := a)).cutIndicator c q x) =
    ∫ x in oyJumpSimplex 0 s u, (OYJumpHistory.empty (a := a)).cutIndicator c q x
  rw [hSet t,hSet u]

private theorem OYJumpHistory.cutVolume_snoc_evolve
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ) {s u t : ℝ}
    (hsu : s ≤ u) (hut : u ≤ t) (hQ : ∀ i, q i ≤ u)
    (j : Fin m) (h : oyAllowedPredecessor b j) (p : OYJumpHistory a (oyPredecessor b j h)) :
    IntervalIntegrable (p.cutVolume c q s) volume u t ∧
      (OYJumpHistory.snoc j h p).cutVolume c q s t =
        (OYJumpHistory.snoc j h p).cutVolume c q s u + ∫ v in u..t, p.cutVolume c q s v := by
  let G : (Fin (p.length+1) → ℝ) → ℝ := (OYJumpHistory.snoc j h p).cutIndicator c q
  let I (v : ℝ) := ∫ x in oyJumpSimplex p.length s v, G (Fin.snoc (α := fun _ ↦ ℝ) x v)
  have hInt (v : ℝ) : IntegrableOn G (oyJumpSimplex (p.length+1) s v) :=
    (OYJumpHistory.snoc j h p).integrableOn_cutIndicator c q s v
  have hV (v : ℝ) (hv : s ≤ v) :
      IntervalIntegrable I volume s v ∧
        (OYJumpHistory.snoc j h p).cutVolume c q s v = ∫ w in s..v, I w := by
    have hh := integrate_oyJumpSimplex_last s v G (hInt v)
    constructor
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hv).mpr hh.1
    · rw [intervalIntegral.integral_of_le hv,← restrict_Ioo_eq_restrict_Ioc]
      exact hh.2
  have hEq (v : ℝ) (hv : u ≤ v) : I v = p.cutVolume c q s v := by
    unfold I OYJumpHistory.cutVolume
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      exact OYJumpHistory.cutIndicator_snoc_of_le j h p c q x (fun i ↦ (hQ i).trans hv))
  have hIut : IntervalIntegrable I volume u t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hut]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hsu.trans hut)).mp (hV t (hsu.trans hut)).1).mono_set
      (Ioo_subset_Ioo_left hsu)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hut).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hut).mp hIut).congr_fun
      (fun v hv ↦ hEq v hv.1.le) measurableSet_Ioo),?_⟩
  rw [(hV t (hsu.trans hut)).2,(hV u hsu).2,
    ← intervalIntegral.integral_add_adjacent_intervals (hV u hsu).1 hIut]
  congr 1
  exact intervalIntegral.integral_congr (fun v hv ↦ hEq v ((uIcc_of_le hut ▸ hv).1))

private theorem oyHistoryCutVolume_evolve (a b : OYParticleConfiguration m)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (hQ : ∀ i, q i ≤ u) :
    oyHistoryCutVolume a b c q s t =
      oyHistoryCutVolume a b c q s u + ∑ j : Fin m, if h : oyAllowedPredecessor b j then
        ∫ v in u..t, oyHistoryCutVolume a (oyPredecessor b j h) c q s v else 0 := by
  let F (v : ℝ) (p : OYJumpHistory a b) := p.cutVolume c q s v
  let E (v : ℝ) := if h : a = b then F v (h ▸ OYJumpHistory.empty (a := a)) else 0
  let B (v : ℝ) (j : Fin m) :=
    if h : oyAllowedPredecessor b j then ∑ p : OYJumpHistory a (oyPredecessor b j h), F v (.snoc j h p) else 0
  let I (j : Fin m) := if h : oyAllowedPredecessor b j then
    ∫ v in u..t, oyHistoryCutVolume a (oyPredecessor b j h) c q s v else 0
  have hShape (v : ℝ) : oyHistoryCutVolume a b c q s v = E v+∑ j, B v j :=
    OYJumpHistory.sum_eq_empty_add_snoc (F v)
  have hEmpty : E t = E u := by
    by_cases hab : a = b
    · subst b
      simpa [E,F] using OYJumpHistory.cutVolume_empty a c q s u t
    · simp [E,hab]
  have hBranch (j : Fin m) : B t j = B u j+I j := by
    by_cases h : oyAllowedPredecessor b j
    · simp only [B,I,dite_eq_left h,F,oyHistoryCutVolume]
      have hh (p : OYJumpHistory a (oyPredecessor b j h)) :=
        OYJumpHistory.cutVolume_snoc_evolve c q hsu hut hQ j h p
      simp_rw [fun p : OYJumpHistory a (oyPredecessor b j h) ↦ (hh p).2,sum_add_distrib]
      rw [intervalIntegral.integral_finsetSum (fun p _ ↦ (hh p).1)]
    · simp [B,I,h]
  change _ = _ + ∑ j, I j
  rw [hShape t,hShape u,hEmpty]
  simp only [hBranch,sum_add_distrib,add_assoc]

/-- Once the last observed time has passed, the ordered clock volume
propagates by the ordinary nonintersecting time-cut kernel. -/
theorem oyHistoryCutVolume_timeCut (a b : OYParticleConfiguration m)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (hQ : ∀ i, q i ≤ u)
    (S : Finset (OYParticleConfiguration m)) (hb : b ∈ S)
    (hS : ∀ d ∈ S, ∀ j h, oyPredecessor d j h ∈ S) :
    oyHistoryCutVolume a b c q s t =
      ∑ d ∈ S, oyHistoryCutVolume a d c q s u *
        oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1) u d b t := by
  let g : ℕ → C(ℝ,ℝ) := fun _ ↦ ContinuousMap.const ℝ 1
  let F (b : OYParticleConfiguration m) (v : ℝ) := oyHistoryCutVolume a b c q s v
  let I (d : OYParticleConfiguration m) (j : Fin m) (v : ℝ) : ℝ :=
    if h : oyAllowedPredecessor b j then oyNonintersectingJumpKernel g u d (oyPredecessor b j h) v else 0
  have hI (d : OYParticleConfiguration m) (j : Fin m) :
      ∫ v in u..t, I d j v = if h : oyAllowedPredecessor b j then
        ∫ v in u..t, oyNonintersectingJumpKernel g u d (oyPredecessor b j h) v else 0 := by
    by_cases h : oyAllowedPredecessor b j <;> simp [I,h]
  have hK (d : OYParticleConfiguration m) : oyNonintersectingJumpKernel g u d b t =
      (if d = b then 1 else 0) + ∑ j, ∫ v in u..t, I d j v := by
    rw [oyNonintersectingJumpKernel_eq_lastJump]
    simp only [g,ContinuousMap.const_apply,one_mul,hI]
  have hC (d : OYParticleConfiguration m) (j : Fin m) : Continuous (I d j) := by
    by_cases h : oyAllowedPredecessor b j
    · simp only [I,dite_eq_left h]
      exact continuous_oyNonintersectingJumpKernel g u d (oyPredecessor b j h)
    · simp only [I,dite_eq_right h]
      exact continuous_const
  change _ = ∑ d ∈ S, F d u * oyNonintersectingJumpKernel g u d b t
  rw [oyHistoryCutVolume_evolve a b c q hsu hut hQ]
  simp_rw [hK,mul_add,mul_ite,mul_one,mul_zero,Finset.mul_sum]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hb,Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : oyAllowedPredecessor b j
  · rw [dite_eq_left h]
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun d _ ↦ ((hC d j).const_mul _).intervalIntegrable u t)]
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : u ≤ v := (uIcc_of_le hut ▸ hv).1
    rw [oyHistoryCutVolume_timeCut a (oyPredecessor b j h) c q hsu hv' hQ S (hS b hb j h) hS]
    simp only [I,dite_eq_left h,F,g]
  · simp [I,h]
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

end HalfSpaceKPZ.Polymer
