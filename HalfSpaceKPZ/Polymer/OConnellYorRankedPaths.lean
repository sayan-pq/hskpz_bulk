module

public import HalfSpaceKPZ.Polymer.OConnellYorAnnealed
public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingPositivity
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonCoalescingBridge
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The ranked partition-shape paths of the actual finite OY polymer -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The first `k` ranks' product of partition functions for an
`n+1`-line environment, using consecutive entrances and exits. -/
@[expose] def oyRankedPartition (n k : ℕ) (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (t : ℝ) : ℝ :=
  oyNonintersectingLinePartition β f n (oyConsecutiveParticleConfiguration k 0)
    (oyConsecutiveParticleConfiguration k (n+1-k)) 0 t

theorem oyRankedPartition_pos (n k : ℕ) (β : ℝ) (f : ℕ → C(ℝ,ℝ)) {t : ℝ} (ht : 0 < t) :
    0 < oyRankedPartition n k β f t := by
  apply (oyNonintersectingLinePartition_pos_iff _ _ _ _ _ ht).2
  intro i
  change 0+i.val ≤ (n+1-k)+i.val
  omega

theorem continuous_oyRankedPartition (n k : ℕ) (hk : k ≤ n+1) (β : ℝ) :
    Continuous (fun p : (ℕ → C(ℝ,ℝ)) × Ioi (0:ℝ) ↦ oyRankedPartition n k β p.1 p.2.val) := by
  let X := (ℕ → C(ℝ,ℝ)) × Ioi (0:ℝ)
  let a := oyConsecutiveParticleConfiguration k 0
  let b := oyConsecutiveParticleConfiguration k (n+1-k)
  have hb (j : Fin k) : b.level j ≤ n := by
    change n+1-k+j.val ≤ n
    omega
  let A (p : X) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if a.level i ≤ b.level j then oyPartition β p.1 (n-b.level j) (b.level j-a.level i) 0 p.2.val
    else 0
  have hA : (fun p : X ↦ oyRankedPartition n k β p.1 p.2.val) = fun p ↦ (A p).det := by
    funext p
    exact (det_oyPartition_eq_nonintersecting β p.1 n a b p.2.property.le hb).symm
  rw [hA]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  dsimp only [A,Matrix.of_apply]
  split_ifs
  · exact (continuous_oyPartition _ _).comp (continuous_const.prodMk
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd))))
  · exact continuous_const

/-- The finite OY shape has one log partition ratio per rank, in the
order of the consecutive partition ratios. -/
@[expose] def oyRankedLogPartition (n : ℕ) (β : ℝ) (f : ℕ → C(ℝ,ℝ))
    (i : Fin (n+1)) (t : ℝ) : ℝ :=
  log (oyRankedPartition n (i.val+1) β f t)-log (oyRankedPartition n i.val β f t)

theorem oyRankedLogPartition_top (n : ℕ) (β : ℝ) (f : ℕ → C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    oyRankedLogPartition n β f 0 t = log (oyPartition β f 0 n 0 t) := by
  let a (k : ℕ) := oyConsecutiveParticleConfiguration k 0
  let b (k : ℕ) := oyConsecutiveParticleConfiguration k (n+1-k)
  have h₀ : oyRankedPartition n 0 β f t = 1 := by
    change oyNonintersectingLinePartition β f n (a 0) (b 0) 0 t = 1
    rw [← det_oyPartition_eq_nonintersecting β f n _ _ ht (fun j ↦ j.elim0),Matrix.det_fin_zero]
  have h₁ : oyRankedPartition n 1 β f t = oyPartition β f 0 n 0 t := by
    change oyNonintersectingLinePartition β f n (a 1) (b 1) 0 t = _
    have hb (j : Fin 1) : (b 1).level j ≤ n := by
      have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
      change n+1-1+j.val ≤ n
      omega
    rw [← det_oyPartition_eq_nonintersecting β f n _ _ ht hb,Matrix.det_fin_one]
    have ha : (a 1).level 0 = 0 := rfl
    have hc : (b 1).level 0 = n := by
      change n+1-1+0 = n
      omega
    simp [ha,hc]
  change log (oyRankedPartition n 1 β f t)-log (oyRankedPartition n 0 β f t) = _
  rw [h₀,h₁,log_one,sub_zero]

theorem continuous_oyRankedLogPartition (n : ℕ) (β : ℝ) (i : Fin (n+1)) :
    Continuous (fun p : (ℕ → C(ℝ,ℝ)) × Ioi (0:ℝ) ↦ oyRankedLogPartition n β p.1 i p.2.val) := by
  have h₁ := (continuous_oyRankedPartition n (i.val+1) (Nat.succ_le_iff.mpr i.isLt) β).log
    (fun p ↦ (oyRankedPartition_pos _ _ _ _ p.2.property).ne')
  have h₀ := (continuous_oyRankedPartition n i.val i.isLt.le β).log
    (fun p ↦ (oyRankedPartition_pos _ _ _ _ p.2.property).ne')
  exact h₁.sub h₀

/-- Shape path of the finite polymer on positive times, before any
temperature or diffusive scaling. -/
@[expose] def oyRankedPath (n : ℕ) (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : Fin (n+1)) :
    C(Ioi (0:ℝ),ℝ) :=
  ⟨fun t ↦ oyRankedLogPartition n β f i t.val,
    (continuous_oyRankedLogPartition n β i).comp (continuous_const.prodMk continuous_id)⟩

theorem measurable_oyRankedPath (n : ℕ) (β : ℝ) : Measurable (oyRankedPath n β) := by
  let : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((continuous_oyRankedLogPartition n β i).comp
    (continuous_id.prodMk continuous_const)).measurable

/-- The actual ranked path law, using the same independent Brownian
environment as the checked one-layer OY limits. -/
@[expose] def oyRankedPathLaw (n : ℕ) (β : ℝ) :
    Measure (Fin (n+1) → C(Ioi (0:ℝ),ℝ)) :=
  oyBrownianLaw.map (oyRankedPath n β ∘ oyBrownianLines)

instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (oyRankedPathLaw n β) := by
  have m : Measurable oyBrownianLines :=
    Measurable.of_eval fun i ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply i)
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_oyRankedPath n β).comp m).aemeasurable).2 inferInstance

end HalfSpaceKPZ.Polymer
