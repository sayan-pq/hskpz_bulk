module

public import HalfSpaceKPZ.Polymer.OConnellYorJumpHistory
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonNonintersecting

/-! # The clock volume and Poisson-rate factors of legal jump histories -/

noncomputable section

public section

open MeasureTheory Real
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

private theorem sum_level_oyPredecessor_add_one {m : ℕ} (b : OYParticleConfiguration m) (j : Fin m)
    (h : oyAllowedPredecessor b j) : (∑ i, (oyPredecessor b j h).level i)+1 = ∑ i, b.level i := by
  have he : (∑ i ∈ Finset.univ.erase j, (oyPredecessor b j h).level i) =
      ∑ i ∈ Finset.univ.erase j, b.level i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),← Finset.sum_erase_add _ _ (Finset.mem_univ j),he]
  change (∑ i ∈ Finset.univ.erase j, b.level i)+oyPredecessorLevels b j j+1 =
    (∑ i ∈ Finset.univ.erase j, b.level i)+b.level j
  rw [oyPredecessorLevels,Function.update_self]
  have hj := h.1
  omega

namespace OYJumpHistory

/-- Every admissible history makes exactly the total displacement of the particles. -/
theorem length_eq_displacement {m : ℕ} {a b : OYParticleConfiguration m} (p : OYJumpHistory a b) :
    p.length = (∑ i, b.level i) - ∑ i, a.level i := by
  have h : p.length + ∑ i, a.level i = ∑ i, b.level i := by
    induction p with
    | empty => simp [length]
    | @snoc b j h p ih =>
      rw [length,show p.length+1+(∑ i, a.level i) = p.length+(∑ i, a.level i)+1 by omega,
        ih,sum_level_oyPredecessor_add_one]
  omega

/-- A constant per-jump rate contributes one factor for every jump in the fixed history. -/
theorem weightedIntegral_const {m : ℕ} {a b : OYParticleConfiguration m} (p : OYJumpHistory a b)
    (rate s t : ℝ) : p.weightedIntegral (fun _ ↦ ContinuousMap.const ℝ rate) s t =
      rate^p.length*p.weightedIntegral (fun _ ↦ ContinuousMap.const ℝ 1) s t := by
  induction p generalizing t with
  | empty => simp [length,weightedIntegral]
  | @snoc b j h p ih =>
    rw [weightedIntegral,weightedIntegral,length,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro q _
    simp only [ContinuousMap.const_apply,ih,one_mul,pow_succ]
    ring

end OYJumpHistory

variable {m : ℕ} (a b : OYParticleConfiguration m)

/-- Unweighted clock volume of all admissible histories between the two configurations. -/
@[expose] def oyNonintersectingClockVolume (L : ℕ) (s t : ℝ) : ℝ :=
  oyNonintersectingLinePartition 0 (fun _ ↦ 0) L a b s t

theorem oyNonintersectingClockVolume_eq_unitJumpKernel (L : ℕ) (s t : ℝ) :
    oyNonintersectingClockVolume a b L s t =
      oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ 1) s a b t := by
  have hWeight : oyLineJumpWeight 0 (fun _ ↦ 0) L = (fun _ ↦ ContinuousMap.const ℝ 1) := by
    funext j
    ext u
    simp [oyLineJumpWeight]
  unfold oyNonintersectingClockVolume oyNonintersectingLinePartition
  rw [hWeight]
  simp only [neg_zero,zero_mul,exp_zero,Finset.prod_const_one,one_mul,mul_one]

/-- The killed Poisson transition has exactly the waiting-time and jump-rate
factors multiplying the normalized-bridge clock volume. -/
theorem oyPoissonNonintersectingTransition_eq_clockVolume (L : ℕ) (rate : ℝ≥0) {s t : ℝ} (hst : s ≤ t) :
    oyPoissonNonintersectingTransition rate (t-s) a b =
      exp (-(m:ℝ)*((rate:ℝ)*(t-s))) *
        ((rate:ℝ)^((∑ i, b.level i)-(∑ i, a.level i))*oyNonintersectingClockVolume a b L s t) := by
  rw [oyPoissonNonintersectingTransition_eq_jumpKernel rate hst,
    ← OYJumpHistory.sum_weightedIntegral _ _ _ a b]
  have h : (∑ p : OYJumpHistory a b, p.weightedIntegral (fun _ ↦ ContinuousMap.const ℝ (rate:ℝ)) s t) =
      ∑ p : OYJumpHistory a b, (rate:ℝ)^((∑ i, b.level i)-(∑ i, a.level i))*
        p.weightedIntegral (fun _ ↦ ContinuousMap.const ℝ 1) s t := by
    apply Finset.sum_congr rfl
    intro p _
    rw [p.weightedIntegral_const (rate:ℝ),p.length_eq_displacement]
  rw [h]
  rw [← Finset.mul_sum,OYJumpHistory.sum_weightedIntegral,oyNonintersectingClockVolume_eq_unitJumpKernel]

/-- The unweighted clock volume equals the killed rate-one Poisson
transition after removing the common waiting-time exponential factor. -/
theorem oyNonintersectingClockVolume_eq_poisson (L : ℕ) {s t : ℝ} (hst : s ≤ t) :
    oyNonintersectingClockVolume a b L s t =
      exp ((m:ℝ)*(t-s))*oyPoissonNonintersectingTransition 1 (t-s) a b := by
  rw [oyPoissonNonintersectingTransition_eq_clockVolume a b L 1 hst]
  simp only [NNReal.coe_one,one_mul,one_pow]
  rw [← mul_assoc,← exp_add,show (m:ℝ)*(t-s) + -(m:ℝ)*(t-s) = 0 by ring,exp_zero,one_mul]

end HalfSpaceKPZ.Polymer
