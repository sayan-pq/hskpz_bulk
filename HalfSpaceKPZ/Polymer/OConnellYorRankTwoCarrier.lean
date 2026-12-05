module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedPaths
public import HalfSpaceKPZ.Polymer.OConnellYorPitmanInverse

/-! # Exact visible and hidden coordinates of the two-line polymer -/

noncomputable section
public section

open Real Set

namespace HalfSpaceKPZ.Polymer

private theorem oyRankTwoPartition_full (f : ℕ → C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    oyRankedPartition 1 2 1 f t = exp ((f 0 t-f 0 0)+(f 1 t-f 1 0)) := by
  let a := oyConsecutiveParticleConfiguration 2 0
  have ha (j : Fin 2) : a.level j ≤ 1 := by
    change 0+j.val ≤ 1
    omega
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if a.level i ≤ a.level j then oyPartition 1 f (1-a.level j) (a.level j-a.level i) 0 t else 0
  change oyNonintersectingLinePartition 1 f 1 a a 0 t = _
  rw [← det_oyPartition_eq_nonintersecting 1 f 1 a a ht ha]
  change A.det = _
  rw [Matrix.det_fin_two]
  have h00 : A 0 0 = oyPartition 1 f 1 0 0 t := rfl
  have h11 : A 1 1 = oyPartition 1 f 0 0 0 t := rfl
  have h10 : A 1 0 = 0 := rfl
  rw [h00,h11,h10,mul_zero,sub_zero,oyPartition_zero,oyPartition_zero,one_mul,one_mul,
    ← exp_add,add_comm (f 1 t-f 1 0)]

/-- The common centre of the two ranked coordinates is the centre of
its two drivers. The signed half-gap is geometric Pitman's transform. -/
theorem oyRankedLogPartition_rankTwo_centre_gap (f : ℕ → C(ℝ,ℝ))
    (h₀ : f 0 0 = 0) (h₁ : f 1 0 = 0) {t : ℝ} (ht : 0 < t) :
    let v := (f 1 t-f 0 t)/2
    let A := oyPitmanGapIntegral 1 f 0 0 t
    (oyRankedLogPartition 1 1 f 0 t+oyRankedLogPartition 1 1 f 1 t)/2 = (f 0 t+f 1 t)/2 ∧
    (oyRankedLogPartition 1 1 f 0 t-oyRankedLogPartition 1 1 f 1 t)/2 = -v+log A := by
  have hp : 0 < oyPitmanGapIntegral 1 f 0 0 t := oyPitmanGapIntegral_pos 1 f 0 ht
  have htop : oyRankedLogPartition 1 1 f 0 t = f 0 t+log (oyPitmanGapIntegral 1 f 0 0 t) := by
    rw [oyRankedLogPartition_top 1 1 f ht.le,oyPartition_one_factor 1 f 0 ht.le]
    change log (exp (1*(f 0 t-f 1 0))*oyPitmanGapIntegral 1 f 0 0 t) = _
    rw [log_mul (exp_pos _).ne' hp.ne',log_exp,h₁,sub_zero,one_mul]
  have hsum : oyRankedLogPartition 1 1 f 0 t+oyRankedLogPartition 1 1 f 1 t = f 0 t+f 1 t := by
    change (log (oyRankedPartition 1 1 1 f t)-log (oyRankedPartition 1 0 1 f t))+
      (log (oyRankedPartition 1 2 1 f t)-log (oyRankedPartition 1 1 1 f t)) = _
    have hZero : oyRankedPartition 1 0 1 f t = 1 := by
      unfold oyRankedPartition
      rw [← det_oyPartition_eq_nonintersecting 1 f 1 _ _ ht.le (fun j ↦ j.elim0),Matrix.det_fin_zero]
    rw [hZero,log_one,sub_zero,oyRankTwoPartition_full f ht.le,log_exp,h₀,h₁,sub_zero,sub_zero]
    ring
  dsimp only
  exact ⟨by rw [hsum],by linarith⟩

end HalfSpaceKPZ.Polymer
