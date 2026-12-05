module

public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeParabolicScale
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingWickShear
public import HalfSpaceKPZ.Polymer.OConnellYorParabolicNoise

/-! # Exact parabolic scaling of the canonical coalescing Wick series -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyCoalescingTimeSupport_parabolic_mem {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (t : ℝ) (z : Fin n → ℝ × ℝ) :
    reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n z ∈ oyCoalescingTimeSupport n (γ^2*t) ↔
      z ∈ oyCoalescingTimeSupport n t := by
  unfold oyCoalescingTimeSupport orderedSimplex
  simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,reindexOrderedPoints,oyParabolicSpaceTimeScale,
    StrictMono,Set.mem_Ioo,mul_lt_mul_iff_of_pos_left (pow_pos hγ 2),mul_pos_iff_of_pos_left (pow_pos hγ 2)]

/-- An ordered spatial occupation coefficient has one inverse spatial
Jacobian per observed cut under parabolic scaling. -/
theorem oyGaussianCoalescingOrderCoefficient_parabolic_scale (m r : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (t x : ℝ) (z : Fin (r+1) → ℝ × ℝ) :
    oyGaussianCoalescingOrderCoefficient m r (γ^2*t) (γ*x)
      (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) (r+1) z) =
      (γ⁻¹)^(r+1)*oyGaussianCoalescingOrderCoefficient m r t x z := by
  unfold oyGaussianCoalescingOrderCoefficient
  by_cases h : z ∈ oyCoalescingTimeSupport (r+1) t
  · rw [indicator_of_mem h,indicator_of_mem ((oyCoalescingTimeSupport_parabolic_mem hγ t z).mpr h)]
    have hI (j : Fin (r+1)) : (z j).2 ∈ Ioo 0 t := Set.mem_iInter.mp h.2 j
    exact oyGaussianBridgeStripOccupation_parabolic_scale m hγ (fun j ↦ (z j).2) h.1
      (hI 0).1 (hI (Fin.last r)).2 x (fun j ↦ (z j).1)
  · rw [indicator_of_notMem h,indicator_of_notMem (fun h' ↦ h ((oyCoalescingTimeSupport_parabolic_mem hγ t z).mp h')),
      mul_zero]

/-- The square root of the space-time Jacobian leaves precisely one factor
of √γ per noise insertion in the scaled canonical test. -/
theorem oyGaussianCoalescingAllWienerTests_parabolic_scale (m n : ℕ) {γ t : ℝ} (hγ : 0 < γ)
    (ht : 0 < t) (x : ℝ) :
    oyParabolicOrderedWienerLinearIsometry n hγ
      (oyGaussianCoalescingAllWienerTests m (γ^2*t) (γ*x) (mul_pos (pow_pos hγ 2) ht) n) =
      (√γ)^n • oyGaussianCoalescingAllWienerTests m t x ht n := by
  have hp := quasiMeasurePreserving_oyParabolicOrderScale n hγ
  apply Subtype.ext
  apply Lp.ext
  cases n with
  | zero =>
    have h := coeFn_oyParabolicOrderedWienerLinearIsometry 0 hγ (orderedWickTest 0 0)
    have hMem (z : Fin 0 → ℝ × ℝ) : reindexOrderedPoints (oyParabolicSpaceTimeScale γ) 0 z = z :=
      funext fun i ↦ Fin.elim0 i
    simpa only [oyGaussianCoalescingAllWienerTests,pow_zero,one_smul,one_mul,hMem] using h
  | succ r =>
    let f := oyGaussianCoalescingWienerTest m r (γ^2*t) (γ*x) (mul_pos (pow_pos hγ 2) ht)
    let g := oyGaussianCoalescingWienerTest m r t x ht
    have hf := ae_oyGaussianCoalescingWienerTest m r (γ^2*t) (γ*x) (mul_pos (pow_pos hγ 2) ht)
    have hg := ae_oyGaussianCoalescingWienerTest m r t x ht
    filter_upwards [coeFn_oyParabolicOrderedWienerLinearIsometry (r+1) hγ f,
      hp.ae_eq_comp hf,hg,Lp.coeFn_smul ((√γ)^(r+1)) g.val] with z hF hX hY hG
    change (oyParabolicOrderedWienerLinearIsometry (r+1) hγ f).val z =
      (((√γ)^(r+1)) • g.val) z
    have hX' : f.val (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) (r+1) z) =
        oyGaussianCoalescingOrderCoefficient m r (γ^2*t) (γ*x)
          (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) (r+1) z) := hX
    have hY' : g.val z = oyGaussianCoalescingOrderCoefficient m r t x z := hY
    rw [hF,hX',hG]
    simp only [Pi.smul_apply,smul_eq_mul,hY']
    rw [oyGaussianCoalescingOrderCoefficient_parabolic_scale m r hγ,← mul_assoc,← mul_pow]
    have h : oyParabolicNoiseWeight γ*γ⁻¹ = √γ := by
      rw [oyParabolicNoiseWeight,mul_right_comm,mul_inv_cancel₀ hγ.ne',one_mul]
    rw [h]

/-- The Gaussian bridge Wick series at disorder multiplier `θ`, in the
original physical coordinates. -/
@[expose] def oyGaussianCoalescingWickLimitAtDisorder (m : ℕ) (t x θ : ℝ) (ht : 0 < t) :
    Lp ℝ 2 whiteNoiseLaw :=
  ∑' n, θ^n • orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t x ht n)

end HalfSpaceKPZ.Polymer
