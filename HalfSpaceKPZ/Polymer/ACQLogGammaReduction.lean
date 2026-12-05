module

public import HalfSpaceKPZ.Polymer.ACQRealLaplace
public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # The log-gamma approximation to the narrow-wedge real Laplace transform -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The inclusive square log-gamma partition at physical time t, with
the same normalization and bulk environment as the intermediate-disorder limit. -/
@[expose] noncomputable def fullOriginLogGammaApproximation (N : ℕ) (t : ℝ) : Environment → ℝ :=
  normalizedLogGammaPartition N .full 0 (approximateEvenSite N (0,0)) (approximateEvenSite N (0,t))

/-- The exact square size and multiplicative renormalization in the lattice approximation. -/
theorem fullOriginLogGammaApproximation_eq_square (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (ω : Environment) :
    let m := ⌊t * (N : ℝ) / 2⌋
    fullOriginLogGammaApproximation N t ω =
      (N : ℝ)^(m.toNat+1) * partition (bulkWeight ω) (0,0) (m,m) := by
  let m := ⌊t * (N : ℝ) / 2⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hstep : stepCount (0,0) (m,m) / 2 = m.toNat := by
    unfold stepCount time
    omega
  simp only [fullOriginLogGammaApproximation,normalizedLogGammaPartition,approximateEvenSite,
    zero_mul,zero_div,Int.floor_zero,add_zero,sub_zero]
  change (N : ℝ)^(stepCount (0,0) (m,m)/2+1) * partition (bulkWeight ω) (0,0) (m,m) = _
  rw [hstep]

private theorem ae_fullOriginLogGammaApproximation_nonneg (N : ℕ) (t : ℝ) :
    0 ≤ᵐ[environmentLaw (latticeTheta N)] fullOriginLogGammaApproximation N t := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let p := approximateEvenSite N (0,0)
  let q := approximateEvenSite N (0,t)
  change 0 ≤ (N : ℝ)^(stepCount p q/2+1) * partition (bulkWeight ω) p q
  apply mul_nonneg (by positivity)
  unfold partition
  apply Finset.sum_nonneg
  intro u _
  split_ifs
  · exact List.prod_nonneg fun z hz ↦ by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
      exact (hω v).le
  · exact le_rfl

private theorem tendstoInDistribution_fullOriginLogGammaApproximation
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {t : ℝ} (ht : 0 < t) :
    TendstoInDistribution (fun N ↦ fullOriginLogGammaApproximation N t) atTop
      (F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let d : WalkLimitInput :=
    ⟨.full,0,(fun N ↦ approximateEvenSite N (0,0)),(fun N ↦ approximateEvenSite N (0,t)),
      (0,0),(0,t),ht,tendsto_scaled_approximateEvenSite _,tendsto_scaled_approximateEvenSite _,
      Or.inl rfl,Or.inl rfl,Eventually.of_forall fun _ ↦ ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have h := (tendstoInDistribution_jointLogGammaPolymer (fun _ : Unit ↦ d)).continuous_comp
    (PiLp.continuous_apply 2 (fun _ : Unit ↦ ℝ) ())
  refine h.congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) ?_
  change ⇑d.she =ᵐ[whiteNoiseLaw] F.kernel _
  rw [d.she_full rfl]
  exact F.ae_eq ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩

/-- A real Laplace transform at a nonnegative parameter passes to the
narrow-wedge SHE along the square log-gamma approximation. -/
theorem tendsto_laplace_fullOriginLogGammaApproximation
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ ↦ ∫ ω, exp (-(c*fullOriginLogGammaApproximation N t ω))
        ∂environmentLaw (latticeTheta N)) atTop
      (𝓝 (∫ ω, exp (-(c*F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω)) ∂whiteNoiseLaw)) := by
  let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let g (x : ℝ) := exp (-(c*max x 0))
  have hg (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨exp_nonneg _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (le_max_right x 0)))⟩
  let test : BoundedContinuousFunction ℝ ℝ := ⟨⟨g,by dsimp [g]; fun_prop⟩,1,
    fun x y ↦ by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [(hg x).1,(hg y).2],by linarith [(hg x).2,(hg y).1]⟩⟩
  have h := tendstoInDistribution_fullOriginLogGammaApproximation F ht
  have htest := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h test
  have hS : (∫ ω, test (F.kernel e ω) ∂whiteNoiseLaw) =
      ∫ ω, exp (-(c*F.kernel e ω)) ∂whiteNoiseLaw := by
    apply integral_congr_ae
    filter_upwards [F.ae_pos_full] with ω hω
    change g (F.kernel e ω) = _
    unfold g
    rw [max_eq_left (hω e).le]
  rw [hS] at htest
  apply htest.congr'
  apply Eventually.of_forall
  intro N
  apply integral_congr_ae
  filter_upwards [ae_fullOriginLogGammaApproximation_nonneg N t] with ω hω
  change (0 : ℝ) ≤ fullOriginLogGammaApproximation N t ω at hω
  change g (fullOriginLogGammaApproximation N t ω) = _
  unfold g
  rw [max_eq_left hω]

end HalfSpaceKPZ.Polymer
