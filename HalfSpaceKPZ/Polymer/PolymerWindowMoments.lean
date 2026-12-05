module

public import HalfSpaceKPZ.Polymer.JointPolymerLimit
import HalfSpaceKPZ.Polymer.WalkTerminal

/-! # Uniform second moments for spatially varying lattice endpoints -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_sq_partition_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hΔ : MemLp (fun ω ↦ f ω - g ω) 2 μ)
    {A B : ℝ} (hA : (∫ ω, g ω ^ 2 ∂μ) ≤ A)
    (hB : (∫ ω, (f ω - g ω) ^ 2 ∂μ) ≤ B) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ ∧ (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ 2 * (A + B) := by
  have hgf : g = f - (fun ω ↦ f ω - g ω) := by
    ext ω
    exact (sub_sub_cancel _ _).symm
  have hg : MemLp g 2 μ := hgf ▸ hf.sub hΔ
  have hf₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg₂ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hd₂ := (memLp_two_iff_integrable_sq hΔ.aestronglyMeasurable).mp hΔ
  refine ⟨hf₂, ?_⟩
  have hmono := integral_mono hf₂ ((hg₂.add hd₂).const_mul 2) fun ω ↦ by
    simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (g ω - (f ω - g ω))]
  simpa only [integral_const_mul, Pi.add_apply, integral_add hg₂ hd₂] using
    hmono.trans (by
      rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add hg₂ hd₂]
      gcongr)

private theorem memLp_bulk_normalizedPartition {N : ℕ} (hN : 1 ≤ sqrt (N : ℝ))
    {kind : WalkKind} (hkind : kind ≠ .reflected) (α : ℝ)
    (p q : EvenSite) (hpq : time p ≤ time q) :
    MemLp (normalizedLogGammaPartition N kind α p q) 2 (environmentLaw (latticeTheta N)) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; linarith
  let X := bulkLogGammaWalkWeight N
  have hprod := (memLp_walkPrefix_mul_terminal X (iIndepFun_bulkLogGammaWalkWeight hθ)
    (measurable_bulkLogGammaWalkWeight N) (fun v ↦ (bulkLogGammaWalkWeight_moments hN v).1)
    (fun v ↦ (bulkLogGammaWalkWeight_moments hN v).2.1) kind p q).const_mul (sqrt (N : ℝ) / 2)
  refine hprod.ae_eq (Eventually.of_forall fun ω ↦ ?_)
  have he : normalizedLogGammaPartition N kind α p q ω =
      bulkLogGammaPrefix kind N p q ω * X q ω := by
    cases kind
    · exact normalized_fullLogGammaPartition_eq N (Nat.cast_nonneg N) p q hpq ω
    · exact normalized_dirichletLogGammaPartition_eq N (Nat.cast_nonneg N) p q hpq ω
    · exact (hkind rfl).elim
  rw [he]
  unfold bulkLogGammaPrefix
  ring

/-- Uniform second-moment control for the actual partitions, including the
terminal weight, throughout a compact positive duration window. -/
theorem normalizedLogGammaPartition_moments_uniform (α : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (p q : EvenSite),
      time p ≤ time q → τ * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N →
      (kind = .reflected → 0 ≤ position p ∧ 0 ≤ position q) →
      let μ := environmentLaw (latticeTheta N)
      let U := normalizedLogGammaPartition N kind α p q
      Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ ∧ (∫ ω, ‖U ω‖ ^ 2 ∂μ) ≤ K := by
  obtain ⟨A,hA,hbulk⟩ := bulkLogGammaPrefix_moments_uniform hτ hT
  obtain ⟨B,hB,hwall⟩ := robinLogGammaPrefix_moments_uniform α hτ hT
  let C := 8 + 2 * |α - 1 / 2|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K := max (4 * A) (2 * (B + B * C))
  refine ⟨K, (by dsimp [K]; positivity), ?_⟩
  have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbulk,hwall,hsqrt.eventually_ge_atTop 1,
    hsqrt.eventually_ge_atTop (2 * (|α - 1 / 2| + 1)), eventually_gt_atTop (0 : ℕ)] with N hb hr hN hl hpos
  intro kind p q hpq hlow hhigh hdomain μ U
  by_cases hk : kind = .reflected
  · subst kind
    obtain ⟨hw₁,_,hw₂⟩ := hr p q hpq hlow hhigh (hdomain rfl).1 (hdomain rfl).2
    obtain ⟨hU,_,hΔ⟩ := memLp_robinLogGamma_partition_and_corrections
      (by exact_mod_cast hpos) hl p q hpq
    have he : ∀ ω, U ω = robinLogGammaPrefix N α p q ω * robinLogGammaWalkWeight N α q ω :=
      normalized_robinLogGammaPartition_eq N α (Nat.cast_nonneg N) p q hpq
    have hw₂' : (∫ ω, (U ω - robinLogGammaPrefix N α p q ω)^2 ∂μ) ≤ B * C := by
      simp_rw [he]
      exact hw₂.trans (mul_le_mul_of_nonneg_left (div_le_self hC hN) hB)
    exact (integral_sq_partition_le (f := U) hU hΔ hw₁ hw₂').imp_right
      (fun h ↦ h.trans (le_max_right _ _))
  · obtain ⟨hb₁,hb₂⟩ := hb p q hpq hlow hhigh kind hk
    have he : ∀ ω, U ω = bulkLogGammaPrefix kind N p q ω * bulkLogGammaWalkWeight N q ω := by
      intro ω
      cases kind
      · exact normalized_fullLogGammaPartition_eq N (Nat.cast_nonneg N) p q hpq ω
      · exact normalized_dirichletLogGammaPartition_eq N (Nat.cast_nonneg N) p q hpq ω
      · exact (hk rfl).elim
    have hΔ : MemLp (fun ω ↦ U ω - bulkLogGammaPrefix kind N p q ω) 2 μ := by
      simp_rw [he]
      exact bulkLogGamma_correction_memLp hN kind p q
    have hb₂' : (∫ ω, (U ω - bulkLogGammaPrefix kind N p q ω)^2 ∂μ) ≤ A := by
      simp_rw [he]
      exact hb₂.trans (div_le_self hA hN)
    refine (integral_sq_partition_le (memLp_bulk_normalizedPartition hN hk α p q hpq)
      hΔ hb₁ hb₂').imp_right (fun h ↦ h.trans ?_)
    calc
      2 * (A + A) = 4 * A := by ring
      _ ≤ K := le_max_left _ _

end HalfSpaceKPZ.Polymer
