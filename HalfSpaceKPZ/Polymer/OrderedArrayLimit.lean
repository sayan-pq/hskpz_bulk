module

public import HalfSpaceKPZ.Polymer.OrderedKernelChaos
import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.Tactic.Linarith

/-! # Joint fixed-order convergence for varying ordered kernels -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_sq_orderedWienerIntegral_sub {k : ℕ} (F G : OrderedWienerTests k) :
    (∫ ω, (orderedWienerIntegral k F ω - orderedWienerIntegral k G ω) ^ 2 ∂whiteNoiseLaw) =
      ‖F - G‖ ^ 2 := by
  let W := orderedWienerIntegral k
  have heq : ⇑(W (F - G)) =ᵐ[whiteNoiseLaw] fun ω ↦ W F ω - W G ω := by
    rw [map_sub]
    exact Lp.coeFn_sub (W F) (W G)
  calc
    _ = ∫ ω, W (F - G) ω ^ 2 ∂whiteNoiseLaw :=
      integral_congr_ae (heq.symm.mono fun _ h ↦ congrArg (· ^ (2 : ℕ)) h)
    _ = ‖W (F - G)‖ ^ 2 := (norm_sq_L2_eq_integral_sq _).symm
    _ = _ := by rw [W.norm_map]

/-- Joint convergence for a finite family of varying deterministic kernels on
ordered simplexes. Each discrete kernel needs only finitely many nonzero
ordered cell coefficients. Each order can have its own supports and limit. -/
theorem tendstoInDistribution_finiteProductCellChaos_of_tendsto {I : Type*} [Fintype I]
    (k : I → ℕ) (F : ℕ → ∀ i, OrderedWienerTests (k i)) (G : ∀ i, OrderedWienerTests (k i))
    (S : ℕ → ∀ i, Finset (Fin (k i) → Site))
    (hF : ∀ i, Tendsto (fun N ↦ F N i) atTop (𝓝 (G i)))
    (horder : ∀ N i p, p ∈ S N i → StrictMono (fun j ↦ time (p j)))
    (hzero : ∀ᶠ N : ℕ in atTop, ∀ i p, StrictMono (fun j ↦ time (p j)) → p ∉ S N i →
      productNoiseCellCoefficient N (orderedKernelOnCells (F N i)) p = 0) :
    TendstoInDistribution
      (fun N ω ↦ WithLp.toLp 2 (fun i ↦ finiteProductCellChaos N (S N i) (orderedKernelOnCells (F N i)) ω))
      atTop (fun ω ↦ WithLp.toLp 2 (fun i ↦ orderedWienerIntegral (k i) (G i) ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  classical
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let μ (N : ℕ) := environmentLaw (latticeTheta N)
  let D (N : ℕ) (i : I) := finiteProductCellChaos N (S N i) (orderedKernelOnCells (F N i))
  let W (i : I) := orderedWienerIntegral (k i)
  let X (N : ℕ) (ω : Environment) := e (fun i ↦ D N i ω)
  let Z (ω : NoiseTests → ℝ) := e (fun i ↦ W i (G i) ω)
  have hX (N : ℕ) : Measurable (X N) :=
    e.measurable.comp (Measurable.of_eval fun _ ↦ measurable_finiteProductCellChaos N _ _)
  have hZ : Measurable Z :=
    e.measurable.comp (Measurable.of_eval fun _ ↦ (Lp.stronglyMeasurable _).measurable)
  refine tendstoInDistribution_of_meanSquare_approximation (X := X) (Z := Z)
    (fun N ↦ (hX N).aemeasurable) hZ.aemeasurable ?_
  intro ε hε
  let δ := ε / (4 * ((Fintype.card I : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let B (i : I) := Finsupp.linearCombination ℝ (OrderedRectangleProduct.test (k := k i))
  have hG (i : I) : ∃ q, dist (G i) (B i q) < δ :=
    (denseRange_orderedRectangle_linearCombination (k i)).exists_dist_lt (G i) hδ
  choose Q hQ using hG
  let H (i : I) := B i (Q i)
  let D' (N : ℕ) (i : I) (ω : Environment) :=
    ∑ A ∈ (Q i).support, Q i A * orderedRectangleCellAverageChaos N A.a A.b A.c A.d ω
  let X' (N : ℕ) (ω : Environment) := e (fun i ↦ D' N i ω)
  let Z' (ω : NoiseTests → ℝ) := e (fun i ↦ W i (H i) ω)
  have hconv : TendstoInDistribution X' atTop Z' μ whiteNoiseLaw :=
    (tendstoInDistribution_orderedRectangleLinearCombination k Q).continuous_comp
      (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ))
  have hbudget : (Fintype.card I : ℝ) * (2 * (2 * δ) ^ 2) ≤ ε ^ 2 := by
    have hC : (Fintype.card I : ℝ) * 8 ≤ (4 * ((Fintype.card I : ℝ) + 1)) ^ 2 := by
      nlinarith [sq_nonneg (Fintype.card I : ℝ)]
    have he : (4 * ((Fintype.card I : ℝ) + 1)) * δ = ε := by
      dsimp [δ]
      exact mul_div_cancel₀ _ (by positivity)
    calc
      _ = ((Fintype.card I : ℝ) * 8) * δ ^ 2 := by ring
      _ ≤ (4 * ((Fintype.card I : ℝ) + 1)) ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = ε ^ 2 := by rw [← mul_pow, he]
  refine ⟨X', Z', hconv, ?_, ?_⟩
  · have hlarge : ∀ᶠ N : ℕ in atTop, 6 ≤ 2 * Real.sqrt (N : ℝ) := by
      have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hs.eventually_ge_atTop 3] with N hN
      linarith
    have hv : ∀ᶠ N in atTop, ∀ i, bulkNoiseVariance N ^ k i ≤ 2 := eventually_all.2 fun i ↦
      (by simpa only [one_pow] using tendsto_bulkNoiseVariance.pow (k i) :
        Tendsto (fun N ↦ bulkNoiseVariance N ^ k i) atTop (𝓝 1)).eventually_le_const (by norm_num)
    have hclose : ∀ᶠ N in atTop, ∀ i, ‖F N i - G i‖ < δ := eventually_all.2 fun i ↦ by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hF i) δ hδ
    filter_upwards [eventually_gt_atTop (0 : ℕ), hlarge, hv, hclose, hzero] with N hN hNlarge hV hcloseN hzeroN
    let R (i : I) := S N i ∪ (Q i).support.biUnion fun A ↦ orderedRectangleCellTuples N A.a A.b A.c A.d
    have hR (i : I) (p : Fin (k i) → Site) (hp : p ∈ R i) : StrictMono (fun j ↦ time (p j)) := by
      rcases Finset.mem_union.1 hp with hS | hT
      · exact horder N i p hS
      · obtain ⟨A, _, hpA⟩ := Finset.mem_biUnion.1 hT
        exact (Finset.mem_filter.1 (show p ∈ orderedRectangleCellTuples N A.a A.b A.c A.d from hpA)).2
    have hD (i : I) (ω : Environment) : D N i ω = orderedKernelChaos hN (R i) (F N i) ω :=
      finiteProductCellChaos_eq_of_subset Finset.subset_union_left
        (fun p hp ↦ hzeroN i p (hR i p hp)) ω
    have hD' (i : I) (ω : Environment) : D' N i ω = orderedKernelChaos hN (R i) (H i) ω :=
      (orderedKernelChaos_linearCombination_rectangleProducts hN (Q i) (R i)
        (fun A hA p hp ↦ Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨A, hA, hp⟩))
        (hR i) ω).symm
    have hdiff (i : I) (ω : Environment) :
        D N i ω - D' N i ω = orderedKernelChaos hN (R i) (F N i - H i) ω := by
      rw [hD, hD', map_sub, Pi.sub_apply]
    have hi (i : I) : Integrable (fun ω ↦ (D N i ω - D' N i ω) ^ 2) (μ N) := by
      simp_rw [hdiff, orderedKernelChaos_apply]
      have hm := memLp_finiteProductCellChaos hNlarge (R i) (hR i) (orderedKernelOnCells (F N i - H i))
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
    have hbound (i : I) : (∫ ω, (D N i ω - D' N i ω) ^ 2 ∂(μ N)) ≤ 2 * (2 * δ) ^ 2 := by
      simp_rw [hdiff]
      have hh : ‖F N i - H i‖ ≤ 2 * δ := by
        have hnorm : ‖G i - H i‖ < δ := by simpa only [dist_eq_norm] using hQ i
        calc
          _ = ‖(F N i - G i) + (G i - H i)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖F N i - G i‖ + ‖G i - H i‖ := norm_add_le _ _
          _ ≤ 2 * δ := by rw [two_mul]; exact add_le_add (hcloseN i).le hnorm.le
      calc
        _ ≤ bulkNoiseVariance N ^ k i * ‖F N i - H i‖ ^ 2 :=
          integral_sq_orderedKernelChaos_le hN hNlarge (R i) (hR i) _
        _ ≤ 2 * (2 * δ) ^ 2 :=
          mul_le_mul (hV i) (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _) (by norm_num)
    have heq (ω : Environment) :
        ‖X N ω - X' N ω‖ ^ 2 = ∑ i, (D N i ω - D' N i ω) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [X, X', e, MeasurableEquiv.toLp_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    exact (Finset.sum_le_sum fun i _ ↦ hbound i).trans (by simpa only [Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] using hbudget)
  · have hi (i : I) : Integrable (fun ω ↦ (W i (H i) ω - W i (G i) ω) ^ 2) whiteNoiseLaw :=
      (memLp_two_iff_integrable_sq ((Lp.memLp _).sub (Lp.memLp _)).aestronglyMeasurable).1
        ((Lp.memLp (W i (H i))).sub (Lp.memLp (W i (G i))))
    have heq (ω : NoiseTests → ℝ) :
        ‖Z' ω - Z ω‖ ^ 2 = ∑ i, (W i (H i) ω - W i (G i) ω) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Z, Z', e, MeasurableEquiv.toLp_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    have hbound (i : I) : (∫ ω, (W i (H i) ω - W i (G i) ω) ^ 2 ∂whiteNoiseLaw) ≤ 2 * (2 * δ) ^ 2 := by
      change (∫ ω, (orderedWienerIntegral (k i) (H i) ω - orderedWienerIntegral (k i) (G i) ω) ^ 2
        ∂whiteNoiseLaw) ≤ _
      rw [integral_sq_orderedWienerIntegral_sub]
      have hh : ‖H i - G i‖ ≤ δ := (by simpa only [dist_eq_norm, norm_sub_rev] using hQ i : ‖H i - G i‖ < δ).le
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by nlinarith [sq_nonneg δ])
    exact (Finset.sum_le_sum fun i _ ↦ hbound i).trans (by simpa only [Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] using hbudget)

/-- A finite partial sum of discrete chaoses through order m minus one. -/
@[expose] noncomputable def finiteProductCellChaosPartialSum (m N : ℕ)
    (F : ∀ r, OrderedWienerTests r) (S : ∀ r, Finset (Fin r → Site)) (ω : Environment) : ℝ :=
  ∑ r : Fin m, finiteProductCellChaos N (S r) (orderedKernelOnCells (F r)) ω

/-- The corresponding partial sum of Wiener chaoses, all on the same noise space. -/
@[expose] noncomputable def orderedWienerPartialSum (m : ℕ) (F : ∀ r, OrderedWienerTests r)
    (ω : NoiseTests → ℝ) : ℝ :=
  ∑ r : Fin m, orderedWienerIntegral r (F r) ω

theorem tendstoInDistribution_finiteProductCellChaosPartialSum {I : Type*} [Fintype I] (m : ℕ)
    (F : ℕ → I → ∀ r, OrderedWienerTests r) (G : I → ∀ r, OrderedWienerTests r)
    (S : ℕ → I → ∀ r, Finset (Fin r → Site))
    (hF : ∀ i (r : Fin m), Tendsto (fun N ↦ F N i r) atTop (𝓝 (G i r)))
    (horder : ∀ N i (r : Fin m) p, p ∈ S N i r → StrictMono (fun j ↦ time (p j)))
    (hzero : ∀ᶠ N : ℕ in atTop, ∀ i (r : Fin m) p, StrictMono (fun j ↦ time (p j)) → p ∉ S N i r →
      productNoiseCellCoefficient N (orderedKernelOnCells (F N i r)) p = 0) :
    TendstoInDistribution
      (fun N ω ↦ WithLp.toLp 2 (fun i ↦ finiteProductCellChaosPartialSum m N (F N i) (S N i) ω))
      atTop (fun ω ↦ WithLp.toLp 2 (fun i ↦ orderedWienerPartialSum m (G i) ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let J := I × Fin m
  let L (x : WithLp 2 (J → ℝ)) : WithLp 2 (I → ℝ) := WithLp.toLp 2 (fun i ↦ ∑ r : Fin m, x (i, r))
  have hL : Continuous L := (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp <|
    continuous_pi fun i ↦ continuous_finsetSum _ fun r _ ↦ PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) (i, r)
  have ht := tendstoInDistribution_finiteProductCellChaos_of_tendsto
    (I := J) (fun j ↦ j.2.val) (fun N j ↦ F N j.1 j.2) (fun j ↦ G j.1 j.2)
    (fun N j ↦ S N j.1 j.2) (fun j ↦ hF j.1 j.2) (fun N j ↦ horder N j.1 j.2)
    (hzero.mono fun _ h j ↦ h j.1 j.2)
  exact TendstoInDistribution.continuous_comp (g := L) hL ht

/-- The joint limit of the full chaos sums follows from the fixed-order kernel
limits and uniform mean-square truncation on the discrete and continuum sides. -/
theorem tendstoInDistribution_chaos_of_truncation {I : Type*} [Fintype I]
    (F : ℕ → I → ∀ r, OrderedWienerTests r) (G : I → ∀ r, OrderedWienerTests r)
    (S : ℕ → I → ∀ r, Finset (Fin r → Site))
    (hF : ∀ i r, Tendsto (fun N ↦ F N i r) atTop (𝓝 (G i r)))
    (horder : ∀ N i r p, p ∈ S N i r → StrictMono (fun j ↦ time (p j)))
    (hzero : ∀ i r, ∀ᶠ N : ℕ in atTop, ∀ p, StrictMono (fun j ↦ time (p j)) → p ∉ S N i r →
      productNoiseCellCoefficient N (orderedKernelOnCells (F N i r)) p = 0)
    {X : ℕ → Environment → WithLp 2 (I → ℝ)} {Z : (NoiseTests → ℝ) → WithLp 2 (I → ℝ)}
    (hX : ∀ N, AEMeasurable (X N) (environmentLaw (latticeTheta N))) (hZ : AEMeasurable Z whiteNoiseLaw)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
      let X' N ω := WithLp.toLp 2 (fun i ↦ finiteProductCellChaosPartialSum m N (F N i) (S N i) ω)
      let Z' ω := WithLp.toLp 2 (fun i ↦ orderedWienerPartialSum m (G i) ω)
      (∀ᶠ N : ℕ in atTop, Integrable (fun ω ↦ ‖X N ω - X' N ω‖ ^ 2) (environmentLaw (latticeTheta N)) ∧
        (∫ ω, ‖X N ω - X' N ω‖ ^ 2 ∂environmentLaw (latticeTheta N)) ≤ ε ^ 2) ∧
      Integrable (fun ω ↦ ‖Z' ω - Z ω‖ ^ 2) whiteNoiseLaw ∧
        (∫ ω, ‖Z' ω - Z ω‖ ^ 2 ∂whiteNoiseLaw) ≤ ε ^ 2) :
    TendstoInDistribution X atTop Z (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  refine tendstoInDistribution_of_meanSquare_approximation hX hZ fun ε hε ↦ ?_
  obtain ⟨m, hXm, hZm, hZsmall⟩ := htail ε hε
  have hsupport : ∀ᶠ N : ℕ in atTop, ∀ i (r : Fin m) p,
      StrictMono (fun j ↦ time (p j)) → p ∉ S N i r →
        productNoiseCellCoefficient N (orderedKernelOnCells (F N i r)) p = 0 :=
    eventually_all.2 fun i ↦ eventually_all.2 fun r : Fin m ↦ hzero i r
  exact ⟨_, _, tendstoInDistribution_finiteProductCellChaosPartialSum m F G S
    (fun i r ↦ hF i r) (fun N i r ↦ horder N i r) hsupport, hXm, hZm, hZsmall⟩

end HalfSpaceKPZ.Polymer
