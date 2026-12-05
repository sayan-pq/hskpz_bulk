module

public import HalfSpaceKPZ.Polymer.WalkKernelCells
public import HalfSpaceKPZ.Probability.SHEChaos
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-! # Mean-square truncation of the lattice and continuum chaos series -/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

private theorem summable_gamma_order {B : ℝ} (hB : 0 ≤ B) :
    Summable (fun k : ℕ ↦ B ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2)) := by
  let g := Gamma (1 / 2)
  have hg : 0 < g := Gamma_pos_of_pos (by norm_num)
  let C := B / g
  have hC : 0 ≤ C := div_nonneg hB hg.le
  have hsum := (summable_pow_mul_timeGapIntegral_half C hC (T := 1) zero_lt_one).mul_left C
  refine hsum.congr fun k ↦ ?_
  rw [timeGapIntegral_half_eq k (T := 1) zero_lt_one, Real.one_rpow, one_mul, ← mul_assoc, ← pow_succ']
  simp only [C, div_pow]
  field_simp [hg.ne', (Gamma_pos_of_pos (by positivity : 0 < ((k : ℝ) + 1) / 2)).ne']
  rfl

private theorem summable_sqrt_gamma_order {B : ℝ} (hB : 0 ≤ B) :
    Summable (fun k : ℕ ↦ Real.sqrt (B ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2))) := by
  let F (k : ℕ) := B ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2)
  have hF (k : ℕ) : 0 ≤ F k := div_nonneg (pow_nonneg hB _) (Gamma_pos_of_pos (by positivity)).le
  have hscaled : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * F k) := by
    refine ((summable_gamma_order (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)).div_const 2).congr fun k ↦ ?_
    rw [mul_pow, pow_succ (2 : ℝ) k]
    simp only [F]
    ring
  have hgeo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k ↦ Real.sqrt_nonneg (F k)) ?_ (hgeo.add hscaled)
  intro k
  let q := (2 : ℝ) ^ k
  have hq : 0 < q := pow_pos (by norm_num) _
  have hprod : q * (1 / 2 : ℝ) ^ k = 1 := by dsimp only [q]; rw [← mul_pow]; norm_num
  have hsq : (q * Real.sqrt (F k)) ^ 2 = q ^ 2 * F k := by rw [mul_pow, sq_sqrt (hF k)]
  apply le_of_mul_le_mul_left ?_ hq
  change q * Real.sqrt (F k) ≤ q * ((1 / 2 : ℝ) ^ k + q * F k)
  rw [mul_add, hprod, ← mul_assoc, ← pow_two, ← hsq]
  nlinarith only [sq_nonneg (q * Real.sqrt (F k) - 1 / 2)]

/-- A summable norm bound for a chaos with the deterministic Gamma envelope
and a variance bounded by two. -/
@[expose] noncomputable def walkChaosOrderEnvelope (B : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((2 * B) ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2))

theorem summable_walkChaosOrderEnvelope {B : ℝ} (hB : 0 ≤ B) : Summable (walkChaosOrderEnvelope B) :=
  summable_sqrt_gamma_order (mul_nonneg (by norm_num) hB)

private noncomputable def walkKernelTerm (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site) (r : ℕ)
    (hlarge : 6 ≤ 2 * Real.sqrt (N : ℝ)) : Lp ℝ 2 (environmentLaw (latticeTheta N)) :=
  let S := walkKernelTuples kind p q r
  let F := walkOrderedWienerKernel N kind m p q r
  (memLp_finiteProductCellChaos hlarge S
    (fun _ h ↦ (mem_walkKernelTuples.mp h).2.1) (orderedKernelOnCells F)).toLp
    (finiteProductCellChaos N S (orderedKernelOnCells F))

private theorem coeFn_walkKernelTerm (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site) (r : ℕ)
    (hlarge : 6 ≤ 2 * Real.sqrt (N : ℝ)) :
    ⇑(walkKernelTerm N kind m p q r hlarge) =ᵐ[environmentLaw (latticeTheta N)]
      finiteProductCellChaos N (walkKernelTuples kind p q r)
        (orderedKernelOnCells (walkOrderedWienerKernel N kind m p q r)) :=
  by
    rw [walkKernelTerm]
    exact MemLp.coeFn_toLp _

private theorem norm_walkKernelTerm_le_envelope {N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) (r : ℕ)
    (hlarge : 6 ≤ 2 * Real.sqrt (N : ℝ)) (hvariance : bulkNoiseVariance N ≤ 2)
    {B : ℝ} (hB : 0 ≤ B) (hGamma : ‖walkOrderedWienerKernel N kind m p q r‖ ^ 2 ≤
      B ^ (r + 1) / Gamma (((r : ℝ) + 1) / 2)) :
    ‖walkKernelTerm N kind m p q r hlarge‖ ≤ walkChaosOrderEnvelope B r := by
  let D := walkKernelTerm N kind m p q r hlarge
  let f := walkOrderedWienerKernel N kind m p q r
  let S := walkKernelTuples kind p q r
  have ha := coeFn_walkKernelTerm N kind m p q r hlarge
  have hv : 0 ≤ bulkNoiseVariance N :=
    zero_le_one.trans (one_le_bulkNoiseVariance (by linarith))
  have hΓ : 0 < Gamma (((r : ℝ) + 1) / 2) := Gamma_pos_of_pos (by positivity)
  have hbound : ‖D‖ ^ 2 ≤ bulkNoiseVariance N ^ r * ‖f‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral_sq]
    rw [integral_congr_ae (ha.mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)]
    change (∫ ω, orderedKernelChaos hN S f ω ^ 2 ∂environmentLaw (latticeTheta N)) ≤ _
    exact integral_sq_orderedKernelChaos_le hN hlarge S (fun _ h ↦ (mem_walkKernelTuples.mp h).2.1) f
  apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  change ‖D‖ ^ 2 ≤ (Real.sqrt ((2 * B) ^ (r + 1) / Gamma (((r : ℝ) + 1) / 2))) ^ 2
  rw [sq_sqrt (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) hB) _) hΓ.le)]
  calc
    ‖D‖ ^ 2 ≤ bulkNoiseVariance N ^ r * ‖f‖ ^ 2 := hbound
    _ ≤ (2 : ℝ) ^ r * (B ^ (r + 1) / Gamma (((r : ℝ) + 1) / 2)) :=
      mul_le_mul (pow_le_pow_left₀ hv hvariance _) hGamma (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r])
          (pow_nonneg hB _)) hΓ.le

/-- The mean-square error from truncating the discrete chaos at order `l`
is bounded by the square of a deterministic shifted Gamma tail. -/
theorem walkModelPrefix_sq_sub_partialSum_le {N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q : Site} (hpq : time p ≤ time q) (l : ℕ)
    (hlarge : 6 ≤ 2 * Real.sqrt (N : ℝ)) (hvariance : bulkNoiseVariance N ≤ 2)
    {B : ℝ} (hB : 0 ≤ B) (hGamma : ∀ r, ‖walkOrderedWienerKernel N kind m p q r‖ ^ 2 ≤
      B ^ (r + 1) / Gamma (((r : ℝ) + 1) / 2)) :
    let R (ω : Environment) := walkModelPrefix N kind m p q ω -
      finiteProductCellChaosPartialSum l N (walkOrderedWienerKernel N kind m p q)
        (walkKernelTuples kind p q) ω
    Integrable (fun ω ↦ R ω ^ 2) (environmentLaw (latticeTheta N)) ∧
      (∫ ω, R ω ^ 2 ∂environmentLaw (latticeTheta N)) ≤
        (∑' j : ℕ, walkChaosOrderEnvelope B (j + l)) ^ 2 := by
  let μ := environmentLaw (latticeTheta N)
  let L := max l (stepCount p q + 1)
  let W := Finset.Ico l L
  let F := walkOrderedWienerKernel N kind m p q
  let S := walkKernelTuples kind p q
  let X (r : ℕ) := finiteProductCellChaos N (S r) (orderedKernelOnCells (F r))
  let Q (r : ℕ) := walkKernelTerm N kind m p q r hlarge
  let D : Lp ℝ 2 μ := ∑ r ∈ W, Q r
  let R (ω : Environment) := walkModelPrefix N kind m p q ω -
    finiteProductCellChaosPartialSum l N F S ω
  have hX (ω : Environment) : (∑ r ∈ W, X r ω) = R ω := by
    rw [Finset.sum_Ico_eq_sub _ (le_max_left _ _)]
    have hprefix : walkModelPrefix N kind m p q ω = ∑ r ∈ Finset.range L, X r ω := by
      rw [walkModelPrefix_eq_tsum_finiteProductCellChaos N hN kind m p q hpq]
      apply tsum_eq_sum
      intro r hr
      have hk : stepCount p q < r := by
        have hle := Nat.le_of_not_lt (fun hr' ↦ hr (Finset.mem_range.mpr hr'))
        exact (Nat.lt_succ_self _).trans_le ((le_max_right l _).trans hle)
      simp only [walkKernelTuples_eq_empty_of_stepCount_lt hk, finiteProductCellChaos,
        Finset.sum_empty]
    change _ = walkModelPrefix N kind m p q ω - _
    rw [hprefix, finiteProductCellChaosPartialSum]
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ X r ω) l]
  have hcoe : ⇑D =ᵐ[μ] R := by
    refine (Lp.coeFn_fun_finsetSum W Q).trans ?_
    filter_upwards [ae_all_iff.mpr fun r ↦ coeFn_walkKernelTerm N kind m p q r hlarge] with ω hω
    exact (Finset.sum_congr rfl fun r _ ↦ hω r).trans (hX ω)
  have hInt : Integrable (fun ω ↦ R ω ^ 2) μ :=
    (Lp.memLp D).integrable_sq.congr (hcoe.mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)
  have hpos (r : ℕ) : 0 ≤ walkChaosOrderEnvelope B r := sqrt_nonneg _
  have htail := (summable_nat_add_iff l).mpr (summable_walkChaosOrderEnvelope hB)
  have hnorm : ‖D‖ ≤ ∑' j : ℕ, walkChaosOrderEnvelope B (j + l) := by
    calc
      _ ≤ ∑ r ∈ W, ‖Q r‖ := norm_sum_le W Q
      _ ≤ ∑ r ∈ W, walkChaosOrderEnvelope B r := Finset.sum_le_sum fun r _ ↦
        norm_walkKernelTerm_le_envelope hN kind m p q r hlarge hvariance hB (hGamma r)
      _ ≤ _ := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_comm l]
        exact htail.sum_le_tsum _ (fun j _ ↦ hpos (j + l))
  refine ⟨hInt, ?_⟩
  change (∫ ω, R ω ^ 2 ∂μ) ≤ _
  rw [integral_congr_ae (hcoe.symm.mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h),
    ← norm_sq_L2_eq_integral_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The Wiener partial sums converge in mean square to the complete SHE series. -/
theorem eventually_sq_orderedWienerPartialSum_sub_sheChaosKernel_le
    {p : ℝ → ℝ → ℝ → ℝ} {a b : ℝ × ℝ}
    (H : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop,
      let R ω := orderedWienerPartialSum l (kernelChainTest H hab) ω - sheChaosKernel H hab ω
      Integrable (fun ω ↦ R ω ^ 2) whiteNoiseLaw ∧
        (∫ ω, R ω ^ 2 ∂whiteNoiseLaw) ≤ δ ^ 2 := by
  let Z := sheChaosKernel H hab
  let T := sheChaosTerm H hab
  have hT : Summable T := (summable_norm_sheChaosTerm H hab).of_norm
  have hconv := hT.hasSum.tendsto_sum_nat
  have hZ : Z = ∑' r, T r := sheChaosKernel_eq_tsum H hab
  rw [← hZ] at hconv
  filter_upwards [Metric.tendsto_nhds.mp hconv δ hδ] with l hl
  let Y : Lp ℝ 2 whiteNoiseLaw := ∑ r ∈ Finset.range l, T r
  let R ω := orderedWienerPartialSum l (kernelChainTest H hab) ω - Z ω
  have hY : ⇑Y =ᵐ[whiteNoiseLaw] orderedWienerPartialSum l (kernelChainTest H hab) := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    exact ae_of_all _ fun ω ↦ by
      rw [orderedWienerPartialSum, Fin.sum_univ_eq_sum_range
        (fun r ↦ orderedWienerIntegral r (kernelChainTest H hab r) ω) l]
      rfl
  have hR : ⇑(Y - Z) =ᵐ[whiteNoiseLaw] R :=
    (Lp.coeFn_sub Y Z).trans (hY.mono fun ω h ↦ by
      change Y ω - Z ω = R ω
      rw [h])
  have hR₂ : (fun ω ↦ (Y - Z) ω ^ 2) =ᵐ[whiteNoiseLaw] (fun ω ↦ R ω ^ 2) :=
    hR.mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h
  refine ⟨(Lp.memLp (Y - Z)).integrable_sq.congr hR₂, ?_⟩
  change (∫ ω, R ω ^ 2 ∂whiteNoiseLaw) ≤ _
  rw [integral_congr_ae hR₂.symm, ← norm_sq_L2_eq_integral_sq]
  have hnorm : ‖Y - Z‖ < δ := by simpa only [dist_eq_norm] using hl
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2

private theorem meanSquare_vector_sub_le {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} (X Y : I → Ω → ℝ) (δ ε : ℝ)
    (hi : ∀ i, Integrable (fun ω ↦ (X i ω - Y i ω) ^ 2) μ ∧
      (∫ ω, (X i ω - Y i ω) ^ 2 ∂μ) ≤ δ ^ 2)
    (hbudget : (Fintype.card I : ℝ) * δ ^ 2 ≤ ε ^ 2) :
    let R ω := WithLp.toLp 2 (fun i ↦ X i ω) - WithLp.toLp 2 (fun i ↦ Y i ω)
    Integrable (fun ω ↦ ‖R ω‖ ^ 2) μ ∧ (∫ ω, ‖R ω‖ ^ 2 ∂μ) ≤ ε ^ 2 := by
  have heq (ω : Ω) : ‖WithLp.toLp 2 (fun i ↦ X i ω) - WithLp.toLp 2 (fun i ↦ Y i ω)‖ ^ 2 =
      ∑ i, (X i ω - Y i ω) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (hi i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).1)]
  exact (Finset.sum_le_sum (fun i _ ↦ (hi i).2)).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hbudget)

/-- The lattice and continuum tails meet the simultaneous truncation budget
required by the joint ordered-array convergence theorem. -/
theorem walkChaos_meanSquare_truncation {I : Type*} [Fintype I]
    (kind : I → WalkKind) (m : ℕ → I → ℝ) (p q : ℕ → I → Site)
    (a b : I → ℝ × ℝ) (K : I → ℝ → ℝ → ℝ → ℝ)
    (hab : ∀ i, (a i).2 < (b i).2)
    (H : ∀ i, GaussianKernelBound (K i) ((b i).2 - (a i).2))
    (hpq : ∀ᶠ N in atTop, ∀ i, time (p N i) ≤ time (q N i))
    (hGamma : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ r : ℕ,
      ‖walkOrderedWienerKernel N (kind i) (m N i) (p N i) (q N i) r‖ ^ 2 ≤
        B ^ (r + 1) / Gamma (((r : ℝ) + 1) / 2))
    {ε : ℝ} (hε : 0 < ε) : ∃ l : ℕ,
      let X N (ω : Environment) := WithLp.toLp 2 (fun i ↦ walkModelPrefix N (kind i) (m N i) (p N i) (q N i) ω)
      let X' N ω := WithLp.toLp 2 (fun i ↦ finiteProductCellChaosPartialSum l N
        (walkOrderedWienerKernel N (kind i) (m N i) (p N i) (q N i))
        (walkKernelTuples (kind i) (p N i) (q N i)) ω)
      let Z ω := WithLp.toLp 2 (fun i ↦ sheChaosKernel (H i) (hab i) ω)
      let Z' ω := WithLp.toLp 2 (fun i ↦ orderedWienerPartialSum l (kernelChainTest (H i) (hab i)) ω)
      (∀ᶠ N in atTop, Integrable (fun ω ↦ ‖X N ω - X' N ω‖ ^ 2) (environmentLaw (latticeTheta N)) ∧
        (∫ ω, ‖X N ω - X' N ω‖ ^ 2 ∂environmentLaw (latticeTheta N)) ≤ ε ^ 2) ∧
      Integrable (fun ω ↦ ‖Z' ω - Z ω‖ ^ 2) whiteNoiseLaw ∧
      (∫ ω, ‖Z' ω - Z ω‖ ^ 2 ∂whiteNoiseLaw) ≤ ε ^ 2 := by
  classical
  choose B hB hG using hGamma
  let c : ℝ := Fintype.card I
  let δ := ε / (c + 1)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbudget : c * δ ^ 2 ≤ ε ^ 2 := by
    have heq : (c + 1) * δ = ε := by unfold δ; exact mul_div_cancel₀ _ (by positivity)
    calc
      _ ≤ (c + 1) ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c]) (sq_nonneg _)
      _ = ε ^ 2 := by rw [← mul_pow, heq]
  have hLt : ∀ᶠ l : ℕ in atTop, ∀ i, (∑' j : ℕ, walkChaosOrderEnvelope (B i) (j + l)) ≤ δ :=
    eventually_all.mpr fun i ↦ (tendsto_sum_nat_add (walkChaosOrderEnvelope (B i))).eventually_le_const hδ
  have hCt := eventually_all.mpr fun i ↦ eventually_sq_orderedWienerPartialSum_sub_sheChaosKernel_le
    (H i) (hab i) hδ
  obtain ⟨l, hl, hcontinuum⟩ := (hLt.and hCt).exists
  refine ⟨l, ?_, ?_⟩
  · have hlarge : ∀ᶠ N : ℕ in atTop, 6 ≤ 2 * Real.sqrt (N : ℝ) := by
      have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hs.eventually_ge_atTop 3] with N hN
      linarith
    have hvariance : ∀ᶠ N : ℕ in atTop, bulkNoiseVariance N ≤ 2 :=
      tendsto_bulkNoiseVariance.eventually_le_const (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpq, hlarge, hvariance, eventually_all.mpr hG] with
      N hN hpq' hlarge' hvariance' hG'
    refine meanSquare_vector_sub_le _ _ δ ε (fun i ↦ ?_) hbudget
    have htail := walkModelPrefix_sq_sub_partialSum_le hN (kind i) (m N i) (hpq' i) l
      hlarge' hvariance' (hB i) (hG' i)
    refine ⟨htail.1, htail.2.trans ?_⟩
    exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ sqrt_nonneg _) (hl i) 2
  · exact meanSquare_vector_sub_le _ _ δ ε hcontinuum hbudget

end HalfSpaceKPZ.Polymer
