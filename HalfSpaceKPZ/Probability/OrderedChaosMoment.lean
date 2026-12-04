module

public import HalfSpaceKPZ.Probability.GaussianChaosMoment
public import HalfSpaceKPZ.Probability.L2Tensor
public import HalfSpaceKPZ.Probability.OrderedWiener
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-! # Higher moments of the ordered Wiener integrals -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ

private theorem ae_sum_orthonormal_coordinates
    {d : ℕ} (B : Fin d → NoiseTests) (c : Fin d → ℝ) (f : NoiseTests)
    (hf : ∑ i, c i • B i = f) :
    ∀ᵐ ω ∂whiteNoiseLaw, ω f = ∑ i, c i * whiteNoiseIntegral (B i) ω := by
  have hlin : (∑ i, c i • whiteNoiseIntegral (B i)) = whiteNoiseIntegral f := by
    rw [← hf, map_sum]
    simp only [map_smul]
  filter_upwards [coeFn_whiteNoiseIntegral f,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • whiteNoiseIntegral (B i)),
    ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (c i) (whiteNoiseIntegral (B i)))] with ω hF hSum hSmul
  rw [← hF, ← hlin, hSum]
  exact Finset.sum_congr rfl fun i _ ↦ hSmul i

private theorem exists_ae_eq_squareFree_common_grid {n : ℕ}
    {J K : Type} [Fintype K] {S : J → Set (ℝ × ℝ)}
    (hMeas : ∀ j, MeasurableSet (S j))
    (hS : Pairwise (fun j k ↦ Disjoint (S j) (S k)))
    (a : K → ℝ) (k : K → Fin n → J) (hk : ∀ q, Function.Injective (k q))
    (g : ∀ q i, SupportedTests (S (k q i))) :
    ∃ (d : ℕ) (f : Fin d → NoiseTests), Orthonormal ℝ f ∧
      ∃ (I : Type) (T : Finset I) (c : I → ℝ) (E : I → Finset (Fin d)),
        (∀ i ∈ T, (E i).card = n) ∧
        (⇑(∑ q, a q • elementaryWienerL2 (g q) (hS.comp_of_injective (hk q))) :
          (NoiseTests → ℝ) → ℝ) =ᵐ[whiteNoiseLaw]
          fun ω ↦ ∑ i ∈ T, c i * ∏ j ∈ E i, whiteNoiseIntegral (f j) ω := by
  classical
  let used := Finset.univ.image (fun p : K × Fin n ↦ k p.1 p.2)
  let j (q : K) (i : Fin n) : used := ⟨k q i, Finset.mem_image.mpr ⟨(q,i), Finset.mem_univ _, rfl⟩⟩
  let F (v : used) (p : K × Fin n) : NoiseTests := if k p.1 p.2 = v.val then (g p.1 p.2).val else 0
  let V (v : used) : Submodule ℝ NoiseTests := Submodule.span ℝ (range (F v))
  have hV (v : used) : V v ≤ supportedL2 volume (S v.val) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    change (if k p.1 p.2 = v.val then (g p.1 p.2).val else 0) ∈ _
    by_cases h : k p.1 p.2 = v.val
    · rw [ite_eq_left h, ← h]
      exact (mem_supportedL2_iff volume).mpr
        ((ae_restrict_iff' (hMeas (k p.1 p.2)).compl).mpr (g p.1 p.2).property)
    · rw [ite_eq_right h]
      exact Submodule.zero_mem _
  have hFinite (v : used) : FiniteDimensional ℝ (V v) :=
    FiniteDimensional.span_of_finite ℝ (finite_range (F v))
  let d (v : used) := Module.finrank ℝ (V v)
  let B (v : used) := stdOrthonormalBasis ℝ (V v)
  let P := Σ v : used, Fin (d v)
  let D := Fintype.card P
  let e : P ≃ Fin D := Fintype.equivFin P
  let f (i : Fin D) : NoiseTests := (B (e.symm i).1 (e.symm i).2).val
  have hB : Orthonormal ℝ (fun p : P ↦ (B p.1 p.2).val) := by
    rw [orthonormal_iff_ite]
    rintro ⟨v,i⟩ ⟨w,r⟩
    by_cases h : v = w
    · subst w
      have hi := orthonormal_iff_ite.mp (B v).orthonormal i r
      change ⟪(B v i).val, (B v r).val⟫_ℝ = _ at hi
      have hEq : (⟨v,i⟩ : P) = ⟨v,r⟩ ↔ i = r := by
        exact ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ congrArg (Sigma.mk v) h⟩
      simpa only [hEq] using hi
    · have hne : (⟨v,i⟩ : P) ≠ ⟨w,r⟩ := fun he ↦ h (congrArg Sigma.fst he)
      rw [ite_eq_right hne]
      exact inner_eq_zero_of_disjoint_support (hS (fun he ↦ h (Subtype.ext he)))
        ⟨_, (ae_restrict_iff' (hMeas v.val).compl).mp ((mem_supportedL2_iff volume).mp (hV v (B v i).property))⟩
        ⟨_, (ae_restrict_iff' (hMeas w.val).compl).mp ((mem_supportedL2_iff volume).mp (hV w (B w r).property))⟩
  have hf : Orthonormal ℝ f := hB.comp e.symm e.symm.injective
  let G (q : K) (i : Fin n) : V (j q i) := ⟨(g q i).val, Submodule.subset_span
    (show (g q i).val ∈ range (F (j q i)) from ⟨(q,i), ite_eq_left rfl⟩)⟩
  let C (q : K) (i : Fin n) (r : Fin (d (j q i))) := (B (j q i)).repr (G q i) r
  let index (q : K) (i : Fin n) (r : Fin (d (j q i))) : Fin D := e ⟨j q i,r⟩
  have hsum (q : K) (i : Fin n) :
      ∑ r, C q i r • f (index q i r) = (g q i).val := by
    have hF (r : Fin (d (j q i))) : f (index q i r) = (B (j q i) r).val := by
      let p : P := ⟨j q i, r⟩
      have he : e.symm (e p) = p := e.symm_apply_apply p
      have h := congrArg (fun q : P ↦ (B q.1 q.2).val) he
      exact h
    simp_rw [hF]
    have h := congrArg Subtype.val ((B (j q i)).sum_repr (G q i))
    rw [Submodule.coe_sum] at h
    simpa only [Submodule.coe_smul] using h
  let L := Σ q : K, ∀ i, Fin (d (j q i))
  let E (l : L) := Finset.univ.image (fun i ↦ index l.1 i (l.2 i))
  have hE (l : L) : Function.Injective (fun i ↦ index l.1 i (l.2 i)) := by
    intro i u h
    exact hk l.1 (congrArg (fun p : P ↦ p.1.val) (e.injective h))
  let c (l : L) := a l.1 * ∏ i, C l.1 i (l.2 i)
  refine ⟨D,f,hf,L,Finset.univ,c,E,fun l _ ↦ ?_,?_⟩
  · simp only [E, Finset.card_image_of_injective _ (hE l), Finset.card_univ, Fintype.card_fin]
  · have hEprod (l : L) (ω : NoiseTests → ℝ) :
        ∏ r ∈ E l, whiteNoiseIntegral (f r) ω =
          ∏ i, whiteNoiseIntegral (f (index l.1 i (l.2 i))) ω := by
      dsimp only [E]
      rw [Finset.prod_image (hE l).injOn]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun q ↦ a q • elementaryWienerL2 (g q) (hS.comp_of_injective (hk q))),
      ae_all_iff.mpr (fun q ↦ (Lp.coeFn_smul (a q) (elementaryWienerL2 (g q) (hS.comp_of_injective (hk q)))).trans
        ((coeFn_elementaryWienerL2 (g q) (hS.comp_of_injective (hk q))).const_smul (a q))),
      ae_all_iff.mpr (fun q ↦ ae_all_iff.mpr fun i ↦ ae_sum_orthonormal_coordinates _ _ _ (hsum q i))] with ω hSum hElem hCoord
    simp only [hSum, hElem, Pi.smul_apply, smul_eq_mul, elementaryWiener, hCoord, hEprod]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fintype.prod_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by
      dsimp only [c]
      rw [Finset.prod_mul_distrib, ← mul_assoc]

/-- Nonnegative even-moment bounds in terms of the second norm are closed
under convergence in the second norm. -/
theorem isClosed_evenPow_le_L2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) {A : ℝ}
    (hA : 0 ≤ A) :
    IsClosed {Y : Lp ℝ 2 μ | Integrable (fun ω ↦ Y ω ^ (2*m)) μ ∧
      (∫ ω, Y ω ^ (2*m) ∂μ) ≤ (A * ‖Y‖ ^ 2) ^ m} := by
  rw [← isSeqClosed_iff_isClosed]
  intro X Y hX hY
  have h := tendstoInMeasure_of_tendsto_Lp hY
  obtain ⟨k, hk, hAE⟩ := h.exists_seq_tendsto_ae'
  let P (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ^ (2*m))
  have hP : Continuous P := ENNReal.continuous_ofReal.comp (continuous_id.pow _)
  have hnonneg (x : ℝ) : 0 ≤ x ^ (2*m) := by rw [pow_mul]; positivity
  have hXm (i : ℕ) : AEMeasurable (fun ω ↦ P (X (k i) ω)) μ :=
    hP.measurable.comp_aemeasurable (Lp.aestronglyMeasurable (X (k i))).aemeasurable
  have hYm : AEMeasurable (fun ω ↦ P (Y ω)) μ :=
    hP.measurable.comp_aemeasurable (Lp.aestronglyMeasurable Y).aemeasurable
  have hPae : (fun ω ↦ P (Y ω)) =ᵐ[μ] fun ω ↦ atTop.liminf (fun i ↦ P (X (k i) ω)) := by
    filter_upwards [hAE] with ω hω
    exact ((hP.tendsto _).comp hω).liminf_eq.symm
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal ((A * ‖X (k i)‖ ^ 2) ^ m)) atTop
      (𝓝 (ENNReal.ofReal ((A * ‖Y‖ ^ 2) ^ m))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((((hY.comp hk).norm.pow 2).const_mul A).pow m)
  have hle (i : ℕ) : (∫⁻ ω, P (X (k i) ω) ∂μ) ≤ ENNReal.ofReal ((A * ‖X (k i)‖ ^ 2) ^ m) := by
    obtain ⟨hi, hi'⟩ := hX (k i)
    dsimp only [P]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ hnonneg (X (k i) ω))]
    exact ENNReal.ofReal_le_ofReal hi'
  have hFY : (∫⁻ ω, P (Y ω) ∂μ) ≤ ENNReal.ofReal ((A * ‖Y‖ ^ 2) ^ m) := by
    rw [lintegral_congr_ae hPae, ← hlim.liminf_eq]
    exact (lintegral_liminf_le' hXm).trans (Filter.liminf_le_liminf (Eventually.of_forall hle))
  have hInt : Integrable (fun ω ↦ Y ω ^ (2*m)) μ :=
    (integrable_toReal_of_lintegral_ne_top hYm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFY)).congr
      (ae_of_all _ fun ω ↦ ENNReal.toReal_ofReal (hnonneg (Y ω)))
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun ω ↦ hnonneg (Y ω))] at hFY
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hFY

/-- The even moment of any ordered Wiener integral is bounded by its second
moment with an exponential cost in the Wiener order. -/
theorem exists_integrable_and_integral_orderedWiener_evenPow_le (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (g : OrderedWienerTests n),
      Integrable (fun ω ↦ orderedWienerIntegral n g ω ^ (2*m)) whiteNoiseLaw ∧
      (∫ ω, orderedWienerIntegral n g ω ^ (2*m) ∂whiteNoiseLaw) ≤ (C ^ n * ‖g‖ ^ 2) ^ m := by
  classical
  obtain ⟨C, hC, hGaussian⟩ := exists_integrable_and_integral_whiteNoise_squareFree_evenPow_le m hm
  refine ⟨C, hC, fun n g ↦ ?_⟩
  let W := orderedWienerIntegral n
  let B := Finsupp.linearCombination ℝ fun f : OrderedSlabProduct n ↦
    (⟨f.tensor, f.tensor_mem_orderedWienerTests⟩ : OrderedWienerTests n)
  let P := {Y : Lp ℝ 2 whiteNoiseLaw | Integrable (fun ω ↦ Y ω ^ (2*m)) whiteNoiseLaw ∧
    (∫ ω, Y ω ^ (2*m) ∂whiteNoiseLaw) ≤ (C ^ n * ‖Y‖ ^ 2) ^ m}
  have hClosed : IsClosed (W ⁻¹' P) :=
    (isClosed_evenPow_le_L2 whiteNoiseLaw m (pow_nonneg (zero_le_one.trans hC) n)).preimage W.continuous
  have hDense : DenseRange B := denseRange_orderedSlab_linearCombination n
  have hMember : g ∈ W ⁻¹' P := by
    refine hDense.induction_on g hClosed ?_
    intro X
    have hB : W (B X) = ∑ j ∈ X.support, X j • j.integral := by
      simp only [B, W, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        orderedWienerIntegral_tensor]
    obtain ⟨l,N,K,hK,a,k,hk,f,hGrid⟩ := exists_elementaryWienerL2_common_grid X.support id (⇑X)
    let _ : Fintype K := hK
    simp only [id_eq] at hGrid
    obtain ⟨d,F,hF,I,T,c,E,hcard,hAE⟩ := exists_ae_eq_squareFree_common_grid
      (measurableSet_dyadicSlab l N) (pairwiseDisjoint_dyadicSlab l N) a k hk f
    let G (ω : NoiseTests → ℝ) := ∑ i ∈ T, c i * ∏ j ∈ E i, whiteNoiseIntegral (F j) ω
    have hFG (p : ℕ) : (fun ω ↦ W (B X) ω ^ p) =ᵐ[whiteNoiseLaw] fun ω ↦ G ω ^ p := by
      rw [hB, hGrid]
      exact hAE.mono fun ω hω ↦ congrArg (· ^ p) hω
    obtain ⟨hInt,hEst⟩ := hGaussian T d n F hF E c (fun j hj _ ↦ hcard j hj)
    change Integrable (fun ω ↦ W (B X) ω ^ (2*m)) whiteNoiseLaw ∧
      (∫ ω, W (B X) ω ^ (2*m) ∂whiteNoiseLaw) ≤ (C ^ n * ‖W (B X)‖ ^ 2) ^ m
    refine ⟨hInt.congr (hFG _).symm, ?_⟩
    rw [norm_sq_L2_eq_integral_sq, integral_congr_ae (hFG 2), integral_congr_ae (hFG (2*m))]
    exact hEst
  change Integrable (fun ω ↦ W g ω ^ (2*m)) whiteNoiseLaw ∧
    (∫ ω, W g ω ^ (2*m) ∂whiteNoiseLaw) ≤ (C ^ n * ‖W g‖ ^ 2) ^ m at hMember
  rwa [W.norm_map] at hMember

private theorem integral_evenPow_eq_lpNorm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : m ≠ 0) {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ) :
    (∫ x, F x ^ (2*m) ∂μ) = lpNorm F ((2*m : ℕ) : ℝ≥0∞) μ ^ (2*m) := by
  have h₂m : 2*m ≠ 0 := Nat.mul_ne_zero (by decide) hm
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast h₂m) (ENNReal.natCast_ne_top (2*m)) hF]
  have hAbs (x : ℝ) : ‖x‖ ^ (2*m) = x ^ (2*m) := by
    rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
  simp_rw [ENNReal.toReal_natCast, Real.rpow_natCast, hAbs]
  have hnonneg : 0 ≤ ∫ x, F x ^ (2*m) ∂μ := integral_nonneg fun x ↦ by rw [pow_mul]; positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, inv_mul_cancel₀ (by exact_mod_cast h₂m), Real.rpow_one]

/-- An ordered Wiener integral lifts to an even-exponent Lp space with a
norm bound depending geometrically on the Wiener order. -/
theorem exists_lp_orderedWienerIntegral_le (m : ℕ) (hm : m ≠ 0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n : ℕ) (g : OrderedWienerTests n),
      ∃ X : Lp ℝ ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw,
        ⇑X =ᵐ[whiteNoiseLaw] ⇑(orderedWienerIntegral n g) ∧ ‖X‖ ≤ D ^ n * ‖g‖ := by
  obtain ⟨C,hC,hMom⟩ := exists_integrable_and_integral_orderedWiener_evenPow_le m hm
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have h₂m : 2*m ≠ 0 := Nat.mul_ne_zero (by decide) hm
  refine ⟨√C, (Real.one_le_sqrt).mpr hC, fun n g ↦ ?_⟩
  let F := ⇑(orderedWienerIntegral n g)
  have hM : AEStronglyMeasurable F whiteNoiseLaw := Lp.aestronglyMeasurable _
  obtain ⟨hI,hE⟩ := hMom n g
  have hF : MemLp F ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw := by
    apply (integrable_norm_rpow_iff hM (by exact_mod_cast h₂m) (ENNReal.natCast_ne_top (2*m))).mp
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, pow_mul _ 2 _, sq_abs] using hI
  refine ⟨hF.toLp F,hF.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  change lpNorm F ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw ≤ _
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) h₂m).mp
  rw [← integral_evenPow_eq_lpNorm_pow hm hM, pow_mul, mul_pow, ← pow_mul, Nat.mul_comm n,
    pow_mul, Real.sq_sqrt hC₀]
  exact hE

/-- A summable weighted envelope of the ordered coefficients controls the Lp
norm of the infinite chaos sum itself. -/
theorem exists_lp_tsum_orderedWienerIntegral_le (m : ℕ) (hm : m ≠ 0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (g : ∀ n, OrderedWienerTests n) (A : ℕ → ℝ),
      Summable A → (∀ n, D ^ n * ‖g n‖ ≤ A n) →
      ∃ X : Lp ℝ ((2*m : ℕ) : ℝ≥0∞) whiteNoiseLaw,
        ⇑X =ᵐ[whiteNoiseLaw] ⇑(∑' n, orderedWienerIntegral n (g n)) ∧ ‖X‖ ≤ ∑' n, A n := by
  obtain ⟨D,hD,hW⟩ := exists_lp_orderedWienerIntegral_le m hm
  refine ⟨D, hD, fun g A hA hBound ↦ ?_⟩
  choose F hF hFNorm using fun n ↦ hW n (g n)
  have hp : (1 : ℝ≥0∞) ≤ ((2*m : ℕ) : ℝ≥0∞) := by
    have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    exact_mod_cast (by omega : 1 ≤ 2*m)
  let _ : Fact (1 ≤ ((2*m : ℕ) : ℝ≥0∞)) := ⟨hp⟩
  have hSFNorm : Summable (fun n ↦ ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hFNorm n).trans (hBound n)) hA
  have hSF : Summable F := hSFNorm.of_norm
  let G (n : ℕ) := orderedWienerIntegral n (g n)
  have hSG : Summable G := hA.of_norm_bounded fun n ↦ by
    rw [(orderedWienerIntegral n).norm_map]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hD)).trans (hBound n)
  have hFL := tendstoInMeasure_of_tendsto_Lp hSF.hasSum.tendsto_sum_nat
  have hGL := tendstoInMeasure_of_tendsto_Lp hSG.hasSum.tendsto_sum_nat
  have hEq (n : ℕ) : (⇑(∑ j ∈ Finset.range n, F j) : (NoiseTests → ℝ) → ℝ) =ᵐ[whiteNoiseLaw]
      ⇑(∑ j ∈ Finset.range n, G j) := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) F,
      Lp.coeFn_fun_finsetSum (Finset.range n) G, ae_all_iff.mpr hF] with ω h₁ h₂ he
    rw [h₁, h₂]
    exact Finset.sum_congr rfl fun j _ ↦ he j
  refine ⟨∑' n, F n,tendstoInMeasure_ae_unique (hFL.congr_left hEq) hGL,?_⟩
  exact (norm_tsum_le_tsum_norm hSFNorm).trans (hSFNorm.tsum_le_tsum
    (fun n ↦ (hFNorm n).trans (hBound n)) hA)

end HalfSpaceKPZ
