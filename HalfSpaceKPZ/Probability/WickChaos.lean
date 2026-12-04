module

public import HalfSpaceKPZ.Probability.WickAverages
public import HalfSpaceKPZ.Probability.OrderedWiener
public import HalfSpaceKPZ.Probability.WienerSymmetry
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Fin.Tuple.Sort

/-! # Ordered chaos coefficients of Gaussian exponentials -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ

/-- The white-noise Wick exponential as a square-integrable random variable. -/
def whiteNoiseWickExpL2 (f : NoiseTests) : Lp ℝ 2 whiteNoiseLaw :=
  let h : MemLp (whiteNoiseWickExp f) 2 whiteNoiseLaw :=
    (memLp_two_iff_integrable_sq (measurable_whiteNoiseWickExp f).aestronglyMeasurable).2
      (by simpa only [pow_two] using integrable_whiteNoiseWickExp_mul f f)
  h.toLp (whiteNoiseWickExp f)

theorem coeFn_whiteNoiseWickExpL2 (f : NoiseTests) :
    ⇑(whiteNoiseWickExpL2 f) =ᵐ[whiteNoiseLaw] whiteNoiseWickExp f := by
  unfold whiteNoiseWickExpL2
  exact MemLp.coeFn_toLp _

theorem norm_sq_whiteNoiseWickExpL2 (f : NoiseTests) :
    ‖whiteNoiseWickExpL2 f‖ ^ 2 = Real.exp (‖f‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq,
    ← integral_whiteNoiseWickExp_mul f f]
  apply integral_congr_ae
  filter_upwards [coeFn_whiteNoiseWickExpL2 f] with ω hω
  rw [Real.inner_apply, hω]

/-- Inner products of Wick exponentials are given by the deterministic
overlap of their white-noise tests. -/
theorem inner_whiteNoiseWickExpL2 (f g : NoiseTests) :
    ⟪whiteNoiseWickExpL2 f, whiteNoiseWickExpL2 g⟫_ℝ = Real.exp ⟪f,g⟫_ℝ := by
  rw [L2.inner_def, ← integral_whiteNoiseWickExp_mul f g]
  apply integral_congr_ae
  filter_upwards [coeFn_whiteNoiseWickExpL2 f,coeFn_whiteNoiseWickExpL2 g] with ω hf hg
  rw [Real.inner_apply, hf, hg]

/-- A convergent deterministic test gives a convergent Wick exponential in
the noise Hilbert space. -/
theorem continuous_whiteNoiseWickExpL2 : Continuous whiteNoiseWickExpL2 := by
  rw [continuous_iff_continuousAt]
  intro f
  have h (g : NoiseTests) : dist (whiteNoiseWickExpL2 g) (whiteNoiseWickExpL2 f) ^ 2 =
      Real.exp (‖g‖^2) - 2*Real.exp ⟪g,f⟫_ℝ + Real.exp (‖f‖^2) := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sq_whiteNoiseWickExpL2, norm_sq_whiteNoiseWickExpL2,
      inner_whiteNoiseWickExpL2]
  let D (g : NoiseTests) := Real.exp (‖g‖^2) - 2*Real.exp ⟪g,f⟫_ℝ + Real.exp (‖f‖^2)
  have hD : Continuous D := by
    dsimp only [D]
    fun_prop
  have hEq (g : NoiseTests) : D g = dist (whiteNoiseWickExpL2 g) (whiteNoiseWickExpL2 f) ^ 2 := (h g).symm
  have hzero : D f = 0 := by rw [hEq, dist_self]; norm_num
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Filter.Tendsto (fun g ↦ √(D g)) (nhds f) (nhds 0) := by
    have h' := (Real.continuous_sqrt.comp hD).continuousAt (x := f)
    change Filter.Tendsto (fun g ↦ √(D g)) (nhds f) (nhds (√(D f))) at h'
    rwa [hzero, Real.sqrt_zero] at h'
  convert hlim using 1
  funext g
  rw [hEq, Real.sqrt_sq dist_nonneg]

private def unrestrictedWickTensor (f : NoiseTests) (n : ℕ) : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) :=
  slabTensor (S := fun _ : Fin n ↦ univ) fun _ ↦ ⟨f, by simp⟩

/-- The tensor power of one test restricted to the ordered simplex. -/
def orderedWickTest (f : NoiseTests) (n : ℕ) : OrderedWienerTests n := by
  let S := orderedSimplex n
  let h := (Lp.memLp (unrestrictedWickTensor f n)).indicator (measurableSet_orderedSimplex n).nullMeasurableSet
  refine ⟨h.toLp (S.indicator (⇑(unrestrictedWickTensor f n))), (mem_supportedL2_iff volume).mpr ?_⟩
  apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
  filter_upwards [h.coeFn_toLp] with z hz hnot
  exact hz.trans (indicator_of_notMem hnot _)

theorem coeFn_orderedWickTest (f : NoiseTests) (n : ℕ) :
    ⇑(orderedWickTest f n).val =ᵐ[volume]
      (orderedSimplex n).indicator (fun z ↦ ∏ j, f (z j)) := by
  have h := (Lp.memLp (unrestrictedWickTensor f n)).indicator (measurableSet_orderedSimplex n).nullMeasurableSet
  refine h.coeFn_toLp.trans ?_
  filter_upwards [coeFn_slabTensor (S := fun _ : Fin n ↦ univ) (fun _ ↦ ⟨f, by simp⟩)] with z hz
  by_cases hm : z ∈ orderedSimplex n
  · simp only [indicator_of_mem hm]
    exact hz
  · simp only [indicator_of_notMem hm]

/-- The order-n Wick coefficient is homogeneous of degree n in its test. -/
theorem orderedWickTest_smul (c : ℝ) (f : NoiseTests) (n : ℕ) :
    orderedWickTest (c • f) n = c^n • orderedWickTest f n := by
  apply Subtype.ext
  apply Lp.ext
  have h := Measure.ae_eq_pi (μ := fun _ : Fin n ↦ (volume : Measure (ℝ × ℝ)))
    (fun _ ↦ Lp.coeFn_smul c f)
  filter_upwards [coeFn_orderedWickTest (c • f) n,coeFn_orderedWickTest f n,
    Lp.coeFn_smul (c^n) (orderedWickTest f n).val,h] with z hz hg hs hh
  change (orderedWickTest (c • f) n).val z = (c^n • (orderedWickTest f n).val) z
  rw [hz, hs, Pi.smul_apply, smul_eq_mul, hg]
  by_cases hZ : z ∈ orderedSimplex n
  · simp only [indicator_of_mem hZ]
    calc
      _ = ∏ j, c * f (z j) := Finset.prod_congr rfl fun j _ ↦ congrFun hh j
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [indicator_of_notMem hZ, mul_zero]

private theorem inner_orderedWickTest_eq_full_inner (f : NoiseTests) (n : ℕ)
    (g : OrderedWienerTests n) :
    ⟪(orderedWickTest f n).val,g.val⟫_ℝ = ⟪unrestrictedWickTensor f n,g.val⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hg := (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mp
    ((mem_supportedL2_iff volume).mp g.property)
  filter_upwards [coeFn_orderedWickTest f n, hg,
    coeFn_slabTensor (S := fun _ : Fin n ↦ univ) (fun _ ↦ ⟨f, by simp⟩)] with z hF hG hU
  by_cases hz : z ∈ orderedSimplex n
  · rw [Real.inner_apply, Real.inner_apply, hF, indicator_of_mem hz]
    exact congrArg (fun x : ℝ ↦ x * g.val z) hU.symm
  · rw [show g.val z = 0 from hG hz, inner_zero_right, inner_zero_right]

/-- The coefficient of the Wick exponential at each Wiener order is exactly
its tensor power restricted to distinct, increasing insertion times. -/
theorem inner_whiteNoiseWickExpL2_orderedWienerIntegral (f : NoiseTests) (n : ℕ)
    (g : OrderedWienerTests n) :
    ⟪whiteNoiseWickExpL2 f, orderedWienerIntegral n g⟫_ℝ = ⟪(orderedWickTest f n).val,g.val⟫_ℝ := by
  let L := (innerSL ℝ (whiteNoiseWickExpL2 f)).comp (orderedWienerIntegral n).toContinuousLinearMap
  let R := (innerSL ℝ (orderedWickTest f n).val).comp (OrderedWienerTests n).subtypeL
  have hLR : L = R := by
    apply orderedWienerTests_continuousLinearMap_ext
    intro G
    let G' : OrderedWienerTests n := ⟨G.tensor, G.tensor_mem_orderedWienerTests⟩
    change ⟪whiteNoiseWickExpL2 f, orderedWienerIntegral n G'⟫_ℝ =
      ⟪(orderedWickTest f n).val,G'.val⟫_ℝ
    rw [orderedWienerIntegral_tensor, inner_orderedWickTest_eq_full_inner]
    change ⟪whiteNoiseWickExpL2 f,G.integral⟫_ℝ = ⟪unrestrictedWickTensor f n,G.tensor⟫_ℝ
    rw [unrestrictedWickTensor, OrderedSlabProduct.tensor, inner_slabTensor, L2.inner_def]
    have hInter (i j : Fin n) (hij : i ≠ j) :
        ⟪(G.2 i).val,(G.2 j).val⟫_ℝ = 0 :=
      inner_eq_zero_of_disjoint_support (G.1.pairwiseDisjoint_slabs hij) _ _
    rw [← integral_whiteNoiseWickExp_mul_prod_orthogonal f (fun j ↦ (G.2 j).val) hInter]
    apply integral_congr_ae
    filter_upwards [coeFn_whiteNoiseWickExpL2 f,
      coeFn_elementaryWienerL2 G.2 G.1.pairwiseDisjoint_slabs,
      ae_all_iff.mpr (fun j ↦ coeFn_whiteNoiseIntegral (G.2 j).val)] with ω hf hG hg
    rw [Real.inner_apply, hf, show G.integral ω = _ from hG, elementaryWiener]
    exact congrArg (fun a : ℝ ↦ whiteNoiseWickExp f ω * a)
      (Finset.prod_congr rfl fun j _ ↦ (hg j).symm)
  exact DFunLike.congr_fun hLR g

/-- Almost every finite tuple of space-time points has distinct times. -/
theorem ae_injective_timeCoordinates (n : ℕ) :
    ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, Function.Injective (fun i ↦ (z i).2) := by
  cases n with
  | zero => exact ae_of_all _ fun _ i ↦ Fin.elim0 i
  | succ n =>
    have h (i j : Fin (n+1)) : ∀ᵐ z : Fin (n+1) → ℝ × ℝ ∂volume,
        i ≠ j → (z i).2 ≠ (z j).2 := by
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h ↦ (h hij).elim
      · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ × ℝ) i
        have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ × ℝ) i
        have hMeas : MeasurableSet {p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) | p.1.2 ≠ (p.2 k).2} :=
          (measurableSet_eq_fun measurable_fst.snd ((measurable_pi_apply k).comp measurable_snd).snd).compl
        have hP : ∀ᵐ p ∂(volume.prod volume : Measure ((ℝ × ℝ) × (Fin n → ℝ × ℝ))),
            p.1.2 ≠ (p.2 k).2 := by
          apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
          refine ae_of_all _ fun w ↦ ?_
          have hn : ∀ᵐ t : ℝ ∂volume, w.2 ≠ t := by simp [ae_iff, eq_comm, measure_singleton]
          exact ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).comp
            (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure (ℝ × ℝ))) k)).ae hn
        filter_upwards [he.quasiMeasurePreserving.ae hP] with z hz _
        change (z i).2 ≠ (z (i.succAbove k)).2 at hz
        rwa [hk] at hz
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (h i)] with z hz i j he
    exact not_not.mp (fun hij ↦ hz i j hij he)

private theorem orderedPermutation_unique {n : ℕ} {τ : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : StrictMono (τ ∘ σ)) : σ = Tuple.sort τ := by
  have hτ : Function.Injective τ := by
    intro i j hij
    obtain ⟨u,rfl⟩ := σ.surjective i
    obtain ⟨v,rfl⟩ := σ.surjective j
    exact congrArg σ (h.injective hij)
  have hEq := Tuple.comp_sort_eq_comp_iff_monotone.mpr h.monotone
  exact Equiv.ext fun i ↦ hτ (congrFun hEq i)

private theorem integral_orderedSimplex_prod_sq (f : NoiseTests) (n : ℕ) :
    (∫ z in orderedSimplex n, ∏ i, f (z i) ^ 2) = (‖f‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  classical
  let P (z : Fin n → ℝ × ℝ) := ∏ i, f (z i) ^ 2
  let A (σ : Equiv.Perm (Fin n)) := permuteOrderedPoints id σ ⁻¹' orderedSimplex n
  have hM : Measurable P :=
    Finset.univ.measurable_fun_prod fun i _ ↦ ((Lp.stronglyMeasurable f).measurable.comp
      (measurable_pi_apply i)).pow_const 2
  have hI : Integrable P volume := Integrable.fintype_prod fun _ : Fin n ↦ (Lp.memLp f).integrable_sq
  have hMeas (σ : Equiv.Perm (Fin n)) : MeasurableSet (A σ) :=
    (measurableSet_orderedSimplex n).preimage
      (measurePreserving_permuteOrderedPoints (MeasurePreserving.id volume) σ).measurable
  have hd : Pairwise (fun σ τ ↦ Disjoint (A σ) (A τ)) := by
    intro σ τ hne
    apply Set.disjoint_left.mpr
    intro z hzσ hzτ
    change StrictMono ((fun i : Fin n ↦ (z i).2) ∘ σ) at hzσ
    change StrictMono ((fun i : Fin n ↦ (z i).2) ∘ τ) at hzτ
    exact hne ((orderedPermutation_unique hzσ).trans (orderedPermutation_unique hzτ).symm)
  have hCover : (⋃ σ, A σ) =ᵐ[volume] (univ : Set (Fin n → ℝ × ℝ)) := by
    filter_upwards [ae_injective_timeCoordinates n] with z hz
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
    let t (i : Fin n) := (z i).2
    refine mem_iUnion.mpr ⟨Tuple.sort t, ?_⟩
    change StrictMono (t ∘ Tuple.sort t)
    intro i j hij
    exact lt_of_le_of_ne (Tuple.monotone_sort t hij.le)
      ((hz.comp (Tuple.sort t).injective).ne hij.ne)
  have hInv (σ : Equiv.Perm (Fin n)) :
      (∫ z in A σ, P z) = ∫ z in orderedSimplex n, P z := by
    let Q := (orderedSimplex n).indicator P
    have he := measurePreserving_permuteOrderedPoints (MeasurePreserving.id (volume : Measure (ℝ × ℝ))) σ
    rw [← integral_indicator (hMeas σ), ← integral_indicator (measurableSet_orderedSimplex n)]
    have hP (z : Fin n → ℝ × ℝ) : P (permuteOrderedPoints id σ z) = P z := by
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    have hQ : (A σ).indicator P = Q ∘ permuteOrderedPoints id σ := by
      funext z
      by_cases hz : z ∈ A σ
      · rw [indicator_of_mem hz]
        exact (indicator_of_mem (show permuteOrderedPoints id σ z ∈ orderedSimplex n from hz) _).trans
          (hP z) |>.symm
      · rw [indicator_of_notMem hz]
        exact (indicator_of_notMem (show permuteOrderedPoints id σ z ∉ orderedSimplex n from hz) _).symm
    rw [hQ]
    have h := integral_map (μ := (volume : Measure (Fin n → ℝ × ℝ))) he.measurable.aemeasurable
      (hM.indicator (measurableSet_orderedSimplex n)).aestronglyMeasurable
    rw [he.map_eq] at h
    exact h.symm
  have hAll : (∫ z, P z) = (n.factorial : ℝ) * ∫ z in orderedSimplex n, P z := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hCover,
      integral_iUnion hMeas hd hI.integrableOn]
    simp_rw [hInv]
    simp [tsum_fintype, Fintype.card_perm, nsmul_eq_mul]
  have hTot : (∫ z, P z) = (‖f‖ ^ 2) ^ n := by
    change (∫ z : Fin n → ℝ × ℝ, ∏ i, f (z i)^2) = _
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n ↦ fun w ↦ f w ^ 2)]
    have h₀ : (∫ w, f w ^ 2) = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Real.inner_apply, pow_two]
    simp only [h₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (eq_div_iff (by exact_mod_cast (Nat.factorial_ne_zero n))).mpr
    ((mul_comm _ _).trans (hAll.symm.trans hTot))

/-- The ordered simplex has one factorial share of the tensor square mass. -/
theorem norm_sq_orderedWickTest (f : NoiseTests) (n : ℕ) :
    ‖orderedWickTest f n‖ ^ 2 = (‖f‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  change ‖(orderedWickTest f n).val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_orderedSimplex_prod_sq,
    ← integral_indicator (measurableSet_orderedSimplex n)]
  apply integral_congr_ae
  filter_upwards [coeFn_orderedWickTest f n] with z hz
  rw [Real.inner_apply, hz, ← pow_two]
  by_cases hs : z ∈ orderedSimplex n
  · simp only [indicator_of_mem hs, ← Finset.prod_pow]
  · simp only [indicator_of_notMem hs, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The Wiener expansion of the Wick exponential converges in the noise
Hilbert space, with exactly one ordered tensor power at each order. -/
theorem hasSum_orderedWienerIntegral_orderedWickTest (f : NoiseTests) :
    HasSum (fun n ↦ orderedWienerIntegral n (orderedWickTest f n)) (whiteNoiseWickExpL2 f) := by
  have h₂ : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hS : HasSum (fun n ↦ ‖orderedWickTest f n‖ ^ 2) (Real.exp (‖f‖ ^ 2)) := by
    simp_rw [norm_sq_orderedWickTest]
    rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (‖f‖ ^ 2)]
    exact (Real.summable_pow_div_factorial (‖f‖ ^ 2)).hasSum
  have hpow : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hLp : Memℓp (E := fun n ↦ ↥(OrderedWienerTests n)) (orderedWickTest f) 2 := by
    rw [memℓp_gen_iff h₂, hpow]
    simp_rw [Real.rpow_two]
    exact hS.summable
  let F : lp (fun n ↦ ↥(OrderedWienerTests n)) 2 := ⟨orderedWickTest f, hLp⟩
  have hO : OrthogonalFamily ℝ (fun n ↦ ↥(OrderedWienerTests n)) (fun n ↦ orderedWienerIntegral n) :=
    fun _ _ hne _ _ ↦ inner_orderedWienerIntegral_eq_zero hne _ _
  let Z := hO.linearIsometry F
  have hZ : HasSum (fun n ↦ orderedWienerIntegral n (orderedWickTest f n)) Z :=
    hO.hasSum_linearIsometry F
  have hNorm : ‖Z‖ ^ 2 = Real.exp (‖f‖ ^ 2) := by
    rw [show ‖Z‖ = ‖F‖ from hO.linearIsometry.norm_map F]
    have h := lp.hasSum_norm h₂ F
    have hN : HasSum (fun n ↦ ‖orderedWickTest f n‖ ^ 2) (‖F‖ ^ 2) := by
      simpa only [hpow, Real.rpow_two] using h
    exact hN.unique hS
  have hInner : ⟪whiteNoiseWickExpL2 f, Z⟫_ℝ = Real.exp (‖f‖ ^ 2) := by
    have h := hZ.mapL (innerSL ℝ (whiteNoiseWickExpL2 f))
    change HasSum (fun n ↦ ⟪whiteNoiseWickExpL2 f, orderedWienerIntegral n (orderedWickTest f n)⟫_ℝ) _ at h
    simp_rw [inner_whiteNoiseWickExpL2_orderedWienerIntegral, real_inner_self_eq_norm_sq] at h
    exact h.unique hS
  have hdist : ‖whiteNoiseWickExpL2 f - Z‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_sq_whiteNoiseWickExpL2, hNorm, hInner]
    ring
  have hEq : whiteNoiseWickExpL2 f = Z :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))
  rw [hEq]
  exact hZ

end HalfSpaceKPZ
