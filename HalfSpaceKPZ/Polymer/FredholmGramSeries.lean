module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Absolute convergence of Fredholm series for Gram kernels -/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Nat Topology

namespace HalfSpaceKPZ.Polymer

private theorem finset_rpow_prod_nonneg {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (p : ℝ) : (∏ i ∈ s, u i)^p = ∏ i ∈ s, (u i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_rpow (hu i)
      (Finset.prod_nonneg fun j _ ↦ hu j),ih]

private theorem det_realGram_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) : (Matrix.gram ℝ v).det ≤ 1 := by
  by_cases h₀ : n = 0
  · subst n
    simp
  let A := Matrix.gram ℝ v
  let hA : A.PosSemidef := Matrix.posSemidef_gram ℝ v
  let eigenvalue := hA.isHermitian.eigenvalues
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h₀
  have hEigen i : 0 ≤ eigenvalue i := hA.eigenvalues_nonneg i
  have htrace : (∑ i, eigenvalue i) ≤ (n : ℝ) := by
    have he := hA.isHermitian.trace_eq_sum_eigenvalues
    change A.trace = ∑ i, eigenvalue i at he
    calc
      _ = A.trace := he.symm
      _ = ∑ i, ⟪v i,v i⟫_ℝ := rfl
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [real_inner_self_eq_norm_sq]
        nlinarith [mul_nonneg (norm_nonneg (v i)) (sub_nonneg.mpr (hv i))]
      _ = _ := by simp
  have hsum : ∑ _i : Fin n, (1/(n : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ 1/(n:ℝ)) eigenvalue (fun _ _ ↦ div_nonneg zero_le_one hn.le) hsum (fun i _ ↦ hEigen i)
  have hbound : (∏ i, eigenvalue i)^(1/(n:ℝ)) ≤ 1 := by
    rw [finset_rpow_prod_nonneg _ _ hEigen]
    refine hgm.trans ?_
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left htrace (div_nonneg zero_le_one hn.le)
    simpa only [one_div,inv_mul_cancel₀ hn.ne'] using h
  have hp : (∏ i, eigenvalue i) ≤ 1 :=
    (rpow_le_rpow_iff (Finset.prod_nonneg fun i _ ↦ hEigen i) zero_le_one (div_pos one_pos hn)).mp
      (by simpa only [one_rpow] using hbound)
  have hdet := hA.isHermitian.det_eq_prod_eigenvalues
  change A.det = ∏ i, eigenvalue i at hdet
  exact hdet.trans_le hp

/-- Hadamard's inequality for a real Gram matrix, with no linear independence
assumption on the vectors. -/
theorem det_realGram_le_prod_sq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) : (Matrix.gram ℝ v).det ≤ ∏ i, ‖v i‖^2 := by
  let w (i : Fin n) := ‖v i‖⁻¹ • v i
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ ‖v i‖)
  have hv (i : Fin n) : ‖v i‖ • w i = v i := by
    by_cases h : ‖v i‖ = 0
    · rw [h,zero_smul,norm_eq_zero.mp h]
    · simp only [w,smul_smul,mul_inv_cancel₀ h,one_smul]
  have hw i : ‖w i‖ ≤ 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖v i‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have he : Matrix.gram ℝ v = D * Matrix.gram ℝ w * D := by
    ext i j
    change (Matrix.gram ℝ v) i j = (Matrix.diagonal (fun k ↦ ‖v k‖) * Matrix.gram ℝ w * Matrix.diagonal (fun k ↦ ‖v k‖)) i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.gram_apply,Matrix.gram_apply]
    calc
      _ = ⟪‖v i‖ • w i,‖v j‖ • w j⟫_ℝ := by rw [hv,hv]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]; ring
  have hD : D.det = ∏ i, ‖v i‖ := Matrix.det_diagonal
  rw [he,Matrix.det_mul,Matrix.det_mul,hD]
  calc
    _ ≤ (∏ i, ‖v i‖)*1*(∏ i, ‖v i‖) := by
      gcongr
      exact det_realGram_le_one w hw
    _ = _ := by simp only [mul_one,pow_two,Finset.prod_mul_distrib]

/-- The coefficient of order `n` of the Fredholm series of `I-K`. -/
@[expose] noncomputable def fredholmTerm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (n : ℕ) : ℝ :=
  ((-1:ℝ)^n/(n !))*∫ x : Fin n → X, (Matrix.of fun i j ↦ K (x i) (x j)).det ∂(Measure.pi fun _ ↦ μ)

/-- The Fredholm series on the region carrying the measure `μ`. -/
@[expose] noncomputable def gramFredholmDet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) : ℝ := ∑' n, fredholmTerm μ K n

theorem fredholmTerm_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℝ) :
    fredholmTerm μ K 0 = 1 := by
  simp [fredholmTerm,Matrix.det_isEmpty,integral_const,Measure.real,Measure.pi_empty_univ]

private theorem measurable_gramDet {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : X → E) (mK : Measurable (fun q : X × X ↦ ⟪v q.1,v q.2⟫_ℝ))
    (n : ℕ) : Measurable (fun x : Fin n → X ↦ (Matrix.gram ℝ (v ∘ x)).det) := by
  have hDet : Continuous (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) := by
    apply Continuous.matrix_det
    exact continuous_id
  change Measurable ((fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) ∘
    (fun x : Fin n → X ↦ fun i j : Fin n ↦ ⟪v (x i),v (x j)⟫_ℝ))
  apply hDet.measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable ((fun q : X × X ↦ ⟪v q.1,v q.2⟫_ℝ) ∘ fun x : Fin n → X ↦ (x i,x j))
  exact mK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- The absolute Fredholm coefficient is bounded by the corresponding
coefficient of the exponential series for the integrated diagonal bound. -/
theorem norm_fredholmTerm_le_of_gram {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) [SigmaFinite μ] (v : X → E)
    (mK : Measurable (fun q : X × X ↦ ⟪v q.1,v q.2⟫_ℝ))
    {g : X → ℝ} (hi : Integrable g μ) (hg : ∀ x, ‖v x‖^2 ≤ g x) (n : ℕ) :
    ‖fredholmTerm μ (fun x y ↦ ⟪v x,v y⟫_ℝ) n‖ ≤ (∫ x, g x ∂μ)^n/(n !) := by
  let ρ : Measure (Fin n → X) := Measure.pi fun _ ↦ μ
  let A (x : Fin n → X) := (Matrix.gram ℝ (v ∘ x)).det
  let B (x : Fin n → X) := ∏ i, g (x i)
  have hA (x : Fin n → X) : 0 ≤ A x := (Matrix.posSemidef_gram ℝ (v ∘ x)).det_nonneg
  have hB (x : Fin n → X) : A x ≤ B x := (det_realGram_le_prod_sq_norm (v ∘ x)).trans
    (Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ hg (x i)))
  have mA : Measurable A := measurable_gramDet v mK n
  have hiB : Integrable B ρ := Integrable.fintype_prod fun _ ↦ hi
  have hiA : Integrable A ρ := hiB.mono' mA.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hA x)]; exact hB x)
  have hb := integral_mono hiA hiB hB
  have hBint : (∫ x, B x ∂ρ) = (∫ x, g x ∂μ)^n := by
    simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) g
  rw [hBint] at hb
  change ‖((-1:ℝ)^n/(n !))*∫ x, A x ∂ρ‖ ≤ _
  rw [norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_of_nonneg (by positivity : 0 ≤ (n ! : ℝ)),
    Real.norm_of_nonneg (integral_nonneg hA),one_div,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hb (by positivity)

/-- An integrable diagonal bound gives absolute convergence of the
Fredholm series for a measurable real Gram kernel. -/
theorem summable_norm_fredholmTerm_of_gram {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) [SigmaFinite μ] (v : X → E)
    (mK : Measurable (fun q : X × X ↦ ⟪v q.1,v q.2⟫_ℝ))
    {g : X → ℝ} (hi : Integrable g μ) (hg : ∀ x, ‖v x‖^2 ≤ g x) :
    Summable (fun n ↦ ‖fredholmTerm μ (fun x y ↦ ⟪v x,v y⟫_ℝ) n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_fredholmTerm_le_of_gram μ v mK hi hg)
    (Real.summable_pow_div_factorial _)

/-- Pointwise convergence of Gram kernels with a common integrable diagonal
bound gives convergence of their Fredholm determinants. -/
theorem tendsto_gramFredholmDet_of_gram_kernels {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure X) [SigmaFinite μ] {u : ι → X → E} {K : X → X → ℝ}
    (mu : ∀ᶠ a in l, Measurable (fun q : X × X ↦ ⟪u a q.1,u a q.2⟫_ℝ))
    (hu : ∀ x y, Tendsto (fun a ↦ ⟪u a x,u a y⟫_ℝ) l (𝓝 (K x y))) {g : X → ℝ}
    (hi : Integrable g μ) (hg : ∀ᶠ a in l, ∀ x, ‖u a x‖^2 ≤ g x) :
    Tendsto (fun a ↦ gramFredholmDet μ (fun x y ↦ ⟪u a x,u a y⟫_ℝ)) l
      (𝓝 (gramFredholmDet μ K)) := by
  unfold gramFredholmDet
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (∫ x, g x ∂μ)) ?_ ?_
  · intro k
    let ρ : Measure (Fin k → X) := Measure.pi fun _ ↦ μ
    let B (x : Fin k → X) := ∏ i, g (x i)
    change Tendsto (fun a ↦ ((-1 : ℝ)^k / (k !)) *
        ∫ x, (Matrix.gram ℝ (u a ∘ x)).det ∂ρ) l
      (𝓝 (((-1 : ℝ)^k / (k !)) * ∫ x, (Matrix.of fun i j ↦ K (x i) (x j)).det ∂ρ))
    apply Tendsto.const_mul
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact mu.mono fun a ha ↦ (measurable_gramDet (u a) ha k).aestronglyMeasurable
    · exact hg.mono fun a ha ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Matrix.posSemidef_gram ℝ (u a ∘ x)).det_nonneg]
        exact (det_realGram_le_prod_sq_norm _).trans
          (Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ ha (x i)))
    · exact Integrable.fintype_prod fun _ ↦ hi
    · apply ae_of_all
      intro x
      have hd : Continuous (fun M : Fin k → Fin k → ℝ ↦ (Matrix.of M).det) := continuous_id.matrix_det
      apply hd.continuousAt.tendsto.comp
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      exact hu (x i) (x j)
  · filter_upwards [mu,hg] with a hma hga k
    exact norm_fredholmTerm_le_of_gram μ (u a) hma hi hga k

/-- For a small integrated diagonal, the determinant is close to one.
The bound uses the geometric majorant of the positive-order terms. -/
theorem norm_gramFredholmDet_sub_one_le_of_gram {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X) [SigmaFinite μ] (v : X → E)
    (mK : Measurable (fun q : X × X ↦ ⟪v q.1,v q.2⟫_ℝ))
    {g : X → ℝ} (hi : Integrable g μ) (hg : ∀ x, ‖v x‖^2 ≤ g x)
    (htrace : (∫ x, g x ∂μ) < 1) :
    ‖gramFredholmDet μ (fun x y ↦ ⟪v x,v y⟫_ℝ)-1‖ ≤ (∫ x, g x ∂μ)/(1-∫ x, g x ∂μ) := by
  let M := ∫ x, g x ∂μ
  let f (n : ℕ) := fredholmTerm μ (fun x y ↦ ⟪v x,v y⟫_ℝ) n
  have hM : 0 ≤ M := integral_nonneg fun x ↦ (sq_nonneg _).trans (hg x)
  have hs : Summable (fun n ↦ ‖f n‖) := summable_norm_fredholmTerm_of_gram μ v mK hi hg
  have hs' : Summable (fun n ↦ ‖f (n+1)‖) := hs.comp_injective Nat.succ_injective
  have hMp : Summable (fun n : ℕ ↦ M^n) := summable_geometric_of_lt_one hM htrace
  change ‖(∑' n, f n)-1‖ ≤ M/(1-M)
  rw [hs.of_norm.tsum_eq_zero_add,show f 0 = 1 from fredholmTerm_zero _ _,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  calc
    _ ≤ ∑' n : ℕ, M^n*M := by
      apply hs'.tsum_le_tsum (fun n ↦ ?_) (hMp.mul_right M)
      rw [← pow_succ]
      exact (norm_fredholmTerm_le_of_gram μ v mK hi hg (n+1)).trans
        (div_le_self (pow_nonneg hM _) (by exact_mod_cast Nat.factorial_pos (n+1)))
    _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one hM htrace,div_eq_mul_inv,mul_comm]

/-- The Fredholm determinant of a real Gram kernel depends continuously on
the common lower cutoff when its diagonal has an integrable bound on every
upper half-line. -/
theorem continuous_gramFredholmDet_restrict_Ioi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℝ → E)
    (mK : Measurable (fun q : ℝ × ℝ ↦ ⟪v q.1,v q.2⟫_ℝ))
    {g : ℝ → ℝ} (hi : ∀ s, IntegrableOn g (Ioi s)) (hg : ∀ x, ‖v x‖^2 ≤ g x) :
    Continuous (fun s : ℝ ↦ gramFredholmDet (volume.restrict (Ioi s)) (fun x y ↦ ⟪v x,v y⟫_ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro s
  let μ : Measure ℝ := volume.restrict (Ioi (s-1))
  let M := ∫ x, g x ∂μ
  have hs : ∀ᶠ t in 𝓝 s, s-1 < t := Ioi_mem_nhds (by linarith)
  have h₀ : ∀ x, 0 ≤ g x := fun x ↦ (sq_nonneg _).trans (hg x)
  change Tendsto (fun t ↦ ∑' n, fredholmTerm (volume.restrict (Ioi t)) (fun x y ↦ ⟪v x,v y⟫_ℝ) n)
    (𝓝 s) (𝓝 (∑' n, fredholmTerm (volume.restrict (Ioi s)) (fun x y ↦ ⟪v x,v y⟫_ℝ) n))
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial M) ?_ ?_
  · intro n
    let ρ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ μ
    let A (x : Fin n → ℝ) := (Matrix.gram ℝ (v ∘ x)).det
    let R (t : ℝ) : Set (Fin n → ℝ) := univ.pi fun _ ↦ Ioi t
    let B (x : Fin n → ℝ) := ∏ i, g (x i)
    have hR (t : ℝ) : MeasurableSet (R t) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hA (x : Fin n → ℝ) : 0 ≤ A x := (Matrix.posSemidef_gram ℝ (v ∘ x)).det_nonneg
    have hB (x : Fin n → ℝ) : A x ≤ B x := (det_realGram_le_prod_sq_norm (v ∘ x)).trans
      (Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ hg (x i)))
    have hRep (t : ℝ) (ht : s-1 ≤ t) :
        (∫ x, (R t).indicator A x ∂ρ) = ∫ x, A x ∂(Measure.pi fun _ ↦ volume.restrict (Ioi t)) := by
      rw [integral_indicator (hR t)]
      rw [show ρ.restrict (R t) = Measure.pi (fun _ : Fin n ↦ volume.restrict (Ioi t)) by
        unfold ρ R
        rw [Measure.restrict_pi_pi]
        simp only [μ,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht)]]
    have hLim : Tendsto (fun t ↦ ∫ x, (R t).indicator A x ∂ρ) (𝓝 s)
        (𝓝 (∫ x, (R s).indicator A x ∂ρ)) := by
      apply tendsto_integral_filter_of_dominated_convergence B
      · exact Eventually.of_forall fun t ↦ ((measurable_gramDet v mK n).indicator (hR t)).aestronglyMeasurable
      · exact Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ R t
          · rw [indicator_of_mem hx,Real.norm_of_nonneg (hA x)]
            exact hB x
          · rw [indicator_of_notMem hx,norm_zero]
            exact Finset.prod_nonneg fun i _ ↦ h₀ (x i)
      · exact Integrable.fintype_prod fun _ ↦ hi (s-1)
      · filter_upwards [ae_all_iff.mpr fun i ↦ Measure.ae_eval_ne (fun _ : Fin n ↦ μ) i s] with x hx
        have ht : ∀ᶠ t in 𝓝 s, ∀ i, (t < x i ↔ s < x i) := by
          apply Filter.eventually_all.mpr
          intro i
          rcases lt_or_gt_of_ne (hx i) with h | h
          · have hh : ∀ᶠ t in 𝓝 s, x i < t := Ioi_mem_nhds h
            exact hh.mono fun _ ht ↦ iff_of_false (not_lt_of_ge ht.le) (not_lt_of_ge h.le)
          · have hh : ∀ᶠ t in 𝓝 s, t < x i := Iio_mem_nhds h
            exact hh.mono fun _ ht ↦ iff_of_true ht h
        apply tendsto_const_nhds.congr'
        filter_upwards [ht] with t ht
        have he : x ∈ R t ↔ x ∈ R s := by simpa [R,Set.mem_pi,mem_Ioi] using forall_congr' ht
        by_cases h : x ∈ R t
        · rw [indicator_of_mem h,indicator_of_mem (he.mp h)]
        · rw [indicator_of_notMem h,indicator_of_notMem (mt he.mpr h)]
    rw [hRep s (by linarith)] at hLim
    apply (hLim.congr' ?_).const_mul (((-1:ℝ)^n)/(n !))
    exact hs.mono fun t ht ↦ hRep t ht.le
  · filter_upwards [hs] with t ht n
    refine (norm_fredholmTerm_le_of_gram (volume.restrict (Ioi t)) v mK (hi t) hg n).trans ?_
    have hM : (∫ x in Ioi t, g x) ≤ M := setIntegral_mono_set (hi (s-1))
      (Eventually.of_forall h₀) (Eventually.of_forall fun _ hx ↦ Ioi_subset_Ioi ht.le hx)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg h₀) hM _) (by positivity)

end HalfSpaceKPZ.Polymer
