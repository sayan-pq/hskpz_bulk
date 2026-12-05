module

public import HalfSpaceKPZ.Polymer.AiryFeatureLipschitz
public import HalfSpaceKPZ.Polymer.AiryRankedLowerTail
import HalfSpaceKPZ.Polymer.AiryNegativeDiagonalBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # Airy determinants for disjoint close pairs and short intervals -/

noncomputable section
public section

open Filter Finset Matrix MeasureTheory Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem det_gram_update_sub_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) {p q : ι} (hpq : p ≠ q) :
    (Matrix.gram ℝ (Function.update v p (v p-v q))).det = (Matrix.gram ℝ v).det := by
  let G := Matrix.gram ℝ v
  let R := G.updateRow p (G p + (-1:ℝ) • G q)
  let D := R.updateCol p (R.col p + (-1:ℝ) • R.col q)
  have hR : R.det = G.det := det_updateRow_add_smul_self G hpq _
  have hD : D.det = R.det := det_updateCol_add_smul_self R hpq _
  suffices h : Matrix.gram ℝ (Function.update v p (v p-v q)) = D by
    rw [h,hD,hR]
  ext a b
  by_cases ha : a = p
  · subst a
    by_cases hb : b = p
    · subst b
      simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,
        Function.update,Pi.add_apply]
      rw [← real_inner_self_eq_norm_sq (v p-v q),inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      ring
    · simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,
        Function.update,Pi.add_apply,hb,inner_sub_left]
      ring
  · by_cases hb : b = p
    · subst b
      simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,
        Function.update,Pi.add_apply,ha,inner_sub_right]
      ring
    · simp [D,R,G,Matrix.gram_apply,Matrix.col,Matrix.updateRow_apply,Function.update,ha,hb]

/-- Subtracting a second vector before applying Gram's determinant bound
retains the squared separation of the two selected vectors. -/
theorem det_realGram_le_sq_sub_mul_prod_sq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) {p q : Fin n} (hpq : p ≠ q) :
    (Matrix.gram ℝ v).det ≤ ‖v p-v q‖^2 * ∏ a ∈ univ \ {p}, ‖v a‖^2 := by
  let w := Function.update v p (v p-v q)
  rw [← det_gram_update_sub_self v hpq]
  refine (det_realGram_le_prod_sq_norm w).trans_eq ?_
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ p)]
  simp only [w,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2)]

/-- Subtract one vector in each disjoint pair before applying the Gram
determinant bound. Each pair contributes its own squared separation. -/
theorem det_realGram_le_prod_pair_differences {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι ⊕ ι → E) :
    (Matrix.gram ℝ v).det ≤
      (∏ i, ‖v (.inl i)-v (.inr i)‖^2)*(∏ i, ‖v (.inr i)‖^2) := by
  classical
  let w (s : Finset ι) : ι ⊕ ι → E :=
    Sum.elim (fun i ↦ if i ∈ s then v (.inl i)-v (.inr i) else v (.inl i)) (fun i ↦ v (.inr i))
  have hDet (s : Finset ι) : (Matrix.gram ℝ (w s)).det = (Matrix.gram ℝ v).det := by
    induction s using Finset.induction_on with
    | empty =>
      have h : w ∅ = v := by funext j; cases j <;> simp [w]
      rw [h]
    | @insert i s hi ih =>
      have h : w (insert i s) = Function.update (w s) (Sum.inl i) (w s (.inl i)-w s (.inr i)) := by
        funext j
        cases j with
        | inl j =>
          by_cases hji : j = i
          · subst j
            simp [w,hi]
          · simp [w,hji,Function.update_of_ne]
        | inr j => simp [w,Function.update_of_ne]
      rw [h,det_gram_update_sub_self _ (by simp),ih]
  rw [← hDet univ]
  let e := (Fintype.equivFin (ι ⊕ ι)).symm
  have he : Matrix.gram ℝ (w univ ∘ e) = (Matrix.gram ℝ (w univ)).submatrix e e := rfl
  have hBound := det_realGram_le_prod_sq_norm (w univ ∘ e)
  rw [he,Matrix.det_submatrix_equiv_self] at hBound
  refine hBound.trans_eq ?_
  change (∏ j, ‖w univ (e j)‖^2) = _
  rw [e.prod_comp (fun j ↦ ‖w univ j‖^2),Fintype.prod_sum_type (fun j ↦ ‖w univ j‖^2)]
  simp [w]

/-- The coefficient of the disjoint-pair bound grows quadratically in
the depth below the Airy edge, as needed for DV Corollary 5.6. -/
theorem exists_airyKernelDet_pairwise_depth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 1, ∀ (n : ℕ) (x : Fin n ⊕ Fin n → ℝ),
      (∀ i, -a ≤ x i) →
      ‖(Matrix.of fun i j ↦ airyKernel (x i) (x j)).det‖ ≤
        (C*a^2)^n * ∏ i, |x (.inl i)-x (.inr i)|^2 := by
  obtain ⟨_,b,_,hb,hK⟩ := exists_airyKernel_negative_diagonal_bounds
  obtain ⟨D,hD,hDeriv⟩ := exists_norm_deriv_airyAi_le_exp
  let B := b+airyDiagonalBound (-1)
  let A := b+(D*exp 1)^2
  have hB : 0 < B := by unfold B airyDiagonalBound; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(A+D^2)*B,by positivity,?_⟩
  intro a ha n x hx
  have hsqrt : 1 ≤ sqrt a := by simpa using Real.sqrt_le_sqrt ha
  have hScale : 1 ≤ a*sqrt a := by nlinarith only [ha,hsqrt,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hsqrt)]
  have hFeature (z : ℝ) (hz : -a ≤ z) : ‖airyFeature z‖^2 ≤ B*sqrt a := by
    by_cases h : z ≤ -1
    · rw [← real_inner_self_eq_norm_sq,← airyKernel_eq_inner,← neg_neg z]
      have hbB : b ≤ B := le_add_of_nonneg_right (by unfold airyDiagonalBound; positivity)
      exact (hK (-z) (by linarith)).2.trans (mul_le_mul hbB
        (Real.sqrt_le_sqrt (by linarith : -z ≤ a)) (Real.sqrt_nonneg _) hB.le)
    · apply (norm_airyFeature_sq_le z).trans
      have hDiag : airyDiagonalBound z ≤ airyDiagonalBound (-1) := by
        unfold airyDiagonalBound
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by linarith [lt_of_not_ge h])) (sq_nonneg _)) (by norm_num)
      exact hDiag.trans ((by unfold B; linarith only [hb] : airyDiagonalBound (-1) ≤ B).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt hB.le))
  have hDLocal (z : ℝ) (hz : -a ≤ z) : ‖deriv airyAi z‖ ≤ sqrt (A*sqrt a) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
      Real.norm_eq_abs,sq_abs]
    by_cases h : z ≤ -1
    · have h₁ := (hK (-z) (by linarith)).2
      rw [neg_neg,airyKernel_diag_eq_deriv] at h₁
      have h₂ : (deriv airyAi z)^2 ≤ b*sqrt (-z) :=
        le_trans (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show z ≤ 0 by linarith) (sq_nonneg (airyAi z))]) h₁
      exact h₂.trans (mul_le_mul (by unfold A; nlinarith only [sq_nonneg (D*exp 1)])
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) hA.le)
    · have hExp : exp (-z) ≤ exp 1 := exp_le_exp.mpr (by linarith [lt_of_not_ge h])
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) ((hDeriv z).trans
        (mul_le_mul_of_nonneg_left hExp hD)) 2
      rw [Real.norm_eq_abs,sq_abs] at h₁
      exact h₁.trans ((show (D*exp 1)^2 ≤ A by unfold A; linarith only [hb]).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt hA.le))
  have hDifference (z w : ℝ) (hz : -a ≤ z) (hw : -a ≤ w) :
      ‖airyFeature z-airyFeature w‖^2 ≤ (A+D^2)*(a*sqrt a)*|z-w|^2 := by
    let f (u : ℝ) := (airyAi (z+u)-airyAi (w+u))^2
    have hNorm : ‖airyFeature z-airyFeature w‖^2 = ∫ u in Ioi (0:ℝ), f u := by
      rw [norm_sq_L2_eq_integral_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (airyFeature z) (airyFeature w),coeFn_airyFeature z,coeFn_airyFeature w]
        with u hu hz' hw'
      simpa only [Pi.sub_apply,hz',hw',f] using congrArg (· ^ 2) hu
    have hPoint (u : ℝ) (hu : 0 ≤ u) : f u ≤ A*sqrt a*|z-w|^2 := by
      have h := (convex_Ici (-a)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hasDerivAt_airyAi t).differentiableAt)
        (fun t ht ↦ hDLocal t ht) (show w+u ∈ Ici (-a) from by change -a ≤ w+u; linarith)
        (show z+u ∈ Ici (-a) from by change -a ≤ z+u; linarith)
      rw [add_sub_add_right_eq_sub,Real.norm_eq_abs (z-w)] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at hsq
    let g (u : ℝ) := (D*|z-w|)^2*exp (2*a)*exp (-2*u)
    have ig : IntegrableOn g (Ioi (0:ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
    have hTail (u : ℝ) : f u ≤ g u := by
      have h := (convex_Ici (u-a)).norm_image_sub_le_of_norm_deriv_le (C := D*exp (a-u))
        (fun t _ ↦ (hasDerivAt_airyAi t).differentiableAt)
        (fun t ht ↦ (hDeriv t).trans (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by change u-a ≤ t at ht; linarith)) hD))
        (show w+u ∈ Ici (u-a) from by change u-a ≤ w+u; linarith)
        (show z+u ∈ Ici (u-a) from by change u-a ≤ z+u; linarith)
      rw [add_sub_add_right_eq_sub,Real.norm_eq_abs (z-w)] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [Real.norm_eq_abs,sq_abs] at hsq
      refine hsq.trans_eq ?_
      calc
        _ = (D*|z-w|)^2*(exp (a-u))^2 := by ring
        _ = g u := by rw [← exp_natCast_mul,show ((2:ℕ):ℝ)*(a-u) = 2*a+(-2*u) by push_cast; ring,exp_add]; ring
    have iF : IntegrableOn f (Ioi (0:ℝ)) := by
      have hc : Continuous f := ((continuous_airyAi.comp (continuous_const.add continuous_id)).sub
        (continuous_airyAi.comp (continuous_const.add continuous_id))).pow 2
      apply ig.mono' hc.measurable.aestronglyMeasurable
      exact Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hTail u
    have i₁ := iF.mono_set (show Ioc 0 a ⊆ Ioi 0 from fun _ h ↦ h.1)
    have i₂ := iF.mono_set (Ioi_subset_Ioi (show 0 ≤ a by linarith))
    have h1 := setIntegral_mono_on i₁ (integrableOn_const (isCompact_Icc.measure_ne_top :
      volume (Icc (0:ℝ) a) ≠ ⊤) |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun u hu ↦ hPoint u hu.1.le)
    have h2 := setIntegral_mono_on i₂ (ig.mono_set (Ioi_subset_Ioi (show 0 ≤ a by linarith)))
      measurableSet_Ioi (fun u _ ↦ hTail u)
    rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le (by linarith),
      sub_zero,smul_eq_mul] at h1
    have hInt : ∫ u in Ioi a, g u = (D*|z-w|)^2/2 := by
      unfold g
      rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
      rw [show (-2:ℝ)*a = -(2*a) by ring,show -exp (-(2*a))/(-2) = exp (-(2*a))/2 by ring]
      calc
        _ = (D*|z-w|)^2*(exp (2*a)*exp (-(2*a)))/2 := by ring
        _ = _ := by rw [← exp_add,add_neg_cancel,exp_zero,mul_one]
    have hUnion : Ioc (0:ℝ) a ∪ Ioi a = Ioi (0:ℝ) :=
      Ioc_union_Ioi_eq_Ioi (show 0 ≤ a by linarith)
    rw [hNorm,← hUnion,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i₁ i₂]
    rw [hInt] at h2
    have hRem : (D*|z-w|)^2/2 ≤ D^2*(a*sqrt a)*|z-w|^2 := by
      rw [mul_pow]
      nlinarith only [sq_nonneg D,sq_nonneg |z-w|,
        mul_nonneg (sq_nonneg D) (sq_nonneg |z-w|),
        mul_nonneg (sub_nonneg.mpr hScale) (mul_nonneg (sq_nonneg D) (sq_nonneg |z-w|))]
    nlinarith only [h1,h2,hRem]
  let v := airyFeature ∘ x
  have he : Matrix.of (fun i j ↦ airyKernel (x i) (x j)) = Matrix.gram ℝ v := by
    ext i j
    exact airyKernel_eq_inner (x i) (x j)
  rw [he,Real.norm_of_nonneg (Matrix.posSemidef_gram ℝ v).det_nonneg]
  refine (det_realGram_le_prod_pair_differences v).trans ?_
  calc
    _ ≤ (∏ i, (A+D^2)*(a*sqrt a)*|x (.inl i)-x (.inr i)|^2)*(∏ _ : Fin n, B*sqrt a) :=
      mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ hDifference _ _ (hx _) (hx _)))
        (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ hFeature _ (hx _)))
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const,card_univ,Fintype.card_fin]
      rw [mul_right_comm,← mul_pow]
      congr 2
      rw [show (A+D^2)*(a*sqrt a)*(B*sqrt a) = (A+D^2)*B*(a*(sqrt a)^2) by ring,
        Real.sq_sqrt (by linarith : 0 ≤ a)]
      ring

/-- Integrating one squared separation over each close pair contributes
a cubic power of its separation threshold. The integration domain keeps
the first point of each pair in the prescribed interval. -/
theorem exists_airyKernelDet_pair_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 1, ∀ ℓ δ : ℝ, 0 ≤ ℓ → 0 ≤ δ → ∀ n : ℕ,
      let P : Set (ℝ × ℝ) := {q | q.1 ∈ Ioc (-a) (-a+ℓ) ∧ -a ≤ q.2 ∧ |q.1-q.2| ≤ δ}
      let μ := (volume : Measure ℝ).prod volume
      ∫⁻ z : Fin n → ℝ × ℝ,
          ENNReal.ofReal ‖(Matrix.of fun i j ↦
            airyKernel (Sum.elim (fun r ↦ (z r).1) (fun r ↦ (z r).2) i)
              (Sum.elim (fun r ↦ (z r).1) (fun r ↦ (z r).2) j)).det‖
        ∂(Measure.pi fun _ ↦ μ.restrict P) ≤ ENNReal.ofReal ((C*a^2*ℓ*δ^3)^n) := by
  obtain ⟨C,hC,hDet⟩ := exists_airyKernelDet_pairwise_depth_bound
  refine ⟨2*C,by positivity,?_⟩
  intro a ha ℓ δ hℓ hδ n
  let I := Ioc (-a) (-a+ℓ)
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ I ∧ -a ≤ q.2 ∧ |q.1-q.2| ≤ δ}
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have mAbs : Measurable (fun q : ℝ × ℝ ↦ |q.1-q.2|) :=
    ((continuous_fst.sub continuous_snd).abs).measurable
  have mP : MeasurableSet P := (measurable_fst (measurableSet_Ioc (a := -a) (b := -a+ℓ))).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le mAbs measurable_const))
  have hVol : μ P ≤ ENNReal.ofReal (ℓ*(2*δ)) := by
    rw [Measure.prod_apply mP]
    calc
      _ ≤ ∫⁻ x : ℝ, I.indicator (fun _ ↦ ENNReal.ofReal (2*δ)) x ∂volume := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ I
        · rw [indicator_of_mem hx]
          have hSub : Prod.mk x ⁻¹' P ⊆ Icc (x-δ) (x+δ) := by
            intro y hy
            have hg : |x-y| ≤ δ := hy.2.2
            exact ⟨by linarith [(abs_le.mp hg).2],by linarith [(abs_le.mp hg).1]⟩
          exact (measure_mono hSub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
        · rw [indicator_of_notMem hx]
          change volume (Prod.mk x ⁻¹' P) ≤ 0
          rw [show Prod.mk x ⁻¹' P = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦ hx h.1,measure_empty]
      _ = _ := by
        rw [lintegral_indicator_const measurableSet_Ioc,show volume I = ENNReal.ofReal ℓ by
          unfold I; rw [Real.volume_Ioc]; congr 1; ring,
          mul_comm,← ENNReal.ofReal_mul hℓ]
  have : IsFiniteMeasure (μ.restrict P) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVol.trans_lt ENNReal.ofReal_lt_top⟩
  let ν := Measure.pi fun _ : Fin n ↦ μ.restrict P
  let G := (C*a^2*δ^2)^n
  let V (z : Fin n → ℝ × ℝ) := Sum.elim (fun r ↦ (z r).1) (fun r ↦ (z r).2)
  have hBound : ∀ᵐ z ∂ν, ‖(Matrix.of fun i j ↦ airyKernel (V z i) (V z j)).det‖ ≤ G := by
    have hP : ∀ᵐ z ∂ν, ∀ i, z i ∈ P :=
      ae_all_iff.mpr fun i ↦ (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_restrict_mem mP)
    filter_upwards [hP] with z hz
    have hDepth (i : Fin n ⊕ Fin n) : -a ≤ V z i := by
      rcases i with i | i
      · exact (hz i).1.1.le
      · exact (hz i).2.1
    refine (hDet a ha n (V z) hDepth).trans ?_
    rw [show G = (C*a^2)^n*(δ^2)^n by simp only [G,mul_pow]]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← show (∏ _ : Fin n, δ^2) = (δ^2)^n by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦
      pow_le_pow_left₀ (abs_nonneg _) (hz i).2.2 _
  change (∫⁻ z, ENNReal.ofReal ‖(Matrix.of fun i j ↦ airyKernel (V z i) (V z j)).det‖ ∂ν) ≤ _
  calc
    _ ≤ ∫⁻ _ : Fin n → ℝ × ℝ, ENNReal.ofReal G ∂ν :=
      lintegral_mono_ae (hBound.mono fun _ hz ↦ ENNReal.ofReal_le_ofReal hz)
    _ ≤ ENNReal.ofReal G * (ENNReal.ofReal (ℓ*(2*δ)))^n := by
      rw [lintegral_const,Measure.pi_univ]
      simp only [Measure.restrict_apply_univ,Finset.prod_const,card_univ,Fintype.card_fin]
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by unfold G; positivity)]
      congr 1
      dsimp only [G]
      rw [← mul_pow]
      congr 1
      ring

/-- A short interval forces a squared spatial separation in every Airy
kernel determinant having two or more arguments in that interval. -/
theorem exists_airyKernelDet_short_interval_bound (L : ℝ) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (n : ℕ) (a b : ℝ), L ≤ a → a ≤ b → ∀ x : Fin (n+2) → ℝ,
      (∀ i, x i ∈ Ioc a b) →
      ‖(Matrix.of fun i j ↦ airyKernel (x i) (x j)).det‖ ≤ C*(b-a)^2*B^(n+1) := by
  obtain ⟨C,hC,hLip⟩ := exists_norm_airyFeature_sub_le L
  let B := airyDiagonalBound L
  have hB : 0 ≤ B := by unfold B airyDiagonalBound; positivity
  refine ⟨C^2,B,sq_nonneg _,hB,?_⟩
  intro n a b hLa hab x hx
  let v := airyFeature ∘ x
  have hG : Matrix.of (fun i j ↦ airyKernel (x i) (x j)) = Matrix.gram ℝ v := by
    ext i j
    exact airyKernel_eq_inner (x i) (x j)
  rw [hG,Real.norm_of_nonneg (Matrix.posSemidef_gram ℝ v).det_nonneg]
  have hD := det_realGram_le_sq_sub_mul_prod_sq_norm v (p := 0) (q := 1) (by simp)
  have hLx (j : Fin (n+2)) : L ≤ x j := hLa.trans (hx j).1.le
  have hDiff : ‖v 0-v 1‖^2 ≤ C^2*(b-a)^2 := by
    have ha : |x 0-x 1| ≤ b-a := abs_le.mpr ⟨by linarith [(hx 0).1,(hx 1).2],
      by linarith [(hx 1).1,(hx 0).2]⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hLip _ _ (hLx 0) (hLx 1)).trans
      (mul_le_mul_of_nonneg_left ha hC)) _
  have hElem (j : Fin (n+2)) : ‖v j‖^2 ≤ B := by
    apply (norm_airyFeature_sq_le _).trans
    unfold B airyDiagonalBound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hLx j]))
      (sq_nonneg _)) (by norm_num)
  have hProd : (∏ j ∈ univ \ {0}, ‖v j‖^2) ≤ B^(n+1) := by
    calc
      _ ≤ ∏ _j ∈ (univ \ {0} : Finset (Fin (n+2))), B :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun j _ ↦ hElem j)
      _ = _ := by rw [Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  exact hD.trans (mul_le_mul hDiff hProd (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity))

/-- Fredholm coefficients at order two or higher have two additional
powers of interval length from the Airy determinant's diagonal zero. -/
theorem exists_fredholmTerm_airy_short_interval_bound (L : ℝ) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (n : ℕ) (a b : ℝ), L ≤ a → a ≤ b →
      ‖fredholmTerm (volume.restrict (Ioc a b)) airyKernel (n+2)‖ ≤
        C*B^(n+1)*(b-a)^(n+4)/((n+2).factorial:ℝ) := by
  obtain ⟨C,B,hC,hB,hD⟩ := exists_airyKernelDet_short_interval_bound L
  refine ⟨C,B,hC,hB,fun n a b hLa hab ↦ ?_⟩
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ρ : Measure (Fin (n+2) → ℝ) := Measure.pi (fun _ ↦ μ)
  let D (x : Fin (n+2) → ℝ) := (Matrix.of fun i j ↦ airyKernel (x i) (x j)).det
  let G := C*(b-a)^2*B^(n+1)
  have mD : Measurable D := measurable_fredholmKernelDet measurable_airyKernel _
  have hG : ∀ᵐ x ∂ρ, ‖D x‖ ≤ G := by
    have hI : ∀ᵐ x ∂ρ, ∀ i, x i ∈ Ioc a b := ae_all_iff.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_restrict_mem measurableSet_Ioc)
    exact hI.mono fun x hx ↦ hD n a b hLa hab x hx
  have iG : Integrable (fun _ ↦ G) ρ := integrable_const _
  have iD : Integrable D ρ := iG.mono' mD.aestronglyMeasurable hG
  have hBound := (norm_integral_le_integral_norm D (μ := ρ)).trans (integral_mono_ae iD.norm iG hG)
  have hvol : ρ.real univ = (b-a)^(n+2) := by
    unfold Measure.real ρ
    rw [Measure.pi_univ]
    simp only [prod_const,card_univ,Fintype.card_fin,μ,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [integral_const,hvol] at hBound
  change ‖((-1:ℝ)^(n+2)/((n+2).factorial:ℝ))*(∫ x, D x ∂ρ)‖ ≤ _
  rw [norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_of_nonneg (by positivity :
    0 ≤ ((n+2).factorial:ℝ))]
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
  dsimp only [G,smul_eq_mul]
  rw [show n+4 = (n+2)+2 by omega,pow_add]
  ring

end HalfSpaceKPZ.Polymer
