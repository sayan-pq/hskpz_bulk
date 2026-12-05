module

public import HalfSpaceKPZ.Polymer.WhittakerGammaCauchy
public import HalfSpaceKPZ.Polymer.WhittakerSpectralTranslation

/-! # The regulated physical-space Whittaker Gram integral -/

public section

open Filter Finset MeasureTheory Real Set
open scoped ComplexConjugate Topology

namespace HalfSpaceKPZ.Polymer

/-- The positive Bump–Stade weight used to regularize the Gram integral. -/
@[expose] noncomputable def grskWhittakerGramWeight {n : ℕ} (ε : ℝ) (d : GRSKAnchorDiag (n+1)) : ℝ :=
  exp (-ε*(1/exp (d 0)+∑ i, d i))

theorem continuous_grskWhittakerGramWeight {n : ℕ} (ε : ℝ) :
    Continuous (grskWhittakerGramWeight (n := n) ε) := by
  unfold grskWhittakerGramWeight
  apply continuous_exp.comp
  apply continuous_const.mul
  exact (continuous_const.div (continuous_exp.comp (continuous_apply 0)) (fun _ ↦ exp_ne_zero _)).add
    (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))

/-- For `0 ≤ ε ≤ 1` the regularized norm is dominated by the sum of the
unregularized and fixed-weight norms. -/
theorem grskWhittakerGramWeight_le_one_add {n : ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (d : GRSKAnchorDiag (n+1)) : grskWhittakerGramWeight ε d ≤ 1+grskWhittakerGramWeight 1 d := by
  let p := 1/exp (d 0)+∑ i, d i
  rcases le_total 0 p with hp | hp
  · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε₀) hp)).trans
      (le_add_of_nonneg_right (exp_nonneg _))
  · have h : -ε*p ≤ -(1:ℝ)*p := mul_le_mul_of_nonpos_right (neg_le_neg hε₁) hp
    exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_left zero_le_one)

/-- The weight tends to one in the physical coordinates. -/
theorem tendsto_grskWhittakerGramWeight {n : ℕ} (d : GRSKAnchorDiag (n+1)) :
    Tendsto (fun ε : ℝ ↦ grskWhittakerGramWeight ε d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h : Continuous (fun ε : ℝ ↦ grskWhittakerGramWeight ε d) := by
    unfold grskWhittakerGramWeight
    fun_prop
  have h₀ : Tendsto (fun ε : ℝ ↦ grskWhittakerGramWeight ε d) (𝓝 0)
      (𝓝 (grskWhittakerGramWeight 0 d)) := h.continuousAt.tendsto
  simpa only [grskWhittakerGramWeight,neg_zero,zero_mul,exp_zero] using
    h₀.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

/-- A finite limit of regularized positive masses is the unregularized
integral. Fatou first proves integrability and the fixed regularizer then
dominates the removal of the weight. -/
theorem integral_eq_of_tendsto_grskWhittakerGramWeight {n : ℕ}
    {f : GRSKAnchorDiag (n+1) → ℝ} (mf : Measurable f) (hf : ∀ d, 0 ≤ f d)
    (hInt : ∀ ε : ℝ, 0 < ε → Integrable (fun d ↦ grskWhittakerGramWeight ε d*f d)) {M : ℝ}
    (hM : Tendsto (fun ε : ℝ ↦ ∫ d, grskWhittakerGramWeight ε d*f d)
      (𝓝[>] (0:ℝ)) (𝓝 M)) :
    Integrable f ∧ (∫ d, f d) = M := by
  let l := 𝓝[>] (0:ℝ)
  let g (ε : ℝ) (d : GRSKAnchorDiag (n+1)) := grskWhittakerGramWeight ε d*f d
  have mg (ε : ℝ) : Measurable (g ε) := (continuous_grskWhittakerGramWeight ε).measurable.mul mf
  have hg (ε : ℝ) (d : GRSKAnchorDiag (n+1)) : 0 ≤ g ε d := mul_nonneg (exp_nonneg _) (hf d)
  have hT (d : GRSKAnchorDiag (n+1)) : Tendsto (fun ε ↦ g ε d) l (𝓝 (f d)) := by
    simpa only [g,one_mul] using (tendsto_grskWhittakerGramWeight d).mul_const (f d)
  have he (d : GRSKAnchorDiag (n+1)) :
      liminf (fun ε ↦ ENNReal.ofReal (g ε d)) l = ENNReal.ofReal (f d) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hT d)).liminf_eq
  have hE : Tendsto (fun ε ↦ ∫⁻ d, ENNReal.ofReal (g ε d)) l (𝓝 (ENNReal.ofReal M)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hM
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ofReal_integral_eq_lintegral_ofReal (hInt ε hε) (ae_of_all _ (hg ε))
  have hF : Integrable f := by
    refine ⟨mf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hf _),← he]
    exact (lintegral_liminf_le (fun ε ↦ (mg ε).ennreal_ofReal)).trans_lt
      (hE.liminf_eq ▸ ENNReal.ofReal_lt_top)
  refine ⟨hF,tendsto_nhds_unique ?_ hM⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun d ↦ f d+g 1 d)
    (Eventually.of_forall fun ε ↦ (mg ε).aestronglyMeasurable) ?_
    (hF.add (hInt 1 one_pos)) (ae_of_all _ hT)
  have hε₁ : ∀ᶠ ε : ℝ in l, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin,hε₁] with ε hε hε'
  apply ae_of_all
  intro d
  rw [Real.norm_of_nonneg (hg ε d)]
  exact (mul_le_mul_of_nonneg_right (grskWhittakerGramWeight_le_one_add hε.le hε'.le d) (hf d)).trans_eq
    (by unfold g; ring)

/-- Bump–Stade identifies the exact regulated physical Gram kernel with
the shifted Gamma product. -/
theorem integral_grskWhittakerGramWeight_mul {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : Fin (n+1) → ℝ) :
    let z := (((n+1:ℕ):ℂ)*(ε:ℂ)) + (∑ i : Fin (n+1), (y i-x i:ℝ):ℂ)*Complex.I
    (∫ d : GRSKAnchorDiag (n+1), (grskWhittakerGramWeight ε d:ℂ)*
      grskComplexWhittakerIntegral (fun j ↦ (y j:ℂ)*Complex.I) d *
        conj (grskComplexWhittakerIntegral (fun j ↦ (x j:ℂ)*Complex.I) d)) =
      Complex.exp (-z*(log ε:ℂ))*∏ i, ∏ j, Complex.Gamma (whittakerGramDifference ε (x j) (y i)) := by
  intro z
  let A (i : Fin (n+1)) := (y i:ℂ)*Complex.I
  let B (j : Fin (n+1)) := -(x j:ℂ)*Complex.I
  have hZ (i j : Fin (n+1)) : A i+(B j+(ε:ℂ)) = whittakerGramDifference ε (x j) (y i) := by
    unfold A B whittakerGramDifference
    push_cast
    ring
  have hP (i j : Fin (n+1)) : 0 < (A i+(B j+(ε:ℂ))).re := by
    rw [hZ]
    simpa [whittakerGramDifference,Complex.add_re,Complex.mul_re] using hε
  have h := integral_grskComplexWhittaker_mul_northwest_laplace A (fun j ↦ B j+(ε:ℂ)) hP hε
  have hSum : (∑ i, A i)+(∑ j, (B j+(ε:ℂ))) = z := by
    simp only [A,B,z,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← sum_mul,sum_neg_distrib,Complex.ofReal_sub,sum_sub_distrib]
    ring
  simp only [hSum,Fintype.prod_prod_type,hZ] at h
  rw [show -z*(log ε:ℂ) = -(log ε:ℂ)*z by ring,← h]
  apply integral_congr_ae
  apply ae_of_all
  intro d
  dsimp only
  have hConj : conj (grskComplexWhittakerIntegral (fun j ↦ (x j:ℂ)*Complex.I) d) =
      grskComplexWhittakerIntegral B d := by
    rw [conj_grskComplexWhittakerIntegral]
    simp only [B,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]
  rw [hConj,grskComplexWhittakerIntegral_shift,grskWhittakerGramWeight]
  push_cast
  rw [show (-(ε:ℂ))*(1/Complex.exp (d 0) + ∑ i, (d i:ℂ)) =
    -(ε:ℂ)/Complex.exp (d 0) + -(ε:ℂ)*∑ i, (d i:ℂ) by ring,Complex.exp_add]
  ring

end HalfSpaceKPZ.Polymer
