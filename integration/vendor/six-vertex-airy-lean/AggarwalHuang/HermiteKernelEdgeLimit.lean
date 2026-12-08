import AggarwalHuang.HermiteEdgeMeshTail
import AggarwalHuang.ExtendedHermiteKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The extended Hermite kernel converges to the extended Airy kernel

The two branches are the spectral mesh on either side of degree
(n). The Mehler diagonal controls the discarded tails.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Airy SixVertexJams.Dyson
open scoped Topology

noncomputable section

private theorem integrableOn_airySpectralIntegrand (forward : Bool) (d x y : ℝ)
    (hd : (if forward then 0 < d else d ≤ 0)) :
    IntegrableOn (airySpectralIntegrand forward d x y) (Ici 0) := by
  let b := if forward then d/4 else 1
  have hb : 0 < b := by cases forward <;> simp_all [b]
  obtain ⟨C,hC,hBound⟩ := exists_ai_exp_bound hb
  let r := if forward then (-(d-2*b)) else d-2*b
  have hr : r < 0 := by
    cases forward
    · simp only [r,b,Bool.false_eq_true,if_false] at hd ⊢
      linarith only [hd]
    · simp only [r,b,if_true] at hd ⊢
      linarith only [hd]
  have hI : IntegrableOn (fun z : ℝ => Real.exp (r*z)) (Ici 0) := by
    rw [IntegrableOn,← restrict_Ioi_eq_restrict_Ici]
    exact integrableOn_exp_mul_Ioi hr 0
  have hDom := hI.const_mul (C^2*Real.exp (-b*(x+y)))
  apply hDom.mono' (by
    unfold airySpectralIntegrand spectralMeshSigned
    refine Measurable.aestronglyMeasurable ?_
    split <;> exact ((Real.continuous_exp.measurable.comp (by fun_prop)).mul
      (measurable_ai.comp (by fun_prop))).mul (measurable_ai.comp (by fun_prop)))
  filter_upwards with z
  rw [airySpectralIntegrand,Real.norm_eq_abs,abs_mul,abs_mul,Real.abs_exp]
  let u := spectralMeshSigned forward z
  change Real.exp (d*u)*|ai (x+u)| *|ai (y+u)| ≤ _
  calc
    _ ≤ Real.exp (d*u)*(C*Real.exp (-b*(x+u)))*(C*Real.exp (-b*(y+u))) := by
      gcongr <;> apply hBound
    _ = C^2*Real.exp (-b*(x+y))*Real.exp (r*z) := by
      have he : d*u + -b*(x+u) + -b*(y+u) = -b*(x+y)+r*z := by
        cases forward <;> simp only [u,spectralMeshSigned,r,Bool.false_eq_true,if_false,if_true] <;> ring
      rw [show Real.exp (d*u)*(C*Real.exp (-b*(x+u)))*(C*Real.exp (-b*(y+u))) =
          C^2*(Real.exp (d*u)*Real.exp (-b*(x+u))*Real.exp (-b*(y+u))) by ring,
        ← Real.exp_add,← Real.exp_add,he,Real.exp_add,mul_assoc]

private theorem integral_split_positive {f : ℝ → ℝ} (hf : IntegrableOn f (Ici 0)) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Ici (0:ℝ), f z) = (∫ z in Icc (0:ℝ) R, f z) + ∫ z in Ioi R, f z := by
  have h₁ : Icc (0:ℝ) R ⊆ Ici 0 := fun _ hz => hz.1
  have h₂ : Ioi R ⊆ Ici (0:ℝ) := fun _ hz => hR.trans hz.le
  have he : Icc (0:ℝ) R ∪ Ioi R = Ici 0 := by
    ext z
    constructor
    · rintro (hz|hz)
      · exact h₁ hz
      · exact h₂ hz
    · intro hz
      rcases le_or_gt z R with hr|hr
      · exact Or.inl ⟨hz,hr⟩
      · exact Or.inr hr
  have hDisj : Disjoint (Icc (0:ℝ) R) (Ioi R) :=
    disjoint_left.mpr (fun z hz hRz => (show R < z from hRz).not_ge hz.2)
  rw [← he, setIntegral_union hDisj measurableSet_Ioi (hf.mono_set h₁) (hf.mono_set h₂)]

theorem tendsto_integral_hermiteMeshTerm (forward : Bool) (d x y : ℝ)
    (hd : (if forward then 0 < d else d ≤ 0)) :
    Tendsto (fun n : ℕ => ∫ z in Ici (0:ℝ), hermiteMeshTerm forward n d x y z) atTop
      (𝓝 (∫ z in Ici (0:ℝ), airySpectralIntegrand forward d x y z)) := by
  let D := if forward then d/2 else 1
  have hD : 0 < D := by cases forward <;> simp_all [D]
  have hD' : if forward then D ≤ d else d ≤ D := by
    cases forward
    · have h : d ≤ 0 := hd
      change d ≤ (1:ℝ)
      linarith only [h]
    · have h : 0 < d := hd
      change d/2 ≤ d
      linarith only [h]
  have hDD : 0 < |D-d| := by
    apply abs_pos.mpr
    cases forward
    · change (1:ℝ)-d ≠ 0
      have h : d ≤ 0 := hd
      linarith only [h]
    · change d/2-d ≠ 0
      have h : 0 < d := hd
      linarith only [h]
  obtain ⟨C,hC,hTail⟩ := exists_integral_hermiteMeshTerm_tail forward d D x y hD' hD
  let f := airySpectralIntegrand forward d x y
  have hI := integrableOn_airySpectralIntegrand forward d x y hd
  have hLim : Tendsto (fun R : ℝ => ∫ z in Icc (0:ℝ) R, f z) atTop
      (𝓝 (∫ z in Ici (0:ℝ), f z)) := by
    have he : (⋃ R : ℝ, Icc (0:ℝ) R) = Ici 0 := by
      ext z
      simp only [mem_iUnion,mem_Icc,mem_Ici]
      exact ⟨fun ⟨R,h,_⟩ => h,fun h => ⟨z,h,le_rfl⟩⟩
    have h := tendsto_setIntegral_of_monotone (f := f) (μ := volume)
      (fun _ : ℝ => measurableSet_Icc) (fun _ _ h => Icc_subset_Icc_right h)
      (by rwa [he])
    rwa [he] at h
  have hExp : Tendsto (fun R : ℝ => C*Real.exp (-|D-d| *(R-1))) atTop (𝓝 0) := by
    have hR := (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id)
    have h := tendsto_neg_atTop_atBot.comp
      ((tendsto_const_nhds (x := |D-d|)).pos_mul_atTop hDD hR)
    have h' := (Real.tendsto_exp_atBot.comp h).const_mul C
    simpa only [Function.comp_def, sub_eq_add_neg, neg_mul, mul_zero, id_eq] using h'
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hA := (Metric.tendsto_atTop.mp hLim) (ε/3) (by positivity)
  have hB := hExp.eventually_lt_const (show (0:ℝ)<ε/3 by positivity)
  obtain ⟨R,hR0,hRa,hRb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_atTop.mpr hA).and hB)).exists
  have hConv := tendsto_integral_hermiteMeshTerm_compact forward d x y R
  have hF := (Metric.tendsto_atTop.mp hConv) (ε/3) (by positivity)
  have hAll : ∀ᶠ n : ℕ in atTop,
      dist (∫ z in Ici (0:ℝ), hermiteMeshTerm forward n d x y z)
        (∫ z in Ici (0:ℝ), f z) < ε := by
    filter_upwards [eventually_gt_atTop 0,eventually_atTop.mpr hF,hTail] with n hn hFn hTn
    have hd' : forward = true → 0 < d := by
      intro h
      subst forward
      exact hd
    have hf := integrableOn_hermiteMeshTerm forward hn hd' x y
    have hDiff := hTn R hR0
    have h1 : dist (∫ z in Ici (0:ℝ), hermiteMeshTerm forward n d x y z)
        (∫ z in Icc (0:ℝ) R, hermiteMeshTerm forward n d x y z) < ε/3 := by
      rw [Real.dist_eq,integral_split_positive hf hR0,add_sub_cancel_left]
      exact hDiff.trans_lt hRb
    have hDist := dist_triangle (∫ z in Ici (0:ℝ), hermiteMeshTerm forward n d x y z)
      (∫ z in Icc (0:ℝ) R, hermiteMeshTerm forward n d x y z) (∫ z in Ici (0:ℝ), f z)
    have hDist' := dist_triangle (∫ z in Icc (0:ℝ) R, hermiteMeshTerm forward n d x y z)
      (∫ z in Icc (0:ℝ) R, f z) (∫ z in Ici (0:ℝ), f z)
    linarith only [h1,hFn,hRa,hDist,hDist']
  exact eventually_atTop.mp hAll


/-- The Hermite kernel at the soft edge, relative to Lebesgue measure
and with the determinant-preserving time conjugation. -/
def rescaledExtendedHermiteKernel (n : ℕ) (s x t y : ℝ) : ℝ :=
  (n:ℝ)^(-(1/6:ℝ)) * Real.exp (-(n:ℝ)*(s-t)*hermiteEdgeStep n) *
    Real.sqrt (heatDensity 1 (hermiteEdgeSpace n x)) *
    Real.sqrt (heatDensity 1 (hermiteEdgeSpace n y)) *
    extendedHermiteKernel n (s*hermiteEdgeStep n) (hermiteEdgeSpace n x)
      (t*hermiteEdgeStep n) (hermiteEdgeSpace n y)

private theorem hermiteMeshCoefficient_backward_sum (n : ℕ) (d x y : ℝ) :
    (∑' j : ℕ, hermiteMeshCoefficient false n d x y j) =
      ∑ j : Fin n, hermiteSpectralTerm n j d x y := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [Fin.sum_univ_eq_sum_range (fun j => hermiteSpectralTerm n j d x y) n]
    calc
      _ = ∑ j ∈ Finset.range n, hermiteSpectralTerm n (n-1-j) d x y := ?_
      _ = _ := Finset.sum_range_reflect (fun j => hermiteSpectralTerm n j d x y) n
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [hermiteMeshCoefficient,spectralMeshValid,hj',show n-(j+1)=n-1-j by omega]
  · intro j hj
    have hj' := show ¬ j < n by simpa only [Finset.mem_range] using hj
    simp [hermiteMeshCoefficient,spectralMeshValid,hj']

private theorem hermiteMeshCoefficient_forward_eq (n : ℕ) (d x y : ℝ) (j : ℕ) :
    hermiteMeshCoefficient true n d x y j = hermiteSpectralTerm n (j+n) d x y := by
  simp [hermiteMeshCoefficient,spectralMeshValid,add_comm n]

private theorem rescaledHermiteTerm_eq {n : ℕ} (hn : 0 < n) (j : ℕ) (s t x y : ℝ) :
    hermiteEdgeStep n*hermiteSpectralTerm n j (t-s) x y =
      ((n:ℝ)^(-(1/6:ℝ))*Real.exp (-(n:ℝ)*(s-t)*hermiteEdgeStep n) *
        Real.sqrt (heatDensity 1 (hermiteEdgeSpace n x)) *
        Real.sqrt (heatDensity 1 (hermiteEdgeSpace n y))) *
        (Real.exp ((j:ℝ)*(s*hermiteEdgeStep n-t*hermiteEdgeStep n)) *
          gaussianHermite j (hermiteEdgeSpace n x)*gaussianHermite j (hermiteEdgeSpace n y)) := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hPow : hermiteEdgeStep n*((n:ℝ)^(1/12:ℝ))^2 = (n:ℝ)^(-(1/6:ℝ)) := by
    unfold hermiteEdgeStep
    rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
    norm_num
  have hExp : Real.exp ((t-s)*spectralEdgeOffset n j) =
      Real.exp (-(n:ℝ)*(s-t)*hermiteEdgeStep n) *
      Real.exp ((j:ℝ)*(s*hermiteEdgeStep n-t*hermiteEdgeStep n)) := by
    rw [← Real.exp_add]
    congr 1
    unfold spectralEdgeOffset
    ring
  rw [hermiteSpectralTerm,hExp,hermiteEdgeTransplanted,hermiteEdgeTransplanted,
    hermiteLebesgue,hermiteLebesgue,← hPow]
  ring

theorem rescaledExtendedHermiteKernel_eq_integral {n : ℕ} (hn : 0 < n) (s x t y : ℝ) :
    rescaledExtendedHermiteKernel n s x t y =
      if s < t then -(∫ z in Ici (0:ℝ), hermiteMeshTerm true n (t-s) x y z)
      else ∫ z in Ici (0:ℝ), hermiteMeshTerm false n (t-s) x y z := by
  let h := hermiteEdgeStep n
  have hp := hermiteEdgeStep_pos hn
  unfold rescaledExtendedHermiteKernel
  by_cases hst : s < t
  · have hTime := mul_lt_mul_of_pos_right hst hp
    rw [if_pos hst,extendedHermiteKernel_forward hTime,integral_hermiteMeshTerm_eq_sum true hn (fun _ => sub_pos.mpr hst)]
    simp_rw [hermiteMeshCoefficient_forward_eq]
    rw [mul_neg,neg_inj,← tsum_mul_left,← tsum_mul_left]
    apply tsum_congr
    intro j
    exact (rescaledHermiteTerm_eq hn (j+n) s t x y).symm
  · have hTime : ¬ s*h < t*h := by
      exact fun h => hst ((mul_lt_mul_iff_of_pos_right hp).mp h)
    rw [if_neg hst,extendedHermiteKernel,if_neg hTime,sub_zero,hermiteTimeProjection,
      integral_hermiteMeshTerm_eq_sum false hn (by simp),hermiteMeshCoefficient_backward_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (rescaledHermiteTerm_eq hn j.val s t x y).symm

private theorem airySpectral_integral_forward (d x y : ℝ) :
    (∫ z in Ici (0:ℝ), airySpectralIntegrand true d x y z) =
      ∫ z in Iio (0:ℝ), Real.exp (d*z)*ai (x+z)*ai (y+z) := by
  let f := fun z : ℝ => Real.exp (d*z)*ai (x+z)*ai (y+z)
  change (∫ z in Ici (0:ℝ), f (-z)) = ∫ z in Iio (0:ℝ), f z
  rw [integral_Ici_eq_integral_Ioi,integral_comp_neg_Ioi,neg_zero,
    integral_Iic_eq_integral_Iio]

private theorem airySpectral_integral_backward (d x y : ℝ) :
    (∫ z in Ici (0:ℝ), airySpectralIntegrand false d x y z) =
      ∫ z in Ioi (0:ℝ), Real.exp (d*z)*ai (x+z)*ai (y+z) := by
  rw [integral_Ici_eq_integral_Ioi]
  rfl

/-- Pointwise soft-edge convergence of both time branches of the
determinantal kernel. This includes the equal-time Airy projection. -/
theorem tendsto_rescaledExtendedHermiteKernel (s x t y : ℝ) :
    Tendsto (fun n : ℕ => rescaledExtendedHermiteKernel n s x t y) atTop
      (𝓝 (extendedKernel s x t y)) := by
  unfold extendedKernel
  by_cases hst : s < t
  · rw [if_neg hst.not_ge]
    have h := (tendsto_integral_hermiteMeshTerm true (t-s) x y (sub_pos.mpr hst)).neg
    rw [airySpectral_integral_forward] at h
    simp_rw [mul_comm (t-s) _] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rescaledExtendedHermiteKernel_eq_integral hn,if_pos hst]
  · have ht := le_of_not_gt hst
    rw [if_pos ht]
    have h := tendsto_integral_hermiteMeshTerm false (t-s) x y (sub_nonpos.mpr ht)
    rw [airySpectral_integral_backward] at h
    simp_rw [mul_comm (t-s) _] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rescaledExtendedHermiteKernel_eq_integral hn,if_neg hst]

end

end AggarwalHuang
