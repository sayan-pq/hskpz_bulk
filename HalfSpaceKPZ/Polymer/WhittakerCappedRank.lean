module

public import HalfSpaceKPZ.Polymer.WhittakerCappedSlice
public import HalfSpaceKPZ.Polymer.WhittakerGiventalInjectivity
public import HalfSpaceKPZ.Polymer.WhittakerGiventalBounds
public import HalfSpaceKPZ.Polymer.WhittakerSpectralTransform

/-! # Rank descent of an annihilator on a capped terminal slice -/

public section

open Finset MeasureTheory Real Filter
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

/-- Zero-character logarithmic link with fixed terminal log coordinate. -/
@[expose] noncomputable def whittakerCappedRankLink {n : ℕ} (s : ℝ) (x y : Fin n → ℝ) : ℝ :=
  exp (-grskGiventalLogEnergy (whittakerCappedDiag s x) y)

theorem whittakerGiventalLink_zero_cappedRankLink {n : ℕ} (s : ℝ) (x y : Fin n → ℝ) :
    whittakerGiventalLink 0 (whittakerLogCoordinates (fun i ↦ -whittakerCappedDiag s x i))
      (whittakerLogCoordinates (fun i ↦ -y i)) = (whittakerCappedRankLink s x y : ℂ) := by
  unfold whittakerLogCoordinates
  rw [whittakerGiventalLink_exp_eq,
    ← grskGiventalLogEnergy_eq_neg,zero_mul,zero_sub,whittakerCappedRankLink,Complex.ofReal_exp,
    Complex.ofReal_neg]

theorem exists_whittakerCappedRankLink_bound {n : ℕ} {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Fin n → ℝ, -A ≤ ∑ i, (whittakerCappedDiag s x) i →
      whittakerCappedRankLink s x y ≤ C*whittakerLogAbsEnvelope x*whittakerLogAbsEnvelope y := by
  let N := (n:ℝ)+1
  let B := 2*(n:ℝ)*N*A
  let a := 4*(n:ℝ)^2*N+(n:ℝ)
  have ha : 0 ≤ a := by dsimp only [a,N]; positivity
  refine ⟨exp (B+a*log (1+2*a)),exp_pos _,?_⟩
  intro x y hSum
  let d := whittakerCappedDiag s x
  let E := grskGiventalLogEnergy d y
  let L := log (1+E)
  let R := N*(A+2*(n:ℝ)*L)
  have hE : 0 ≤ E := by
    dsimp only [E]; rw [grskGiventalLogEnergy_eq_neg]; exact whittakerGiventalLogEnergy_nonneg _ _
  have h := abs_le_grskGiventalLogEnergy_of_cap d y hA hSum (by simpa [d] using hs)
  have hx (i : Fin n) : |x i| ≤ R := by simpa [d,R,N,L,E] using h.1 i.castSucc
  have hy (i : Fin n) : |y i| ≤ R+L := h.2 i
  have hxS : (∑ i, |x i|) ≤ (n:ℝ)*R := by
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      (sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ hx i)
  have hyS : (∑ i, |y i|) ≤ (n:ℝ)*(R+L) := by
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      (sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ hy i)
  have hS : (∑ i, |x i|)+(∑ i, |y i|) ≤ B+a*L := by
    refine (add_le_add hxS hyS).trans_eq ?_
    dsimp only [B,a,R]
    ring
  have hLog := mul_log_one_add_le_half ha hE
  change a*L ≤ _ at hLog
  change exp (-E) ≤ _
  rw [whittakerLogAbsEnvelope,whittakerLogAbsEnvelope,← exp_sum,← exp_sum,← exp_add,← exp_add,
    sum_neg_distrib,sum_neg_distrib]
  exact exp_le_exp.mpr (by linarith only [hS,hLog,hE])

private theorem continuous_whittakerCappedRankLink_right {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    Continuous (whittakerCappedRankLink s x) := by
  unfold whittakerCappedRankLink grskGiventalLogEnergy
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦
    ((Real.continuous_exp.comp (continuous_const.sub (continuous_apply i))).add
      (Real.continuous_exp.comp ((continuous_apply i).sub continuous_const)))).neg

private theorem measurable_whittakerCappedRankLink_left {n : ℕ} (s : ℝ) (y : Fin n → ℝ) :
    Measurable (fun x ↦ whittakerCappedRankLink s x y) := by
  let d := @whittakerCappedDiag n s
  have hd i : Measurable (fun x ↦ d x i) :=
    (measurable_pi_apply i).comp (measurable_whittakerCappedDiag s)
  unfold whittakerCappedRankLink grskGiventalLogEnergy
  exact (Finset.measurable_sum _ fun i _ ↦ ((hd i.castSucc).sub_const (y i)).exp.add
    (((measurable_const (a := y i)).sub (hd i.succ)).exp)).neg.exp

/-- Integrating a capped slice density against the zero-character link. -/
@[expose] noncomputable def whittakerCappedRankIntegral {n : ℕ} (s : ℝ)
    (H : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  ∫ x, H x * (whittakerCappedRankLink s x y : ℂ)

/-- A capped (L²) density gives an absolutely convergent link transform
that is continuous and in (L²) on the lower diagonal. -/
theorem whittakerCappedRankIntegral_properties {n : ℕ} {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A)
    {H : (Fin n → ℝ) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i) :
    (∀ y, Integrable (fun x ↦ H x * (whittakerCappedRankLink s x y : ℂ))) ∧
      Continuous (whittakerCappedRankIntegral s H) ∧ MemLp (whittakerCappedRankIntegral s H) 2 volume := by
  obtain ⟨C,hC,hCbd⟩ := exists_whittakerCappedRankLink_bound (n := n) hA hs
  let B (x : Fin n → ℝ) := (‖H x‖*whittakerLogAbsEnvelope x)*C
  let K (x y : Fin n → ℝ) := H x * (whittakerCappedRankLink s x y : ℂ)
  have hB : Integrable B := (hH.norm.integrable_mul memLp_whittakerLogAbsEnvelope).mul_const C
  have hBn (x : Fin n → ℝ) : 0 ≤ B x :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (whittakerLogAbsEnvelope_nonneg _)) hC.le
  have mK (y : Fin n → ℝ) : Measurable (fun x ↦ K x y) :=
    mH.mul (Complex.continuous_ofReal.measurable.comp (measurable_whittakerCappedRankLink_left s y))
  have hbd (x y : Fin n → ℝ) : ‖K x y‖ ≤ B x*whittakerLogAbsEnvelope y := by
    by_cases h : H x = 0
    · simp [K,B,h]
    rw [show ‖K x y‖ = ‖H x‖*whittakerCappedRankLink s x y by
      dsimp only [K]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact congrArg (‖H x‖ * ·) (abs_of_nonneg (exp_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hCbd x y (hCap x h)) (norm_nonneg _)).trans_eq (by unfold B; ring)
  have hEnv (y : Fin n → ℝ) : whittakerLogAbsEnvelope y ≤ 1 := by
    unfold whittakerLogAbsEnvelope
    have h : (∏ i : Fin n, exp (-|y i|)) ≤ ∏ _ : Fin n, (1:ℝ) :=
      prod_le_prod₀ (fun _ _ ↦ exp_nonneg _) fun _ _ ↦
        exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    simpa only [prod_const_one] using h
  have hAll (x y : Fin n → ℝ) : ‖K x y‖ ≤ B x :=
    (hbd x y).trans (mul_le_of_le_one_right (hBn x) (hEnv y))
  have hI (y : Fin n → ℝ) : Integrable (fun x ↦ K x y) :=
    hB.mono' (mK y).aestronglyMeasurable (ae_of_all _ fun x ↦ hAll x y)
  have hCts : Continuous (whittakerCappedRankIntegral s H) := by
    apply continuous_of_dominated (fun y ↦ (mK y).aestronglyMeasurable)
      (fun y ↦ ae_of_all _ fun x ↦ hAll x y) hB
    exact ae_of_all _ fun x ↦ (Complex.continuous_ofReal.comp
      (continuous_whittakerCappedRankLink_right s x)).const_mul (H x)
  refine ⟨hI,hCts,?_⟩
  let M := ∫ x, B x
  refine (memLp_whittakerLogAbsEnvelope.const_mul M).mono' hCts.aestronglyMeasurable ?_
  refine ae_of_all _ fun y ↦ ?_
  rw [show M * whittakerLogAbsEnvelope y = ∫ x, B x*whittakerLogAbsEnvelope y by
    rw [integral_mul_const]]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hI y).norm (hB.mul_const _) (ae_of_all _ fun x ↦ hbd x y))

private theorem integrable_whittakerCappedRankWhittaker {n : ℕ} {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A)
    {H : (Fin (n+1) → ℝ) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i)
    (β : Fin (n+1) → ℂ) :
    Integrable (fun z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      H z.1 * (whittakerCappedRankLink s z.1 z.2 : ℂ) * grskComplexWhittakerIntegral β z.2)
      (volume.prod volume) := by
  let ν : Fin (n+2) → ℂ := Fin.snoc (α := fun _ ↦ ℂ) β 0
  let P := whittakerCappedPattern s H ν
  have hP : Integrable P (volume.prod volume) :=
    integrable_whittakerCappedPattern hA hs mH hH hCap ν
  let e := grskPeelAnchorCoordinates (n+1)
  have hE := (measurePreserving_grskPeelAnchorCoordinates (n+1)).symm e
  let X := Fin (n+1) → ℝ
  let Y := GRSKAnchorOff (n+1)
  have hMP : MeasurePreserving (fun z : X × (X × Y) ↦ (z.1,e.symm z.2))
      (volume.prod (volume.prod volume)) (volume.prod volume) :=
    (MeasurePreserving.id _).prod hE
  have hAssoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × X) × Y ≃ᵐ X × (X × Y))
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have hComp := hAssoc.integrable_comp_of_integrable (hMP.integrable_comp_of_integrable hP)
  have hInt := hComp.integral_prod_left
  refine hInt.congr (ae_of_all _ fun z ↦ ?_)
  change (∫ q : Y, H z.1 * grskComplexSpectralAnchorWeight ν
    (whittakerCappedDiag s z.1,e.symm (z.2,q))) = _
  have he (q : Y) :
      H z.1 * grskComplexSpectralAnchorWeight ν (whittakerCappedDiag s z.1,e.symm (z.2,q)) =
        H z.1 * (whittakerCappedRankLink s z.1 z.2:ℂ) * grskComplexSpectralAnchorWeight β (z.2,q) := by
    rw [grskComplexSpectralAnchorWeight_peel]
    change H z.1 * (whittakerGiventalLink (ν (Fin.last (n+1)))
      (whittakerLogCoordinates (fun i ↦ -whittakerCappedDiag s z.1 i))
      (whittakerLogCoordinates (fun i ↦ -(e (e.symm (z.2,q))).1 i)) *
        grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (e (e.symm (z.2,q)))) = _
    simp only [MeasurableEquiv.apply_symm_apply,ν,Fin.snoc_last,Fin.snoc_castSucc,
      whittakerGiventalLink_zero_cappedRankLink, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul]
  rfl

private theorem integral_whittakerCappedRankIntegral_eq {n : ℕ} {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A)
    {H : (Fin (n+1) → ℝ) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i)
    (β : Fin (n+1) → ℂ) :
    Integrable (fun y ↦ whittakerCappedRankIntegral s H y * grskComplexWhittakerIntegral β y) ∧
    (∫ y, whittakerCappedRankIntegral s H y * grskComplexWhittakerIntegral β y) =
      ∫ x, H x * grskComplexWhittakerIntegral (Fin.snoc (α := fun _ ↦ ℂ) β 0) (whittakerCappedDiag s x) := by
  let P (z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :=
    H z.1 * (whittakerCappedRankLink s z.1 z.2:ℂ) * grskComplexWhittakerIntegral β z.2
  have hP : Integrable P (volume.prod volume) :=
    integrable_whittakerCappedRankWhittaker hA hs mH hH hCap β
  have hy (y : Fin (n+1) → ℝ) :
      (∫ x, P (x,y)) = whittakerCappedRankIntegral s H y * grskComplexWhittakerIntegral β y := by
    simp only [P,whittakerCappedRankIntegral,integral_mul_const]
  refine ⟨hP.integral_prod_right.congr (ae_of_all _ hy), ?_⟩
  simp_rw [← hy]
  rw [← integral_prod_symm _ hP, integral_prod _ hP]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  dsimp only
  rw [grskComplexWhittakerIntegral_rank_step_of_finite, ← integral_const_mul]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,whittakerGiventalLink_zero_cappedRankLink,P,mul_assoc]

/-- Orthogonality to all real spectra of the higher-rank capped slice
forces the slice to vanish, using the lower-rank Plancherel identity. -/
theorem ae_eq_zero_of_whittakerCappedSlice_orthogonal {n : ℕ} (hPl : GRSKWhittakerPlancherel n)
    {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A) {H : (Fin (n+1) → ℝ) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i)
    (hZero : ∀ b : WhittakerRealSliceBox (n+1),
      (∫ x, H x * grskComplexWhittakerIntegral (fun i ↦ -(b.val i:ℂ)) (whittakerCappedDiag s x)) = 0) :
    H =ᵐ[volume] 0 := by
  let G := whittakerCappedRankIntegral s H
  obtain ⟨hK,hCG,hLG⟩ := whittakerCappedRankIntegral_properties hA hs mH hH hCap
  have hC (ξ : Fin (n+1) → ℝ) (y : Fin (n+1) → ℝ) :
      conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) y) =
        grskComplexWhittakerIntegral (fun j ↦ -((ξ j:ℂ)*Complex.I)) y := by
    rw [conj_grskComplexWhittakerIntegral]
    congr 1
    funext j
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  have hDom (ξ : Fin (n+1) → ℝ) : Integrable (fun y ↦ G y *
      conj (grskComplexWhittakerIntegral (fun j ↦ (ξ j:ℂ)*Complex.I) y)) := by
    simp_rw [hC]
    exact (integral_whittakerCappedRankIntegral_eq hA hs mH hH hCap _).1
  have hTr (ξ : Fin (n+1) → ℝ) : grskWhittakerTransform G ξ = 0 := by
    unfold grskWhittakerTransform
    simp_rw [hC]
    exact (integral_whittakerCappedRankIntegral_eq hA hs mH hH hCap _).2.trans
      (whittakerCappedSlice_orthogonal_complex hA hs mH hH hCap (fun b hb ↦ hZero ⟨b,hb⟩) _)
  have hNorm := hPl G G hLG hLG (ae_of_all _ fun ξ ↦ ⟨hDom ξ,hDom ξ⟩)
  simp only [hTr,map_zero,mul_zero,integral_zero] at hNorm
  have hSq : Integrable (fun y ↦ ‖G y‖^2) :=
    (memLp_two_iff_integrable_sq_norm hCG.aestronglyMeasurable).mp hLG
  have hNormSq : (∫ y, ‖G y‖^2) = 0 := by
    have hForm (y : Fin (n+1) → ℝ) : G y * conj (G y) = ((‖G y‖^2:ℝ):ℂ) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp_rw [hForm,integral_complex_ofReal] at hNorm
    exact Complex.ofReal_eq_zero.mp hNorm
  have hSqAe := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ sq_nonneg ‖G y‖) hSq).mp hNormSq
  have hG0 : G =ᵐ[volume] 0 := hSqAe.mono fun y hy ↦ by simpa [pow_two] using hy
  have hG : G = 0 := Measure.eq_of_ae_eq hG0 hCG continuous_const
  have he (c : Fin (n+1) → ℝ) (hc : ∀ i, 1 ≤ c i) (x : Fin (n+1) → ℝ) :
      grskGiventalRankKernel s c x = whittakerCappedRankLink s x (fun i ↦ -log (c i)) := by
    unfold whittakerCappedRankLink
    rw [← grskGiventalRankKernel_exp_neg]
    congr 1
    funext i
    simp [exp_log (zero_lt_one.trans_le (hc i))]
  apply ae_eq_zero_of_grskGiventalRankKernel_integrals s mH
  · intro c hc
    simpa only [he c hc] using hK (fun i ↦ -log (c i))
  · intro c hc
    simp_rw [he c hc]
    exact congrFun hG (fun i ↦ -log (c i))

end HalfSpaceKPZ.Polymer
