module

public import HalfSpaceKPZ.Polymer.ACQLeftSineProjection
public import HalfSpaceKPZ.Polymer.ParallelVerticalContour
import HalfSpaceKPZ.Polymer.ACQParallelMellin
import Mathlib.MeasureTheory.Group.Prod

/-! # Common contour translations of complete sine-residue cycles -/

public section

open Filter Finset Matrix MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem integral_eq_integral_common_translation {k : ℕ}
    (K : (Fin (k+1) → ℝ) → ℂ) (hK : Integrable K) :
    (∫ y, K y) = ∫ u : Fin k → ℝ, ∫ h : ℝ,
      K ((0 : Fin (k+1)).insertNth h (u+fun _ ↦ h)) := by
  let X := Fin k → ℝ
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0).symm
  let T : (ℝ × X) ≃ᵐ (ℝ × X) :=
    { toFun := fun q ↦ (q.1,q.2+fun _ ↦ q.1)
      invFun := fun q ↦ (q.1,q.2-fun _ ↦ q.1)
      left_inv := fun q ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun q ↦ Prod.ext rfl (sub_add_cancel _ _)
      measurable_toFun := by
        change Measurable (fun q : ℝ × X ↦ (q.1,q.2+fun _ ↦ q.1))
        fun_prop
      measurable_invFun := by
        change Measurable (fun q : ℝ × X ↦ (q.1,q.2-fun _ ↦ q.1))
        fun_prop }
  have hT : MeasurePreserving T ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun h (u : X) ↦ u+fun _ ↦ h)
    · exact T.measurable.snd
    · exact ae_of_all _ fun h ↦ (measurePreserving_add_right (volume : Measure X) (fun _ ↦ h)).map_eq
  have he : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0).symm
  have heT : MeasurePreserving (T.trans e) ((volume : Measure ℝ).prod volume) volume := he.comp hT
  have hI := heT.integrable_comp_of_integrable hK
  exact (heT.integral_comp' K).symm.trans (integral_prod_symm _ hI)

/-- One residue row with a pair of real resolvent poles. -/
@[expose] noncomputable def residueResolventRow (g : ℂ → ℂ) (p q : ℝ) (z : ℂ) : ℂ :=
  g z * ((z-(p:ℂ))⁻¹ * (z-(q:ℂ))⁻¹)

private theorem resolventRow_bound {a p q M : ℝ} (hp : a < p) (hq : a < q)
    {g : ℂ → ℂ} (hM : ∀ z, z.re ≤ a → ‖g z‖ ≤ M) :
    ∀ z, z.re ≤ a → ‖residueResolventRow g p q z‖ ≤ M*(p-a)⁻¹*(q-a)⁻¹ := by
  intro z hz
  have hinv (r : ℝ) (hr : a < r) : ‖(z-(r:ℂ))⁻¹‖ ≤ (r-a)⁻¹ := by
    rw [norm_inv]
    refine inv_anti₀ (sub_pos.mpr hr) ?_
    have h := Complex.abs_re_le_norm (z-(r:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    exact (show r-a ≤ -(z.re-r) by linarith).trans ((neg_le_abs _).trans h)
  simp only [residueResolventRow,norm_mul,← mul_assoc]
  exact mul_le_mul (mul_le_mul (hM z hz) (hinv p hp) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz)))
    (hinv q hq) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hM z hz)) (inv_nonneg.mpr (sub_pos.mpr hp).le))

private theorem differentiableOn_residueResolventRow {a p q : ℝ} (hp : a < p) (hq : a < q)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | z.re ≤ a}) :
    DifferentiableOn ℂ (residueResolventRow g p q) {z | z.re ≤ a} := by
  intro z hz
  have hinv (r : ℝ) (hr : a < r) : DifferentiableWithinAt ℂ (fun w : ℂ ↦ (w-(r:ℂ))⁻¹)
      {w | w.re ≤ a} z := by
    refine ((differentiableAt_id.sub_const _).inv ?_).differentiableWithinAt
    exact sub_ne_zero.mpr fun he ↦ hr.not_ge (by
      change z.re ≤ a at hz
      simpa only [he,Complex.ofReal_re] using hz)
  exact (hg z hz).mul ((hinv p hp).mul (hinv q hq))

private theorem integrable_residueResolventRow {a p q M : ℝ} (hp : a < p) (hq : a < q)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | z.re ≤ a})
    (hBound : ∀ z, z.re ≤ a → ‖g z‖ ≤ M) :
    Integrable (fun y : ℝ ↦ residueResolventRow g p q ((a:ℂ)+(y:ℂ)*Complex.I)) := by
  have hIp := (integrable_vertical_principalPart_mul_inv_and_integral_eq_zero
    (p:ℂ) (q:ℂ) (by simpa only [Complex.ofReal_re] using hp) (by simpa only [Complex.ofReal_re] using hq) 0).1
  simp only [Nat.zero_add,pow_one] at hIp
  have hz (y : ℝ) : ((a:ℂ)+(y:ℂ)*Complex.I).re ≤ a := by simp [Complex.add_re,Complex.mul_re]
  have hC : Continuous (fun y : ℝ ↦ residueResolventRow g p q ((a:ℂ)+(y:ℂ)*Complex.I)) :=
    (differentiableOn_residueResolventRow hp hq hg).continuousOn.comp_continuous
      (by fun_prop) (fun y ↦ hz y)
  refine (hIp.norm.const_mul M).mono' hC.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [residueResolventRow,norm_mul]
  exact mul_le_mul_of_nonneg_right (hBound _ (hz y)) (norm_nonneg _)

/-- Common left closure of resolvent rows with a bounded multiplier
that extends holomorphically along the common translation. -/
theorem integral_commonVerticalResolventRows_eq_zero_of_extension {k : ℕ}
    (a p q M : Fin (k+1) → ℝ) (hp : ∀ i, a i < p i) (hq : ∀ i, a i < q i)
    (g : Fin (k+1) → ℂ → ℂ) (hM : ∀ i, 0 ≤ M i)
    (hg : ∀ i, DifferentiableOn ℂ (g i) {z | z.re ≤ a i})
    (hBound : ∀ i z, z.re ≤ a i → ‖g i z‖ ≤ M i)
    (C : (Fin (k+1) → ℝ) → ℂ) (hC : Measurable C) {B : ℝ} (hB : ∀ y, ‖C y‖ ≤ B)
    (E : (Fin k → ℝ) → ℂ → ℂ)
    (hE : ∀ u, DifferentiableOn ℂ (E u) {z | z.re ≤ a 0})
    (hBE : ∀ u z, z.re ≤ a 0 → ‖E u z‖ ≤ B)
    (hTrans : ∀ (u : Fin k → ℝ) (h : ℝ), C ((0 : Fin (k+1)).insertNth h (u+fun _ ↦ h)) =
      E u ((a 0:ℂ)+(h:ℂ)*Complex.I)) :
    (∫ y : Fin (k+1) → ℝ, C y * ∏ i,
      residueResolventRow (g i) (p i) (q i) (finiteVerticalPoint a y i)) = 0 := by
  let R (i : Fin (k+1)) := residueResolventRow (g i) (p i) (q i)
  let K (y : Fin (k+1) → ℝ) := C y * ∏ i, R i (finiteVerticalPoint a y i)
  have hI' (i : Fin (k+1)) : Integrable (fun y : ℝ ↦ R i ((a i:ℂ)+(y:ℂ)*Complex.I)) :=
    integrable_residueResolventRow (hp i) (hq i) (hg i) (hBound i)
  have hI : Integrable K := by
    have hMC : Measurable K := by
      apply hC.mul
      apply Finset.measurable_prod
      intro i _
      have hD := (differentiableOn_residueResolventRow (hp i) (hq i) (hg i)).continuousOn
      have hR : Continuous (fun x : ℝ ↦ R i ((a i:ℂ)+(x:ℂ)*Complex.I)) := by
        refine hD.comp_continuous (by fun_prop) (fun x ↦ ?_)
        show ((a i:ℂ)+(x:ℂ)*Complex.I).re ≤ a i
        simp [Complex.add_re,Complex.mul_re]
      exact hR.measurable.comp (measurable_pi_apply i)
    refine ((Integrable.fintype_prod hI').norm.const_mul B).mono' hMC.aestronglyMeasurable ?_
    exact ae_of_all _ fun y ↦ by
      change ‖K y‖ ≤ B*‖∏ i, R i (finiteVerticalPoint a y i)‖
      exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))
  change (∫ y, K y) = 0
  rw [integral_eq_integral_common_translation K hI]
  refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans (integral_zero _ _)
  let U : Fin (k+1) → ℝ := (0 : Fin (k+1)).insertNth (0:ℝ) u
  let S (i : Fin k) (z : ℂ) := z+((a i.succ-a 0:ℝ):ℂ)+(u i:ℂ)*Complex.I
  let H (z : ℂ) := (E u z * g 0 z)*∏ i : Fin k, R i.succ (S i z)
  let D := B*M 0*∏ i : Fin k, M i.succ*(p i.succ-a i.succ)⁻¹*(q i.succ-a i.succ)⁻¹
  have hB₀ : 0 ≤ B := (norm_nonneg (C U)).trans (hB U)
  have hS (i : Fin k) (z : ℂ) (hz : z.re ≤ a 0) : (S i z).re ≤ a i.succ := by
    simp only [S,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
    linarith
  have hHd : DifferentiableOn ℂ H {z | z.re ≤ a 0} := by
    refine ((hE u).mul (hg 0)).mul ?_
    have hRow (i : Fin k) : DifferentiableOn ℂ (fun z ↦ R i.succ (S i z)) {z | z.re ≤ a 0} :=
      (differentiableOn_residueResolventRow (hp i.succ) (hq i.succ) (hg i.succ)).comp
        (by unfold S; fun_prop) (fun z hz ↦ hS i z hz)
    exact DifferentiableOn.fun_finsetProd fun i _ ↦ hRow i
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hB₀ (hM 0)) (prod_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hM i.succ) (inv_nonneg.mpr (sub_pos.mpr (hp i.succ)).le))
      (inv_nonneg.mpr (sub_pos.mpr (hq i.succ)).le))
  have hHb (z : ℂ) (hz : z.re ≤ a 0) : ‖H z‖ ≤ D := by
    simp only [H,D,norm_mul,norm_prod]
    refine mul_le_mul (mul_le_mul (hBE u z hz) (hBound 0 z hz) (norm_nonneg _) hB₀) ?_
      (prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hB₀ (hM 0))
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
      resolventRow_bound (hp _) (hq _) (hBound _) _ (hS i z hz)
  have hZ := integral_vertical_resolvents_mul_eq_zero hD hHd hHb (p 0) (q 0) (hp 0) (hq 0)
  refine (integral_congr_ae (ae_of_all _ fun h ↦ ?_)).trans hZ
  have hU (h : ℝ) : (0 : Fin (k+1)).insertNth h (u+fun _ ↦ h) = U+fun _ ↦ h := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [U]
  have hTU : C (U+fun _ ↦ h) = E u ((a 0:ℂ)+(h:ℂ)*Complex.I) := hU h ▸ hTrans u h
  rw [hU]
  have hV (i : Fin k) : finiteVerticalPoint a (U+fun _ ↦ h) i.succ =
      S i ((a 0:ℂ)+(h:ℂ)*Complex.I) := by
    simp only [finiteVerticalPoint,Pi.add_apply,U,← Fin.succAbove_zero,Fin.insertNth_apply_succAbove,
      S,Complex.ofReal_add,Complex.ofReal_sub]
    simp only [Fin.succAbove_zero]
    ring
  have hV₀ : finiteVerticalPoint a (U+fun _ ↦ h) 0 = (a 0:ℂ)+(h:ℂ)*Complex.I := by
    simp [finiteVerticalPoint,U]
  have hP : (∏ i : Fin k, R i.succ (finiteVerticalPoint a (U+fun _ ↦ h) i.succ)) =
      ∏ i : Fin k, R i.succ (S i ((a 0:ℂ)+(h:ℂ)*Complex.I)) :=
    prod_congr rfl fun i _ ↦ congrArg (R i.succ) (hV i)
  simp only [K,hTU,Fin.prod_univ_succ]
  rw [hV₀,hP]
  simp only [H,R,residueResolventRow]
  ring

/-- Integrating a function of the height differences against a product of
resolvent rows gives zero. The common contour translation keeps every
height difference fixed and closes all row contours together. -/
theorem integral_commonVerticalResolventRows_eq_zero {k : ℕ}
    (a p q M : Fin (k+1) → ℝ) (hp : ∀ i, a i < p i) (hq : ∀ i, a i < q i)
    (g : Fin (k+1) → ℂ → ℂ) (hM : ∀ i, 0 ≤ M i)
    (hg : ∀ i, DifferentiableOn ℂ (g i) {z | z.re ≤ a i})
    (hBound : ∀ i z, z.re ≤ a i → ‖g i z‖ ≤ M i)
    (C : (Fin (k+1) → ℝ) → ℂ) (hC : Measurable C) {B : ℝ} (hB : ∀ y, ‖C y‖ ≤ B)
    (hTrans : ∀ y h, C (y+fun _ ↦ h) = C y) :
    (∫ y : Fin (k+1) → ℝ, C y * ∏ i,
      residueResolventRow (g i) (p i) (q i) (finiteVerticalPoint a y i)) = 0 := by
  refine integral_commonVerticalResolventRows_eq_zero_of_extension a p q M hp hq g hM hg hBound
    C hC hB (fun u _ ↦ C ((0 : Fin (k+1)).insertNth (0:ℝ) u))
    (fun _ ↦ differentiableOn_const _) (fun _ _ _ ↦ hB _) ?_
  intro u h
  rw [show (0 : Fin (k+1)).insertNth h (u+fun _ ↦ h) =
      (0 : Fin (k+1)).insertNth (0:ℝ) u+fun _ ↦ h by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp]
  exact hTrans _ _

private noncomputable def residuePolePair (γ : ℝ) (l : ℕ) (z : ℂ) :=
  (z-((-(l:ℝ)):ℂ))⁻¹*((z-((γ-(l:ℝ)-1:ℝ):ℂ))⁻¹)

end HalfSpaceKPZ.Polymer
