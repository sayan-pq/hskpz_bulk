module

public import HalfSpaceKPZ.Polymer.ACQBackwardMellinRatio
public import HalfSpaceKPZ.Polymer.ACQLeftResidueCycles
public import HalfSpaceKPZ.Polymer.FredholmFiniteRank
import HalfSpaceKPZ.Polymer.FredholmProductSeries

/-! # Fredholm cancellation of finite backward Mellin residues -/

noncomputable section

public section

open Complex Filter Finset Matrix MeasureTheory

namespace HalfSpaceKPZ.Polymer

@[expose] def residueVerticalPoint (a y : ℝ) : ℂ := (a:ℂ)+(y:ℂ)*I

private theorem residueVerticalPoint_re (a y : ℝ) : (residueVerticalPoint a y).re = a := by
  simp [residueVerticalPoint,Complex.mul_re]

/-- A finite sum of backward residue kernels, with coefficients including
the sign and any contour normalization. -/
@[expose] def acqBackwardResidueKernel {J : Type*} [Fintype J]
    (d : ℕ) (γ r a : ℝ) (m : J → ℕ) (c : J → ℂ) (x y : ℝ) : ℂ :=
  ∑ j, c j * backwardMellinRatio d (m j) γ r (residueVerticalPoint a x) *
    (residueVerticalPoint a x-(m j:ℂ)-residueVerticalPoint a y)⁻¹

private theorem integrable_resolventRowOnVertical {a p q M : ℝ}
    (hp : a < p) (hq : a < q) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z | z.re ≤ a}) (hM : ∀ z, z.re ≤ a → ‖g z‖ ≤ M) :
    Integrable (fun y ↦ residueResolventRow g p q (residueVerticalPoint a y)) := by
  have h := (integrable_vertical_principalPart_mul_inv_and_integral_eq_zero
    (p:ℂ) (q:ℂ) (by simpa only [Complex.ofReal_re] using hp)
    (by simpa only [Complex.ofReal_re] using hq) 0).1
  simp only [Nat.zero_add,pow_one] at h
  have hC : Continuous (fun y ↦ g (residueVerticalPoint a y)) :=
    hg.continuousOn.comp_continuous (by unfold residueVerticalPoint; fun_prop) (fun y ↦ (residueVerticalPoint_re a y).le)
  refine (h.norm.const_mul M).mono' (hC.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [residueResolventRow,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM _ (residueVerticalPoint_re a y).le) (norm_nonneg _)

/-- A word of strictly backward residue offsets has vanishing integrated
determinant. In common horizontal translation the Cauchy matrix is fixed,
and one closes using the two right-hand poles of one row. -/
theorem integral_det_backwardResidueWord_eq_zero {k : ℕ}
    (a : ℝ) (m : Fin (k+1) → ℕ) (hm : ∀ i, 0 < m i)
    (p q M : Fin (k+1) → ℝ) (hp : ∀ i, a < p i) (hq : ∀ i, a < q i)
    (g : Fin (k+1) → ℂ → ℂ) (hM : ∀ i, 0 ≤ M i)
    (hg : ∀ i, DifferentiableOn ℂ (g i) {z | z.re ≤ a})
    (hgb : ∀ i z, z.re ≤ a → ‖g i z‖ ≤ M i) :
    let H (y : Fin (k+1) → ℝ) := (Matrix.of (fun i j ↦
      residueResolventRow (g i) (p i) (q i) (residueVerticalPoint a (y i)) *
      (residueVerticalPoint a (y i)-(m i:ℂ)-residueVerticalPoint a (y j))⁻¹)).det
    Integrable H ∧ (∫ y, H y) = 0 := by
  intro H
  let X := Fin (k+1) → ℝ
  let A (y : X) (i j : Fin (k+1)) :=
    residueVerticalPoint a (y i)-(m i:ℂ)-residueVerticalPoint a (y j)
  let C (y : X) := (Matrix.of fun i j ↦ (A y i j)⁻¹).det
  let R (i : Fin (k+1)) (y : ℝ) := residueResolventRow (g i) (p i) (q i) (residueVerticalPoint a y)
  let Z (y : X) := ∏ i, R i (y i)
  let D : ℝ := (k+1).factorial
  have hEntry (y : X) (i j : Fin (k+1)) : (A y i j).re = -(m i:ℝ) := by
    simp only [A,Complex.sub_re,residueVerticalPoint_re,Complex.natCast_re]
    ring
  have hNonzero (y : X) (i j : Fin (k+1)) : A y i j ≠ 0 := by
    intro e
    have hh := hEntry y i j
    rw [e,Complex.zero_re] at hh
    have hi : 0 < (m i:ℝ) := Nat.cast_pos.mpr (hm i)
    linarith
  have hCont (i j : Fin (k+1)) : Continuous (fun y : X ↦ (A y i j)⁻¹) :=
    (show Continuous (fun y : X ↦ A y i j) by unfold A residueVerticalPoint; fun_prop).inv₀
      (fun y ↦ hNonzero y i j)
  have mC : Measurable C := by
    unfold C
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact (continuous_finsetSum _ fun σ _ ↦
      (continuous_finsetProd _ fun j _ ↦ hCont (σ j) j).const_mul _).measurable
  have hC (y : X) : ‖C y‖ ≤ D := by
    have hB (i j : Fin (k+1)) : ‖(A y i j)⁻¹‖ ≤ (1:ℝ) := by
      rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr (hNonzero y i j))]
      have hn := Complex.abs_re_le_norm (A y i j)
      rw [hEntry,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at hn
      exact (Nat.one_le_cast.mpr (hm i)).trans hn
    simpa only [D,prod_const_one,mul_one] using norm_det_le_factorial_mul_prod
      (Matrix.of fun i j ↦ (A y i j)⁻¹) (fun _ ↦ 1) hB
  have hTrans (y : X) (h : ℝ) : C (y+fun _ ↦ h) = C y := by
    have he (i j : Fin (k+1)) : A (y+fun _ ↦ h) i j = A y i j := by
      change residueVerticalPoint a (y i+h)-(m i:ℂ)-residueVerticalPoint a (y j+h) = _
      simp only [A,residueVerticalPoint,Complex.ofReal_add]
      ring
    simp only [C,he]
  have hI (i : Fin (k+1)) : Integrable (R i) :=
    integrable_resolventRowOnVertical (hp i) (hq i) (hg i) (hgb i)
  have hZ : Integrable Z := Integrable.fintype_prod hI
  have hH (y : X) : H y = C y*Z y := by
    unfold H C Z
    have h := Matrix.det_mul_column (fun i ↦ R i (y i))
      (Matrix.of fun i j ↦ (A y i j)⁻¹)
    exact h.trans (mul_comm _ _)
  constructor
  · have hI' : Integrable (fun y ↦ C y*Z y) :=
      (hZ.norm.const_mul D).mono' (mC.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ norm_mul _ _ |>.trans_le (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)))
    exact hI'.congr (ae_of_all _ fun y ↦ (hH y).symm)
  · simp_rw [hH]
    exact integral_commonVerticalResolventRows_eq_zero (fun _ ↦ a) p q M hp hq g hM hg hgb
      C mC hC hTrans

private theorem det_sum_residueRows {J : Type*} [Fintype J] {n : ℕ}
    (K : J → Matrix (Fin n) (Fin n) ℂ) :
    (∑ j, K j).det = ∑ u : Fin n → J, (Matrix.of fun i j ↦ K (u i) i j).det := by
  classical
  let m := (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap
  have h : (Matrix.of fun i ↦ ∑ j, K j i).det =
      ∑ u : Fin n → J, (Matrix.of fun i j ↦ K (u i) i j).det :=
    m.map_sum (fun (i : Fin n) (j : J) ↦ K j i)
  rw [← h]
  congr 1
  ext i j
  simp

private def backwardFirstFactor (γ : ℝ) (z : ℂ) : ℂ :=
  ((z-1)*((γ:ℂ)-z))⁻¹

private theorem backwardMellinRatio_succ_head (d m : ℕ) (γ r : ℝ) (z : ℂ) :
    backwardMellinRatio d (m+1) γ r z =
      (r:ℂ)*backwardFirstFactor γ z^d*backwardMellinRatio d m γ r (z-1) := by
  unfold backwardMellinRatio
  rw [prod_range_succ',pow_succ]
  simp only [Nat.cast_zero,zero_add,add_zero,Nat.cast_one,backwardFirstFactor]
  have hProd : (∏ l ∈ range m, (((z-((l+1+1:ℕ):ℂ))*((γ:ℂ)+((l+1:ℕ):ℂ)-z))⁻¹)^d) =
      ∏ l ∈ range m, ((((z-1)-((l+1:ℕ):ℂ))*((γ:ℂ)+(l:ℂ)-(z-1)))⁻¹)^d := by
    apply prod_congr rfl
    intro l _
    congr 2; push_cast; ring
  rw [hProd]
  ring

private theorem backwardFirstFactor_eq_resolvents (γ : ℝ) (z : ℂ) :
    backwardFirstFactor γ z = -((z-1)⁻¹*(z-(γ:ℂ))⁻¹) := by
  rw [backwardFirstFactor,mul_inv,show (γ:ℂ)-z = -(z-(γ:ℂ)) by ring,inv_neg,mul_neg]

private theorem left_realPole_bounds {a b : ℝ} (hab : a < b) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z-(b:ℂ))⁻¹) {z | z.re ≤ a} ∧
      ∀ z, z.re ≤ a → ‖(z-(b:ℂ))⁻¹‖ ≤ (b-a)⁻¹ := by
  have hDist (z : ℂ) (hz : z.re ≤ a) : b-a ≤ ‖z-(b:ℂ)‖ := by
    have h := Complex.abs_re_le_norm (z-(b:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    exact (show b-a ≤ -(z.re-b) by linarith).trans ((neg_le_abs _).trans h)
  refine ⟨?_,fun z hz ↦ by rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr hab) (hDist z hz)⟩
  intro z hz
  exact ((differentiableAt_id.sub_const (b:ℂ)).inv
    (norm_pos_iff.mp ((sub_pos.mpr hab).trans_le (hDist z hz)))).differentiableWithinAt

private theorem backwardMellinRatio_eq_resolventRow (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    {γ r a : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) (ha : a ≤ 3/4) (c : ℂ) :
    ∃ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M ∧ DifferentiableOn ℂ g {z | z.re ≤ a} ∧
      (∀ z, z.re ≤ a → ‖g z‖ ≤ M) ∧
      ∀ z, c*backwardMellinRatio d m γ r z = residueResolventRow g 1 γ z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let G (z : ℂ) := (-c*(r:ℂ))*backwardFirstFactor γ z^d*backwardMellinRatio (d+1) m γ r (z-1)
  let B := (1-a)⁻¹*(γ-a)⁻¹
  let M := ‖c‖*r*B^d*(r^m/((m.factorial:ℝ)^(2*(d+1))))
  have ha₁ : a < 1 := by linarith
  have haγ : a < γ := by linarith
  obtain ⟨hD₁,hB₁⟩ := left_realPole_bounds ha₁
  obtain ⟨hDγ,hBγ⟩ := left_realPole_bounds haγ
  have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr ha₁).le) (inv_nonneg.mpr (sub_pos.mpr haγ).le)
  have hD : DifferentiableOn ℂ (backwardFirstFactor γ) {z | z.re ≤ a} := by
    rw [show backwardFirstFactor γ = fun z ↦ -((z-1)⁻¹*(z-(γ:ℂ))⁻¹) from
      funext (backwardFirstFactor_eq_resolvents γ)]
    intro z hz
    have h₁ : DifferentiableWithinAt ℂ (fun w : ℂ ↦ (w-1)⁻¹) {w | w.re ≤ a} z := by
      simpa only [Complex.ofReal_one] using hD₁ z hz
    exact (h₁.mul (hDγ z hz)).neg
  have hB₀ (z : ℂ) (hz : z.re ≤ a) : ‖backwardFirstFactor γ z‖ ≤ B := by
    rw [backwardFirstFactor_eq_resolvents,norm_neg,norm_mul]
    exact mul_le_mul (by simpa only [Complex.ofReal_one] using hB₁ z hz)
      (hBγ z hz) (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr ha₁).le)
  have hDA : DifferentiableOn ℂ (fun z ↦ backwardMellinRatio (d+1) m γ r (z-1)) {z | z.re ≤ a} := by
    intro z hz
    change z.re ≤ a at hz
    have h₁ : (z-1).re < 1 := by simp only [Complex.sub_re,Complex.one_re]; linarith
    have h₂ : (z-1).re < γ := by simp only [Complex.sub_re,Complex.one_re]; linarith
    exact ((analyticAt_backwardMellinRatio (d+1) m γ r h₁ h₂).differentiableAt.comp z
      (differentiableAt_id.sub_const 1)).differentiableWithinAt
  refine ⟨G,M,by unfold M; positivity,((hD.pow d).const_mul _).mul hDA,?_,?_⟩
  · intro z hz
    have hz₁ : (z-1).re ≤ -(1/4:ℝ) := by simp only [Complex.sub_re,Complex.one_re]; linarith
    have hR := norm_backwardMellinRatio_negative_le_factorial (d+1) m hγ hr hz₁
    simp only [G,M,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB₀ z hz) _)
      (mul_nonneg (norm_nonneg _) hr.le)) hR (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) hr.le) (pow_nonneg hB _))
  · intro z
    calc
      _ = (c*(r:ℂ)*backwardFirstFactor γ z^d*
          backwardMellinRatio (d+1) m γ r (z-1))*backwardFirstFactor γ z := by
            rw [backwardMellinRatio_succ_head,pow_succ]
            ring
      _ = _ := by
        rw [backwardFirstFactor_eq_resolvents γ z]
        simp only [residueResolventRow,G,Complex.ofReal_one,backwardFirstFactor_eq_resolvents]
        ring

theorem fredholmPlusTerm_acqBackwardResidueKernel_eq_zero {J : Type*} [Fintype J]
    (d : ℕ) (hd : 0 < d) {γ r a : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) (ha : a ≤ 3/4)
    (m : J → ℕ) (hm : ∀ j, 0 < m j) (c : J → ℂ) (k : ℕ) :
    fredholmPlusTerm volume (acqBackwardResidueKernel d γ r a m c) (k+1) = 0 := by
  classical
  choose g M hM hg hgb hG using fun j : J ↦ backwardMellinRatio_eq_resolventRow d (m j) hd (hm j) hγ hr ha (c j)
  let X := Fin (k+1) → ℝ
  let W (u : Fin (k+1) → J) (y : X) := (Matrix.of fun i j ↦
    residueResolventRow (g (u i)) 1 γ (residueVerticalPoint a (y i)) *
      (residueVerticalPoint a (y i)-(m (u i):ℂ)-residueVerticalPoint a (y j))⁻¹).det
  have hW (u : Fin (k+1) → J) : Integrable (W u) ∧ (∫ y, W u y) = 0 :=
    integral_det_backwardResidueWord_eq_zero a (fun i ↦ m (u i)) (fun i ↦ hm (u i))
      (fun _ ↦ 1) (fun _ ↦ γ) (fun i ↦ M (u i)) (fun _ ↦ by linarith)
      (fun _ ↦ by linarith) (fun i ↦ g (u i)) (fun i ↦ hM (u i))
      (fun i ↦ hg (u i)) (fun i z hz ↦ hgb (u i) z hz)
  have hD (y : X) : (Matrix.of fun i j ↦ acqBackwardResidueKernel d γ r a m c (y i) (y j)).det =
      ∑ u : Fin (k+1) → J, W u y := by
    let K (l : J) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := Matrix.of fun i j ↦
      residueResolventRow (g l) 1 γ (residueVerticalPoint a (y i)) *
        (residueVerticalPoint a (y i)-(m l:ℂ)-residueVerticalPoint a (y j))⁻¹
    change _ = ∑ u : Fin (k+1) → J, (Matrix.of fun i j ↦ K (u i) i j).det
    rw [← det_sum_residueRows K]
    congr 1
    ext i j
    simp only [K,acqBackwardResidueKernel,Matrix.of_apply,Matrix.sum_apply,hG]
  unfold fredholmPlusTerm
  rw [← MeasureTheory.volume_pi]
  simp_rw [hD]
  rw [integral_finsetSum _ (fun u _ ↦ (hW u).1)]
  simp only [(hW _).2,Finset.sum_const_zero,mul_zero]

/-- A finite collection of higher backwards residues contributes
determinant one on the opposite vertical line. -/
theorem fredholmPlusDet_acqBackwardResidueKernel_eq_one {J : Type*} [Fintype J]
    (d : ℕ) (hd : 0 < d) {γ r a : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) (ha : a ≤ 3/4)
    (m : J → ℕ) (hm : ∀ j, 0 < m j) (c : J → ℂ) :
    fredholmPlusDet volume (acqBackwardResidueKernel d γ r a m c) = 1 := by
  unfold fredholmPlusDet
  rw [tsum_eq_single 0]
  · simp [fredholmPlusTerm,Matrix.det_isEmpty,integral_const,measureReal_def,Measure.pi_empty_univ]
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ k => exact fredholmPlusTerm_acqBackwardResidueKernel_eq_zero d hd hγ hr ha m hm c k

end HalfSpaceKPZ.Polymer
