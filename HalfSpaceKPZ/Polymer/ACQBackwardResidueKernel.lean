module

public import HalfSpaceKPZ.Polymer.ACQBackwardMellinRatio
import HalfSpaceKPZ.Polymer.VerticalCauchyProjection

/-! # Kernels from the crossed backward sine poles -/

public section

open Complex Finset MeasureTheory

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def backwardOppositePoint (t : ℝ) : ℂ := (1/2:ℂ)+(t:ℂ)*I

@[simp] theorem backwardOppositePoint_re (t : ℝ) : (backwardOppositePoint t).re = 1/2 := by
  simp [backwardOppositePoint,Complex.add_re,Complex.mul_re]

/-- The contribution of the crossed sine pole of offset m, in real-height
coordinates and with the positive Fredholm determinant convention. -/
@[expose] noncomputable def backwardSineResidueKernel (d m : ℕ) (γ r : ℝ) (t' t : ℝ) : ℂ :=
  ((2*(Real.pi:ℂ))⁻¹ * (-1:ℂ)^m) * backwardMellinRatio d m γ r (backwardOppositePoint t) /
    (backwardOppositePoint t' - backwardOppositePoint t + (m:ℂ))

/-- The finite sum of crossed sine residues. -/
@[expose] noncomputable def backwardSineResidueSum (d J : ℕ) (γ r : ℝ) (t' t : ℝ) : ℂ :=
  ∑ j ∈ range J, backwardSineResidueKernel d (j+1) γ r t' t

theorem norm_backwardSineResidueKernel_denominator_ge (m : ℕ) (t' t : ℝ) :
    (m:ℝ) ≤ ‖backwardOppositePoint t' - backwardOppositePoint t + (m:ℂ)‖ := by
  have h := Complex.abs_re_le_norm (backwardOppositePoint t' - backwardOppositePoint t + (m:ℂ))
  simpa only [Complex.add_re,Complex.sub_re,backwardOppositePoint_re,sub_self,zero_add,
    Complex.natCast_re,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using h

theorem continuous_backwardSineResidueKernel (d m : ℕ) {γ r : ℝ}
    (hγ : (1/2:ℝ) < γ) (hm : 0 < m) :
    Continuous (Function.uncurry (backwardSineResidueKernel d m γ r)) := by
  have hw : Continuous backwardOppositePoint := by unfold backwardOppositePoint; fun_prop
  have hR : Continuous (fun t : ℝ ↦ backwardMellinRatio d m γ r (backwardOppositePoint t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (analyticAt_backwardMellinRatio d m γ r (by rw [backwardOppositePoint_re]; norm_num)
      (by rwa [backwardOppositePoint_re])).continuousAt.comp hw.continuousAt
  apply Continuous.div (continuous_const.mul (hR.comp continuous_snd))
    (((hw.comp continuous_fst).sub (hw.comp continuous_snd)).add continuous_const)
  intro p he
  have h := norm_backwardSineResidueKernel_denominator_ge m p.1 p.2
  change backwardOppositePoint p.1 - backwardOppositePoint p.2 + (m:ℂ) = 0 at he
  rw [he,norm_zero] at h
  exact (not_le_of_gt (Nat.cast_pos.mpr hm)) h

theorem continuous_backwardSineResidueSum (d J : ℕ) {γ r : ℝ} (hγ : (1/2:ℝ) < γ) :
    Continuous (Function.uncurry (backwardSineResidueSum d J γ r)) :=
  continuous_finsetSum (range J) (fun j _ ↦ continuous_backwardSineResidueKernel d (j+1) (r := r) hγ (by omega))


/-- A real gap to the two columns of poles bounds each backwards factor
uniformly on a left half-plane. -/
theorem norm_backwardMellinRatio_le_of_re_le (d m : ℕ) {a γ r : ℝ}
    (ha : a < 1) (hγ : a < γ) {z : ℂ} (hz : z.re ≤ a) :
    ‖backwardMellinRatio d m γ r z‖ ≤ |r|^m*(((1-a)⁻¹*(γ-a)⁻¹)^d)^m := by
  have hInv (p : ℝ) (hp : a < p) : ‖(z-(p:ℂ))⁻¹‖ ≤ (p-a)⁻¹ := by
    rw [norm_inv]
    have h := Complex.abs_re_le_norm (z-(p:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    exact inv_anti₀ (sub_pos.mpr hp)
      ((show p-a ≤ -(z.re-p) by linarith).trans ((neg_le_abs _).trans h))
  rw [backwardMellinRatio,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_prod]
  simp_rw [norm_pow]
  rw [← show (∏ _ ∈ range m, (((1-a)⁻¹*(γ-a)⁻¹)^d)) = (((1-a)⁻¹*(γ-a)⁻¹)^d)^m by simp]
  gcongr with j hj
  have h₁ := hInv ((j+1:ℕ):ℝ) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₂ := hInv (γ+(j:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [mul_inv,norm_mul]
  apply mul_le_mul
  · rw [Complex.ofReal_natCast] at h₁
    exact h₁.trans (inv_anti₀ (sub_pos.mpr ha) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]))
  · rw [show (γ:ℂ)+(j:ℂ)-z = -(z-((γ+(j:ℝ):ℝ):ℂ)) by push_cast; ring,inv_neg,norm_neg]
    exact h₂.trans (inv_anti₀ (sub_pos.mpr hγ) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  · positivity
  · positivity

theorem integrable_backwardMellinRatio (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    {γ r : ℝ} (hγ : 1 ≤ γ) :
    Integrable (fun t : ℝ ↦ backwardMellinRatio d m γ r (backwardOppositePoint t)) := by
  let P (z : ℂ) := ((z-1)*((γ:ℂ)-z))⁻¹
  let a : ℝ := 1/2
  let B := |r|^m*(((1-a)⁻¹*(γ-a)⁻¹)^d)^(m-1)
  have hCont : Continuous (fun t : ℝ ↦ backwardMellinRatio d m γ r (backwardOppositePoint t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ha : (backwardOppositePoint t).re < 1 := by rw [backwardOppositePoint_re]; norm_num
    have hγt : (backwardOppositePoint t).re < γ := by rw [backwardOppositePoint_re]; linarith
    exact (analyticAt_backwardMellinRatio d m γ r ha hγt).continuousAt.comp'
      (f := backwardOppositePoint) (by unfold backwardOppositePoint; fun_prop)
  let E (t : ℝ) : ℝ := ((1/2:ℝ)^2+t^2)⁻¹
  have hE : Integrable E := by
    simpa only [sub_zero] using integrable_inv_sq_shift (by norm_num : 0 < (1/2:ℝ)) 0
  have hFirst (t : ℝ) : ‖P (backwardOppositePoint t)‖ ≤ E t := by
    let z := backwardOppositePoint t
    have hz (t : ℝ) : backwardOppositePoint t = ((1/2:ℝ):ℂ)+(t:ℂ)*I := by
      norm_num [backwardOppositePoint]
    have h₁ : ‖z-1‖^2 = (1/2:ℝ)^2+t^2 := by
      dsimp only [z]
      rw [hz]
      rw [norm_vertical_sub]
      simp only [Complex.one_re,Complex.one_im,sub_zero]
      ring
    have h₂ : (1/2:ℝ)^2+t^2 ≤ ‖((γ:ℂ)-z)‖^2 := by
      rw [show (γ:ℂ)-z = -(z-(γ:ℂ)) by ring,norm_neg]
      dsimp only [z]
      rw [hz]
      rw [norm_vertical_sub]
      simp only [Complex.ofReal_re,Complex.ofReal_im,sub_zero]
      nlinarith [sq_nonneg (γ-1)]
    have hN : ‖z-1‖ ≤ ‖(γ:ℂ)-z‖ := by nlinarith [norm_nonneg (z-1),norm_nonneg ((γ:ℂ)-z)]
    dsimp only [P,E]
    rw [norm_inv,norm_mul]
    exact inv_anti₀ (by positivity) (by
      rw [← h₁,pow_two]
      gcongr)
  refine ((hE.const_mul ((4:ℝ)^(d-1)*B))).mono' hCont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  let z := backwardOppositePoint t
  have hE₄ : E t ≤ 4 := by unfold E; exact (inv_anti₀ (by norm_num : (0:ℝ)<(1/2)^2)
    (le_add_of_nonneg_right (sq_nonneg t))).trans_eq (by norm_num)
  have hP (j : ℕ) : ‖(((z-((j+1:ℕ):ℂ))*((γ:ℂ)+(j:ℂ)-z))⁻¹)‖ ≤ (1-a)⁻¹*(γ-a)⁻¹ := by
    have hInv (q : ℝ) (hq : a < q) : ‖(z-(q:ℂ))⁻¹‖ ≤ (q-a)⁻¹ := by
      rw [norm_inv]
      have h := Complex.abs_re_le_norm (z-(q:ℂ))
      rw [Complex.sub_re,Complex.ofReal_re,show z.re=a from backwardOppositePoint_re t] at h
      exact inv_anti₀ (sub_pos.mpr hq) ((show q-a ≤ |a-q| by simpa [abs_sub_comm a q] using (le_abs_self (q-a))).trans h)
    have hj := Nat.cast_nonneg (α := ℝ) j
    have h₁ := hInv ((j+1:ℕ):ℝ) (by push_cast; unfold a; linarith)
    have h₂ := hInv (γ+(j:ℝ)) (by unfold a; linarith)
    rw [Complex.ofReal_natCast] at h₁
    rw [mul_inv,norm_mul]
    refine mul_le_mul (h₁.trans (inv_anti₀ (by unfold a; norm_num) (by push_cast; linarith))) ?_
      (norm_nonneg _) (by unfold a; positivity)
    rw [show (γ:ℂ)+(j:ℂ)-z = -(z-((γ+(j:ℝ):ℝ):ℂ)) by push_cast; ring,inv_neg,norm_neg]
    exact h₂.trans (inv_anti₀ (by unfold a; linarith) (by linarith))
  cases m with
  | zero => omega
  | succ m =>
    change ‖backwardMellinRatio d (m+1) γ r z‖ ≤ ((4:ℝ)^(d-1)*B)*E t
    simp only [backwardMellinRatio,norm_mul,norm_prod,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      Finset.prod_range_succ']
    simp only [Nat.zero_add,Nat.cast_one,Nat.cast_zero,add_zero]
    change |r|^(m+1) * ((∏ i ∈ range m, ‖(((z-((i+1+1:ℕ):ℂ))*((γ:ℂ)+((i+1:ℕ):ℂ)-z))⁻¹)‖^d) *
      ‖P z‖^d) ≤ (4^(d-1)*B)*E t
    have hProd :
        (∏ i ∈ range m, ‖(((z-((i+1+1:ℕ):ℂ))*((γ:ℂ)+((i+1:ℕ):ℂ)-z))⁻¹)‖^d)
          ≤ (((1-a)⁻¹*(γ-a)⁻¹)^d)^m := by
      simpa only [Finset.prod_const,Finset.card_range] using
        Finset.prod_le_prod₀ (s := range m) (fun _ _ ↦ by positivity) fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hP (i+1)) d
    have hPd : ‖P z‖^d ≤ E t*4^(d-1) := by
      rw [← Nat.sub_add_cancel (Nat.one_le_of_lt hd),pow_succ,Nat.add_sub_cancel]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hFirst t).trans hE₄) _) (hFirst t)
        (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    calc
      _ ≤ |r|^(m+1)*((((1-a)⁻¹*(γ-a)⁻¹)^d)^m*(E t*4^(d-1))) := by
        have : 0 ≤ γ-a := by unfold a; linarith
        have : 0 ≤ 1-a := by unfold a; norm_num
        gcongr
      _ = _ := by unfold B; simp only [Nat.add_sub_cancel]; ring


/-- A fixed crossed sine residue has an integrable column majorant. -/
theorem exists_backwardSineResidueKernel_envelope (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    {γ r : ℝ} (hγ : 1 ≤ γ) :
    ∃ E : ℝ → ℝ, Integrable E ∧ (∀ t, 0 ≤ E t) ∧
      ∀ t' t, ‖backwardSineResidueKernel d m γ r t' t‖ ≤ E t := by
  let C := ‖(2*(Real.pi:ℂ))⁻¹ * (-1:ℂ)^m‖
  refine ⟨fun t ↦ C*‖backwardMellinRatio d m γ r (backwardOppositePoint t)‖*(m:ℝ)⁻¹,
    (((integrable_backwardMellinRatio d m hd hm hγ (r := r)).norm.const_mul C).mul_const _),
    fun _ ↦ by positivity,?_⟩
  intro t' t
  unfold backwardSineResidueKernel
  rw [norm_div,norm_mul,div_eq_mul_inv]
  have h := inv_anti₀ (Nat.cast_pos.mpr hm) (norm_backwardSineResidueKernel_denominator_ge m t' t)
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem exists_backwardSineResidueSum_envelope (d J : ℕ) (hd : 0 < d) {γ r : ℝ} (hγ : 1 ≤ γ) :
    ∃ E : ℝ → ℝ, Integrable E ∧ (∀ t, 0 ≤ E t) ∧
      ∀ t' t, ‖backwardSineResidueSum d J γ r t' t‖ ≤ E t := by
  choose E hE hE₀ hBound using fun j : ℕ ↦
    exists_backwardSineResidueKernel_envelope d (j+1) hd (by omega) hγ (r := r)
  refine ⟨fun t ↦ ∑ j ∈ range J, E j t,integrable_finsetSum _ (fun j _ ↦ hE j),
    fun _ ↦ sum_nonneg (fun j _ ↦ hE₀ j _),fun t' t ↦ ?_⟩
  unfold backwardSineResidueSum
  exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ ↦ hBound j _ _))

end HalfSpaceKPZ.Polymer
