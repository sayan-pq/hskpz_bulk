module

public import HalfSpaceKPZ.Polymer.NoncollidingOUSemigroup
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathMarkov

import Mathlib.Data.Fin.Tuple.Sort

/-! # Refining a homogeneous OU interval preserves its endpoint law -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Preorder Set Finset
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem det_vandermonde_pos {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun _ hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

private theorem sign_mul_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((σ.sign : ℤ) : ℝ) * ((σ.sign : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]

theorem noncollidingOUTransitionDensity_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {x y : Fin n → ℝ} (hx : Function.Injective x) (hy : Function.Injective y) :
    0 < noncollidingOUTransitionDensity r x y := by
  let σ := Tuple.sort x
  let τ := Tuple.sort y
  let A := Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)
  have hsx : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hsy : StrictMono (y ∘ τ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp τ.injective)
  have hA : (A.submatrix σ τ).det = ((σ.sign : ℤ) : ℝ)*(((τ.sign : ℤ) : ℝ)*A.det) := by
    change ((A.submatrix id τ).submatrix σ id).det = _
    rw [Matrix.det_permute,Matrix.det_permute']
  have hp := mul_pos (mul_pos (det_ornsteinUhlenbeckKernel_pos hr hr₁ (x ∘ σ) (y ∘ τ) hsx hsy)
    (det_vandermonde_pos _ hsy)) (det_vandermonde_pos _ hsx)
  change 0 < (A.submatrix σ τ).det*((Matrix.vandermonde y).submatrix τ id).det*
    ((Matrix.vandermonde x).submatrix σ id).det at hp
  rw [hA,Matrix.det_permute,Matrix.det_permute] at hp
  have he : ((σ.sign : ℤ) : ℝ)*(((τ.sign : ℤ) : ℝ)*A.det)*
      (((τ.sign : ℤ) : ℝ)*(Matrix.vandermonde y).det)*(((σ.sign : ℤ) : ℝ)*(Matrix.vandermonde x).det) =
      A.det*(Matrix.vandermonde y).det*(Matrix.vandermonde x).det := by
    calc
      _ = (((σ.sign : ℤ) : ℝ)*((σ.sign : ℤ) : ℝ))*(((τ.sign : ℤ) : ℝ)*((τ.sign : ℤ) : ℝ))*
        (A.det*(Matrix.vandermonde y).det*(Matrix.vandermonde x).det) := by ring
      _ = _ := by rw [sign_mul_sign,sign_mul_sign,one_mul,one_mul]
  rw [he] at hp
  unfold noncollidingOUTransitionDensity
  exact div_pos hp (mul_pos (by positivity) (mul_pos (sq_pos_of_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx)) (Finset.prod_pos fun j _ ↦ pow_pos hr _)))

private theorem noncollidingOUTransitionDensity_eq_zero_of_noninjective_right {n : ℕ}
    (r : ℝ) (x y : Fin n → ℝ) (hy : ¬ Function.Injective y) :
    noncollidingOUTransitionDensity r x y = 0 := by
  have hV : (Matrix.vandermonde y).det = 0 :=
    not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hy)
  simp [noncollidingOUTransitionDensity,hV]

private theorem lintegral_noncollidingOUTransitionDensity_mul {n : ℕ} {r s : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1)
    (x y : Fin n → ℝ) (hx : Function.Injective x) :
    (∫⁻ z, ENNReal.ofReal (noncollidingOUTransitionDensity r x z) *
        ENNReal.ofReal (noncollidingOUTransitionDensity s z y) ∂(Measure.pi fun _ ↦ volume)) =
      ENNReal.ofReal (noncollidingOUTransitionDensity (r*s) x y) := by
  by_cases hy : Function.Injective y
  · have h := integral_noncollidingOUTransitionDensity_mul hr hr₁ hs hs₁ x y
    have hp := noncollidingOUTransitionDensity_pos (mul_pos hr hs)
      ((mul_le_of_le_one_left hs.le hr₁.le).trans_lt hs₁) hx hy
    have hi : Integrable (fun z ↦ noncollidingOUTransitionDensity r x z *
        noncollidingOUTransitionDensity s z y) (Measure.pi fun _ ↦ volume) := by
      by_contra hni
      rw [integral_undef hni] at h
      exact hp.ne' h.symm
    rw [← h,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z ↦ mul_nonneg
      (noncollidingOUTransitionDensity_nonneg hr hr₁ x z) (noncollidingOUTransitionDensity_nonneg hs hs₁ z y))]
    apply lintegral_congr
    intro z
    rw [ENNReal.ofReal_mul (noncollidingOUTransitionDensity_nonneg hr hr₁ x z)]
  · simp_rw [noncollidingOUTransitionDensity_eq_zero_of_noninjective_right _ _ y hy,
      ENNReal.ofReal_zero,mul_zero,lintegral_zero]

private theorem measurable_noncollidingOUTransitionDensity_ofReal_section {n : ℕ}
    (r : ℝ) (x : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ ↦ ENNReal.ofReal (noncollidingOUTransitionDensity r x y)) := by
  have mP : Measurable (fun y : Fin n → ℝ ↦ (x,y)) := measurable_const.prodMk measurable_id
  have mT := measurable_noncollidingOUTransitionDensity n r
  exact (mT.comp mP).ennreal_ofReal

private theorem ae_injective_noncollidingOUTransition {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    ∀ᵐ y ∂noncollidingOUTransition r x, Function.Injective y := by
  unfold noncollidingOUTransition
  apply (ae_withDensity_iff (measurable_noncollidingOUTransitionDensity_ofReal_section r x)).2
  exact ae_of_all _ fun y hy ↦ by
    by_contra hn
    exact hy (by
      rw [noncollidingOUTransitionDensity_eq_zero_of_noninjective_right r x y hn,ENNReal.ofReal_zero])

set_option maxHeartbeats 300000 in
/-- Composing two labelled OU kernels multiplies their correlations. -/
theorem noncollidingOUKernel_comp {n : ℕ} {r s : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1) :
    noncollidingOUKernel n s ∘ₖ noncollidingOUKernel n r = noncollidingOUKernel n (r*s) := by
  have hKr : IsMarkovKernel (noncollidingOUKernel n r) := isMarkovKernel_noncollidingOUKernel n hr hr₁
  have hKs : IsMarkovKernel (noncollidingOUKernel n s) := isMarkovKernel_noncollidingOUKernel n hs hs₁
  ext x : 1
  by_cases hx : Function.Injective x
  · apply Measure.ext_of_lintegral
    intro f mf
    rw [Kernel.lintegral_comp _ _ _ mf,noncollidingOUKernel_apply_of_injective r x hx,
      noncollidingOUKernel_apply_of_injective (r*s) x hx]
    let X := Fin n → ℝ
    let ν : Measure X := Measure.pi fun _ ↦ volume
    let R (z : X) := ENNReal.ofReal (noncollidingOUTransitionDensity r x z)
    let S (p : X × X) := ENNReal.ofReal (noncollidingOUTransitionDensity s p.1 p.2)
    let U (y : X) := ENNReal.ofReal (noncollidingOUTransitionDensity (r*s) x y)
    have mR : Measurable R := measurable_noncollidingOUTransitionDensity_ofReal_section r x
    have mS : Measurable S := (measurable_noncollidingOUTransitionDensity n s).ennreal_ofReal
    have mU : Measurable U := measurable_noncollidingOUTransitionDensity_ofReal_section (r*s) x
    have mSL (z : X) : Measurable (fun y : X ↦ S (z,y)) :=
      measurable_noncollidingOUTransitionDensity_ofReal_section s z
    have hIn : (fun z ↦ ∫⁻ y, f y ∂noncollidingOUKernel n s z) =ᵐ[noncollidingOUTransition r x]
        fun z ↦ ∫⁻ y, S (z,y)*f y ∂ν := by
      filter_upwards [ae_injective_noncollidingOUTransition r x] with z hz
      rw [show noncollidingOUKernel n s z = ν.withDensity (fun y ↦ S (z,y)) from
        noncollidingOUKernel_apply_of_injective s z hz]
      exact lintegral_withDensity_eq_lintegral_mul ν (mSL z) mf
    rw [lintegral_congr_ae hIn]
    change (∫⁻ z, (∫⁻ y, S (z,y)*f y ∂ν) ∂ν.withDensity R) = ∫⁻ y, f y ∂ν.withDensity U
    have mIn : Measurable (fun z : X ↦ ∫⁻ y, S (z,y)*f y ∂ν) :=
      (mS.mul (mf.comp measurable_snd)).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul ν mR mIn,lintegral_withDensity_eq_lintegral_mul ν mU mf]
    calc
      _ = ∫⁻ z, ∫⁻ y, R z*S (z,y)*f y ∂ν ∂ν := by
        apply lintegral_congr
        intro z
        change R z*(∫⁻ y, S (z,y)*f y ∂ν) = _
        have mFz : Measurable (fun y : X ↦ S (z,y)*f y) := (mSL z).mul mf
        rw [← lintegral_const_mul _ mFz]
        simp_rw [mul_assoc]
      _ = ∫⁻ y, ∫⁻ z, R z*S (z,y)*f y ∂ν ∂ν :=
        lintegral_lintegral_swap (((mR.comp measurable_fst).mul mS).mul (mf.comp measurable_snd)).aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro y
        have mRS : Measurable (fun z : X ↦ R z*S (z,y)) := mR.mul (mS.comp measurable_prodMk_right)
        rw [lintegral_mul_const _ mRS]
        change _ = U y*f y
        rw [show (∫⁻ z, R z*S (z,y) ∂ν) = U y from
          lintegral_noncollidingOUTransitionDensity_mul hr hr₁ hs hs₁ x y hx]
  · rw [Kernel.comp_apply,noncollidingOUKernel_apply_of_noninjective r x hx,
      noncollidingOUKernel_apply_of_noninjective (r*s) x hx,
      Measure.dirac_bind (noncollidingOUKernel n s).measurable,noncollidingOUKernel_apply_of_noninjective s x hx]

/-- The correlation across `m` successive OU steps starting at time `a`. -/
@[expose] def noncollidingOUIntervalCorrelation (r : ℕ → Ioo (0:ℝ) 1) (a m : ℕ) : ℝ :=
  ∏ i ∈ range m, (r (a+i) : ℝ)

theorem noncollidingOUIntervalCorrelation_pos (r : ℕ → Ioo (0:ℝ) 1) (a m : ℕ) :
    0 < noncollidingOUIntervalCorrelation r a m :=
  Finset.prod_pos fun i _ ↦ (r (a+i)).property.1

theorem noncollidingOUIntervalCorrelation_lt_one (r : ℕ → Ioo (0:ℝ) 1) (a m : ℕ) :
    noncollidingOUIntervalCorrelation r a (m+1) < 1 := by
  have h : noncollidingOUIntervalCorrelation r a m ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (r (a+i)).property.1.le) (fun i _ ↦ (r (a+i)).property.2.le)
  unfold noncollidingOUIntervalCorrelation
  rw [Finset.prod_range_succ]
  exact (mul_le_of_le_one_left (r (a+m)).property.1.le h).trans_lt (r (a+m)).property.2

/-- The distribution of a later observation given a prefix is obtained
by multiplying the correlations of all intervening transitions. -/
theorem lintegral_noncollidingOUChain_interval {n : ℕ} (r : ℕ → Ioo (0:ℝ) 1) (a m : ℕ)
    {f : (↥(Finset.Iic a) → Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f (frestrictLe a x,x (a+m+1)) ∂noncollidingOUChain n r) =
      ∫⁻ x, ∫⁻ y, f (frestrictLe a x,y)
        ∂noncollidingOUKernel n (noncollidingOUIntervalCorrelation r a (m+1)) (x a)
        ∂noncollidingOUChain n r := by
  induction m generalizing f with
  | zero =>
    simpa [noncollidingOUIntervalCorrelation] using lintegral_noncollidingOUChain_prefix_step r a mf
  | succ m ih =>
    let X := Fin n → ℝ
    let μ := noncollidingOUChain n r
    let j := a+m+1
    let K := noncollidingOUKernel n (r j)
    let B := noncollidingOUKernel n (noncollidingOUIntervalCorrelation r a (m+1))
    let A := ↥(Finset.Iic a) → X
    let : MeasurableSpace A := by unfold A X; infer_instance
    let F (p : (↥(Finset.Iic j) → X) × X) :=
      f (frestrictLe₂ (π := fun _ : ℕ ↦ X) (show a ≤ j by dsimp [j]; omega) p.1,p.2)
    have mF : Measurable F := mf.comp
      (((measurable_frestrictLe₂ (X := fun _ : ℕ ↦ X) _).comp measurable_fst).prodMk measurable_snd)
    have hK : IsMarkovKernel K := isMarkovKernel_noncollidingOUKernel n (r j).property.1 (r j).property.2
    have hB : IsMarkovKernel B := isMarkovKernel_noncollidingOUKernel n
      (noncollidingOUIntervalCorrelation_pos r a (m+1)) (noncollidingOUIntervalCorrelation_lt_one r a m)
    let G (p : A × X) := ∫⁻ z, f (p.1,z) ∂K p.2
    have mG : Measurable G := by
      let η : Kernel (A × X) X := K.comap (Prod.snd : A × X → X) measurable_snd
      have m : Measurable (fun q : (A × X) × X ↦ f (q.1.1,q.2)) :=
        mf.comp (measurable_fst.fst.prodMk measurable_snd)
      exact m.lintegral_kernel_prod_right' (κ := η)
    have hStep := lintegral_noncollidingOUChain_prefix_step r j mF
    change (∫⁻ x, f (frestrictLe a x,x (j+1)) ∂μ) =
      ∫⁻ x, G (frestrictLe a x,x j) ∂μ at hStep
    have hIH := ih mG
    change (∫⁻ x, G (frestrictLe a x,x j) ∂μ) =
      ∫⁻ x, ∫⁻ y, G (frestrictLe a x,y) ∂B (x a) ∂μ at hIH
    change (∫⁻ x, f (frestrictLe a x,x (j+1)) ∂μ) = _
    rw [hStep,hIH]
    apply lintegral_congr
    intro x
    have mFx : Measurable (fun y : X ↦ f (frestrictLe a x,y)) :=
      mf.comp measurable_prodMk_left
    change (∫⁻ y, (∫⁻ z, f (frestrictLe a x,z) ∂K y) ∂B (x a)) = _
    rw [← Kernel.lintegral_comp K B (x a) mFx]
    have hComp : K ∘ₖ B = noncollidingOUKernel n (noncollidingOUIntervalCorrelation r a (m+1+1)) := by
      unfold K B
      rw [noncollidingOUKernel_comp (noncollidingOUIntervalCorrelation_pos r a (m+1))
        (noncollidingOUIntervalCorrelation_lt_one r a m) (r j).property.1 (r j).property.2]
      have hInt : noncollidingOUIntervalCorrelation r a (m+1+1) =
          noncollidingOUIntervalCorrelation r a (m+1) * (r j : ℝ) := by
        unfold noncollidingOUIntervalCorrelation
        rw [Finset.prod_range_succ]
        simp only [j,Nat.add_assoc]
      rw [hInt]
    rw [hComp]

/-- The first and later configurations of a homogeneous chain have the
stationary one-step law with the correlation raised to the number of steps. -/
theorem noncollidingOUChain_map_endpoint_pair (n : ℕ) (ρ : Ioo (0:ℝ) 1) (m : ℕ) :
    (noncollidingOUChain n (fun _ ↦ ρ)).map (fun x ↦ (x 0,x (m+1))) =
      noncollidingOUStationaryLaw n ⊗ₘ noncollidingOUKernel n ((ρ:ℝ)^(m+1)) := by
  have hρp : 0 < (ρ:ℝ)^(m+1) := pow_pos ρ.property.1 _
  have hρ₁ : (ρ:ℝ)^(m+1) < 1 := pow_lt_one₀ ρ.property.1.le ρ.property.2 (by omega)
  have hK := isMarkovKernel_noncollidingOUKernel n hρp hρ₁
  let r : ℕ → Ioo (0:ℝ) 1 := fun _ ↦ ρ
  let K := noncollidingOUKernel n ((ρ:ℝ)^(m+1))
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf ((measurable_pi_apply 0).prodMk (measurable_pi_apply (m+1))),
    Measure.lintegral_compProd mf]
  let G (p : (↥(Finset.Iic (0:ℕ)) → Fin n → ℝ) × (Fin n → ℝ)) :=
    f (p.1 ⟨0,Finset.mem_Iic.mpr le_rfl⟩,p.2)
  have mG : Measurable G := mf.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have h := lintegral_noncollidingOUChain_interval r 0 m mG
  have hρm : noncollidingOUIntervalCorrelation r 0 (m+1) = ((ρ:ℝ)^(m+1)) := by
    simp [r,noncollidingOUIntervalCorrelation]
  rw [hρm] at h
  simp only [Nat.zero_add] at h
  change (∫⁻ x, f (x 0,x (m+1)) ∂noncollidingOUChain n r) =
    ∫⁻ x, ∫⁻ y, f (x 0,y) ∂K (x 0) ∂noncollidingOUChain n r at h
  rw [h]
  let H (x : Fin n → ℝ) := ∫⁻ y, f (x,y) ∂K x
  have mH : Measurable H := mf.lintegral_kernel_prod_right'
  change (∫⁻ x, H (x 0) ∂noncollidingOUChain n r) = ∫⁻ x, H x ∂noncollidingOUStationaryLaw n
  rw [← lintegral_map mH (measurable_pi_apply 0),noncollidingOUChain_map_eval]

end HalfSpaceKPZ.Polymer
