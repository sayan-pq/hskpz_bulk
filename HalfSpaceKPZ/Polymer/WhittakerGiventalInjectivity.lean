module

public import HalfSpaceKPZ.Polymer.SignedLaplaceCapping
public import HalfSpaceKPZ.Polymer.WhittakerGiventalPatternBounds
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Injectivity of a Givental rank link with the southeast point fixed -/

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem ae_eq_zero_of_setIntegral_rectangles {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} {f : (ι → ℝ) → ℂ} (hf : Integrable f μ)
    (hRects : ∀ S : ι → Set ℝ, (∀ i, MeasurableSet (S i)) →
      (∫ x in Set.pi Set.univ S, f x ∂μ) = 0) : f =ᵐ[μ] 0 := by
  let C : Set (Set (ι → ℝ)) := Set.pi Set.univ '' Set.pi Set.univ fun _ : ι ↦ {s : Set ℝ | MeasurableSet s}
  have hGen : (inferInstance : MeasurableSpace (ι → ℝ)) = MeasurableSpace.generateFrom C :=
    generateFrom_pi.symm
  have hPi : IsPiSystem C := isPiSystem_pi
  have hV : μ.withDensityᵥ f = 0 := by
    refine VectorMeasure.ext_of_generateFrom C ?_ hGen hPi ?_
    · rintro s ⟨S,hS,rfl⟩
      have hSM (i : ι) : MeasurableSet (S i) := hS i (Set.mem_univ i)
      rw [withDensityᵥ_apply hf (MeasurableSet.pi Set.countable_univ fun i _ ↦ hSM i),
        zero_apply,hRects S hSM]
    · rw [withDensityᵥ_apply hf MeasurableSet.univ,zero_apply]
      simpa only [Set.pi_univ] using hRects (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  rw [← withDensityᵥ_apply hf hs,hV,zero_apply]

/-- The zero-character Givental link with terminal coordinate fixed,
parametrized by the positive reciprocal lower coordinates. -/
@[expose] noncomputable def grskGiventalRankKernel {n : ℕ} (s : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, exp (-c i*exp (x i)-exp (-(Fin.snoc (α := fun _ ↦ ℝ) x s) i.succ)/c i)

/-- The rank-link characteristic at zero spectrum in native log coordinates. -/
theorem grskGiventalRankKernel_exp_neg {n : ℕ} (s : ℝ) (y x : Fin n → ℝ) :
    grskGiventalRankKernel s (fun i ↦ exp (-y i)) x = exp (-grskGiventalLogEnergy (Fin.snoc (α := fun _ ↦ ℝ) x s) y) := by
  unfold grskGiventalRankKernel grskGiventalLogEnergy
  rw [← exp_sum,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Fin.snoc_castSucc,exp_sub,exp_neg,div_eq_mul_inv,inv_inv]
  ring

private theorem measurable_grskGiventalRankKernel {n : ℕ} (s : ℝ) (c : Fin n → ℝ) :
    Measurable (grskGiventalRankKernel s c) := by
  have he (i : Fin (n+1)) : Measurable (fun x : Fin n → ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) x s) i) := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_const
    | cast i => simp only [Fin.snoc_castSucc]; exact measurable_pi_apply i
  unfold grskGiventalRankKernel
  exact Finset.measurable_prod _ fun i _ ↦ (((measurable_pi_apply i).exp.const_mul _).sub
    ((he i.succ).neg.exp.div_const _)).exp

private theorem rankLinkWeight_integrable {n : ℕ} {μ : Measure (Fin n → ℝ)} {H : (Fin n → ℝ) → ℂ}
    {s : ℝ} {c : Fin n → ℝ} (hH : Integrable (fun x ↦ H x*(grskGiventalRankKernel s c x:ℂ)) μ)
    {φ : Fin (n+1) → ℝ → ℝ} (mφ : ∀ i, Measurable (φ i)) (hφ : ∀ i a, |φ i a| ≤ 1) :
    Integrable (fun x ↦ H x*(grskGiventalRankKernel s c x:ℂ)*
      ((∏ i, φ i ((Fin.snoc (α := fun _ ↦ ℝ) x s) i) : ℝ):ℂ)) μ := by
  have he (i : Fin (n+1)) : Measurable (fun x : Fin n → ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) x s) i) := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_const
    | cast i => simp only [Fin.snoc_castSucc]; exact measurable_pi_apply i
  have hProd : Measurable (fun x : Fin n → ℝ ↦ ∏ i, φ i ((Fin.snoc (α := fun _ ↦ ℝ) x s) i)) :=
    Finset.measurable_prod _ fun i _ ↦ (mφ i).comp (he i)
  have mPC : Measurable (fun x : Fin n → ℝ ↦ ((∏ i, φ i ((Fin.snoc (α := fun _ ↦ ℝ) x s) i) : ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hProd
  refine hH.norm.mono' (hH.aestronglyMeasurable.mul
    mPC.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul _ (((∏ i, φ i ((Fin.snoc (α := fun _ ↦ ℝ) x s) i)):ℝ):ℂ),Complex.norm_real,Real.norm_eq_abs,abs_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have h : (∏ i : Fin (n+1), |φ i ((Fin.snoc (α := fun _ ↦ ℝ) x s) i)|) ≤ ∏ _ : Fin (n+1), (1:ℝ) :=
    prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hφ i _)
  simpa only [prod_const_one] using h

private theorem rankLinkKernel_update {n : ℕ} (s : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (hi : c i = 1) (m : ℕ) :
    grskGiventalRankKernel s (Function.update c i (1+(m:ℝ))) x *
      exp (-(1-(1+(m:ℝ))⁻¹)*exp (-(Fin.snoc (α := fun _ ↦ ℝ) x s) i.succ)) =
      grskGiventalRankKernel s c x*exp (-(m:ℝ)*exp (x i)) := by
  let z := exp (-(Fin.snoc (α := fun _ ↦ ℝ) x s) i.succ)
  let E (j : Fin n) := exp (-c j*exp (x j)-exp (-(Fin.snoc (α := fun _ ↦ ℝ) x s) j.succ)/c j)
  have hE : (fun j : Fin n ↦ exp (-(Function.update c i (1+(m:ℝ))) j*exp (x j)-
      exp (-(Fin.snoc (α := fun _ ↦ ℝ) x s) j.succ)/(Function.update c i (1+(m:ℝ))) j)) =
      Function.update E i (exp (-(1+(m:ℝ))*exp (x i)-z/(1+(m:ℝ)))) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [E,z]
    · simp [E,z,hj]
  unfold grskGiventalRankKernel
  rw [hE,prod_update_of_mem (mem_univ i),Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) E (mem_univ i)]
  have h : E i = exp (-exp (x i)-z) := by simp [E,z,hi]
  rw [h]
  rw [mul_right_comm _ (∏ j ∈ univ.erase i, E j),mul_right_comm _ (∏ j ∈ univ.erase i, E j),
    ← exp_add,← exp_add]
  congr 2
  rw [div_eq_mul_inv]
  ring

private theorem rankLinkTest_prod_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ → ℝ) (x : ι → ℝ) (i : ι) (v : ℝ → ℝ) :
    (∏ j, (Function.update φ i v) j (x j)) = v (x i)*∏ j ∈ Finset.univ.erase i, φ j (x j) := by
  have h : (fun j ↦ (Function.update φ i v) j (x j)) =
      Function.update (fun j ↦ φ j (x j)) i (v (x i)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [h,Finset.prod_update_of_mem (mem_univ i),Finset.sdiff_singleton_eq_erase]

/-- The zero-character Givental rank link has trivial kernel on physical
densities at a fixed southeast coordinate. Only parameters at least one
and absolute integrability of the stated integrals are needed. -/
theorem ae_eq_zero_of_grskGiventalRankKernel_integrals {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (s : ℝ) {H : (Fin n → ℝ) → ℂ} (mH : Measurable H)
    (hI : ∀ c : Fin n → ℝ, (∀ i, 1 ≤ c i) → Integrable (fun x ↦ H x*(grskGiventalRankKernel s c x:ℂ)) μ)
    (hZero : ∀ c : Fin n → ℝ, (∀ i, 1 ≤ c i) →
      (∫ x, H x*(grskGiventalRankKernel s c x:ℂ) ∂μ) = 0) : H =ᵐ[μ] 0 := by
  let X (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x s
  let P (l : ℕ) : Prop :=
    ∀ c : Fin n → ℝ, (∀ i, 1 ≤ c i) → (∀ i : Fin n, l ≤ i.val → c i = 1) →
    ∀ φ : Fin (n+1) → ℝ → ℝ, (∀ i, Measurable (φ i)) → (∀ i a, |φ i a| ≤ 1) →
      (∀ i : Fin (n+1), i.val < l → φ i = fun _ ↦ 1) →
      (∫ x, H x*(grskGiventalRankKernel s c x:ℂ)*((∏ i, φ i (X x i) : ℝ):ℂ) ∂μ) = 0
  have hBase : P n := by
    intro c hc _ φ _ _ hφ
    have he (x : Fin n → ℝ) : (∏ i, φ i (X x i)) = φ (Fin.last n) s := by
      rw [Fin.prod_univ_castSucc]
      simp only [X,Fin.snoc_castSucc,Fin.snoc_last,
        show ∀ i : Fin n, φ i.castSucc = fun _ ↦ (1:ℝ) from fun i ↦ hφ i.castSucc i.isLt,
        Finset.prod_const_one,one_mul]
    simp_rw [he]
    rw [integral_mul_const,hZero c hc,zero_mul]
  have hStep (l : ℕ) (hl : l < n) (ih : P (l+1)) : P l := by
    intro c hc hcT φ mφ hφ hφT
    let i : Fin n := ⟨l,hl⟩
    let j := i.castSucc
    let k := i.succ
    have hkj : k ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      simp only [j,k,Fin.val_succ,Fin.val_castSucc] at hh
      omega
    have hi : c i = 1 := hcT i (by rfl)
    let φ₀ := Function.update φ j (fun _ ↦ (1:ℝ))
    have mφ₀ (a : Fin (n+1)) : Measurable (φ₀ a) := by
      rcases eq_or_ne a j with rfl | ha
      · simpa only [φ₀,Function.update_self] using (measurable_const (a := (1:ℝ)))
      · simpa only [φ₀,Function.update_of_ne ha] using mφ a
    have hφ₀ (a : Fin (n+1)) (y : ℝ) : |φ₀ a y| ≤ 1 := by
      rcases eq_or_ne a j with rfl | ha
      · simp [φ₀]
      · simpa [φ₀,Function.update_of_ne ha] using hφ a y
    have hφ₀T (a : Fin (n+1)) (ha : a.val < l+1) : φ₀ a = fun _ ↦ 1 := by
      rcases eq_or_ne a j with rfl | ha'
      · simp [φ₀]
      · dsimp only [φ₀]
        rw [Function.update_of_ne ha']
        apply hφT
        have hn : a.val ≠ l := fun he ↦ ha' (Fin.ext he)
        omega
    let F (x : Fin n → ℝ) := H x*(grskGiventalRankKernel s c x:ℂ)*((∏ a, φ₀ a (X x a) : ℝ):ℂ)
    let Y (x : Fin n → ℝ) := exp (x i)
    have hF : Integrable F μ := rankLinkWeight_integrable (hI c hc) mφ₀ hφ₀
    have mY : Measurable Y := (measurable_pi_apply i).exp
    have mF : Measurable F := by
      have hm (a : Fin (n+1)) : Measurable (fun x ↦ X x a) := by
        induction a using Fin.lastCases with
        | last => dsimp only [X]; simp only [Fin.snoc_last]; exact measurable_const
        | cast a => dsimp only [X]; simp only [Fin.snoc_castSucc]; exact measurable_pi_apply a
      have hProd : Measurable (fun x : Fin n → ℝ ↦ ∏ a, φ₀ a (X x a)) :=
        Finset.measurable_prod _ fun a _ ↦ (mφ₀ a).comp (hm a)
      have hPC : Measurable (fun x : Fin n → ℝ ↦ ((∏ a, φ₀ a (X x a) : ℝ):ℂ)) :=
        Complex.continuous_ofReal.measurable.comp hProd
      exact (mH.mul (Complex.continuous_ofReal.measurable.comp (measurable_grskGiventalRankKernel s c))).mul hPC
    have hL (m : ℕ) : (∫ x, F x*(exp (-(m:ℝ)*Y x):ℂ) ∂μ) = 0 := by
      let c' := Function.update c i (1+(m:ℝ))
      let Q (y : ℝ) := exp (-(1-(1+(m:ℝ))⁻¹)*exp (-y))
      let φ' := Function.update φ₀ k (fun y ↦ φ₀ k y*Q y)
      have hm : 1 ≤ 1+(m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hArg : 0 ≤ 1-(1+(m:ℝ))⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hm)
      have hQ (y : ℝ) : |Q y| ≤ 1 := by
        rw [abs_of_nonneg (exp_nonneg _)]
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hArg) (exp_nonneg _))
      have mQ : Measurable Q := by unfold Q; fun_prop
      have hc' (a : Fin n) : 1 ≤ c' a := by
        rcases eq_or_ne a i with rfl | ha
        · simpa only [c',Function.update_self] using hm
        · simpa only [c',Function.update_of_ne ha] using hc a
      have hc'T (a : Fin n) (ha : l+1 ≤ a.val) : c' a = 1 := by
        have hn : a ≠ i := by
          intro he
          have h := congrArg Fin.val he
          change a.val = l at h
          omega
        dsimp only [c']
        rw [Function.update_of_ne hn]
        exact hcT a (by omega)
      have mφ' (a : Fin (n+1)) : Measurable (φ' a) := by
        rcases eq_or_ne a k with rfl | ha
        · simp only [φ',Function.update_self]
          exact (mφ₀ k).mul mQ
        · simpa only [φ',Function.update_of_ne ha] using mφ₀ a
      have hφ' (a : Fin (n+1)) (y : ℝ) : |φ' a y| ≤ 1 := by
        rcases eq_or_ne a k with rfl | ha
        · simp only [φ',Function.update_self,abs_mul]
          calc
            |φ₀ k y| * |Q y| ≤ 1*1 := mul_le_mul (hφ₀ k y) (hQ y) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul _
        · simpa only [φ',Function.update_of_ne ha] using hφ₀ a y
      have hφ'T (a : Fin (n+1)) (ha : a.val < l+1) : φ' a = fun _ ↦ 1 := by
        have hn : a ≠ k := fun he ↦ by subst a; simp [k,i] at ha
        dsimp only [φ']
        rw [Function.update_of_ne hn]
        exact hφ₀T a ha
      have hT (x : Fin n → ℝ) : (∏ a, φ' a (X x a)) = (∏ a, φ₀ a (X x a))*Q (X x k) := by
        change (∏ a, (Function.update φ₀ k (fun y ↦ φ₀ k y*Q y)) a (X x a)) = _
        rw [rankLinkTest_prod_update,← Finset.mul_prod_erase (univ : Finset (Fin (n+1)))
          (fun a ↦ φ₀ a (X x a)) (mem_univ k)]
        ring
      have hK (x : Fin n → ℝ) : grskGiventalRankKernel s c' x * Q (X x k) =
          grskGiventalRankKernel s c x*exp (-(m:ℝ)*Y x) := rankLinkKernel_update s c x i hi m
      have h := ih c' hc' hc'T φ' mφ' hφ' hφ'T
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h
      rw [hT,Complex.ofReal_mul]
      calc
        F x*↑(exp (-(m:ℝ)*Y x)) = H x * ((grskGiventalRankKernel s c' x*Q (X x k):ℝ):ℂ) *
            ((∏ a, φ₀ a (X x a) : ℝ):ℂ) := by rw [hK, Complex.ofReal_mul]; unfold F; ring
        _ = _ := by rw [Complex.ofReal_mul]; ring
    have hSet (S : Set ℝ) (hSM : MeasurableSet S) : (∫ x in Y ⁻¹' S, F x ∂μ) = 0 :=
      setIntegral_complex_eq_zero_of_nonnegative_laplace mF mY hF (fun _ ↦ exp_nonneg _) hL hSM
    let g (y : ℝ) := φ j (log y)
    have mg : Measurable g := (mφ j).comp Real.measurable_log
    have hg (x : Fin n → ℝ) : g (Y x) = φ j (X x j) := by
      simp only [g,Y,X,j,Fin.snoc_castSucc,log_exp]
    have hRestore (x : Fin n → ℝ) : (∏ a, φ a (X x a)) = (∏ a, φ₀ a (X x a))*φ j (X x j) := by
      change _ = (∏ a, (Function.update φ j (fun _ ↦ (1:ℝ))) a (X x a))*φ j (X x j)
      rw [rankLinkTest_prod_update,one_mul,mul_comm]
      exact (Finset.mul_prod_erase univ (fun a ↦ φ a (X x a)) (mem_univ j)).symm
    have heq (x : Fin n → ℝ) : F x*(g (Y x):ℂ) =
        H x*(grskGiventalRankKernel s c x:ℂ)*((∏ a, φ a (X x a) : ℝ):ℂ) := by
      rw [hg,hRestore,Complex.ofReal_mul]
      unfold F
      ring
    have hTest := (rankLinkWeight_integrable (hI c hc) mφ hφ).congr (ae_of_all _ fun x ↦ (heq x).symm)
    exact (integral_congr_ae (ae_of_all _ fun x ↦ (heq x).symm)).trans
      (integral_complex_mul_ofReal_comp_eq_zero_of_level_sets mF mY mg hF hTest hSet)
  have hP : P 0 := Nat.decreasingInduction' (motive := P) (fun l hl _ ih ↦ hStep l hl ih) (Nat.zero_le n) hBase
  let c : Fin n → ℝ := fun _ ↦ 1
  let f (x : Fin n → ℝ) := H x*(grskGiventalRankKernel s c x:ℂ)
  have hF : Integrable f μ := hI c (fun _ ↦ le_rfl)
  have hAe : f =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_setIntegral_rectangles hF
    intro S hS
    let ψ (i : Fin n) := (S i).indicator (fun _ ↦ (1:ℝ))
    let φ : Fin (n+1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ) ψ (fun _ ↦ 1)
    have mφ (i : Fin (n+1)) : Measurable (φ i) := by
      induction i using Fin.lastCases with
      | last => simp only [φ,Fin.snoc_last]; exact measurable_const
      | cast i => simp only [φ,Fin.snoc_castSucc,ψ]; exact measurable_const.indicator (hS i)
    have hφ (i : Fin (n+1)) (a : ℝ) : |φ i a| ≤ 1 := by
      induction i using Fin.lastCases with
      | last => simp [φ]
      | cast i => by_cases h : a ∈ S i <;> simp [φ,ψ,h]
    have he (x : Fin n → ℝ) : (∏ a, φ a (X x a)) = (Set.pi Set.univ S).indicator (fun _ ↦ (1:ℝ)) x := by
      rw [Fin.prod_univ_castSucc]
      simp only [φ,X,Fin.snoc_castSucc,Fin.snoc_last,mul_one]
      by_cases hx : x ∈ Set.pi Set.univ S
      · rw [indicator_of_mem hx]
        exact prod_eq_one fun i _ ↦ indicator_of_mem (hx i (Set.mem_univ i)) _
      · rw [indicator_of_notMem hx]
        obtain ⟨i,hi⟩ : ∃ i, x i ∉ S i := by simpa only [Set.mem_pi,Set.mem_univ,true_implies,not_forall] using hx
        exact prod_eq_zero (mem_univ i) (indicator_of_notMem hi _)
    have h := hP c (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) φ mφ hφ
      (fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi))
    have hSM := MeasurableSet.pi Set.countable_univ fun i _ ↦ hS i
    rw [← integral_indicator hSM]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h
    rw [he]
    by_cases hx : x ∈ Set.pi Set.univ S <;> simp [hx,f]
  filter_upwards [hAe] with x hx
  have hp : 0 < grskGiventalRankKernel s c x := prod_pos fun _ _ ↦ exp_pos _
  change H x * (grskGiventalRankKernel s c x : ℂ) = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_right (Complex.ofReal_ne_zero.mpr hp.ne')

end HalfSpaceKPZ.Polymer
