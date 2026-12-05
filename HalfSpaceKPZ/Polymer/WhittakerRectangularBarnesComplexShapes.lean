module

public import HalfSpaceKPZ.Polymer.WhittakerRectangularBarnesLimit
import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesGammaBounds
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The rectangular Barnes integral with complex shape parameters -/

public section

open Filter Finset Matrix MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private lemma rectangularGamma_differentiableAt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have he := congrArg Complex.re hm
  simp only [Complex.neg_re,Complex.natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) m]

private def positiveShapeHalfPlane : Set ℂ := {z | 0 < z.re}

private lemma isOpen_positiveShapeHalfPlane : IsOpen positiveShapeHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma eqOn_positiveShapeHalfPlane {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F positiveShapeHalfPlane)
    (hG : DifferentiableOn ℂ G positiveShapeHalfPlane)
    (hReal : ∀ x : ℝ, 0 < x → F x = G x) : EqOn F G positiveShapeHalfPlane := by
  have hConn : IsPreconnected positiveShapeHalfPlane :=
    ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have h₁ : (1 : ℂ) ∈ positiveShapeHalfPlane := by norm_num [positiveShapeHalfPlane]
  have hClose : (1 : ℂ) ∈ closure ({w | F w = G w} \ {1}) := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      simpa only [Complex.ofReal_one] using
        ((Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨hReal x (zero_lt_one.trans hx), by
      change (x : ℂ) ≠ 1
      exact_mod_cast (show 1 < x from hx).ne'⟩
  exact (hF.analyticOnNhd isOpen_positiveShapeHalfPlane).eqOn_of_preconnected_of_mem_closure
    (hG.analyticOnNhd isOpen_positiveShapeHalfPlane) hConn h₁ hClose

private lemma eq_of_separate_positiveShapeHalfPlane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℂ) → ℂ}
    (hF : ∀ z : ι → ℂ, (∀ j, 0 < (z j).re) → ∀ i,
      DifferentiableOn ℂ (fun w ↦ F (Function.update z i w)) positiveShapeHalfPlane)
    (hG : ∀ z : ι → ℂ, (∀ j, 0 < (z j).re) → ∀ i,
      DifferentiableOn ℂ (fun w ↦ G (Function.update z i w)) positiveShapeHalfPlane)
    (hReal : ∀ x : ι → ℝ, (∀ j, 0 < x j) → F (fun j ↦ x j) = G (fun j ↦ x j))
    (z : ι → ℂ) (hz : ∀ j, 0 < (z j).re) : F z = G z := by
  have hStep (s : Finset ι) : ∀ v : ι → ℂ, (∀ j, 0 < (v j).re) →
      (∀ j ∉ s, (v j).im = 0) → F v = G v := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv hIm
      have he : (fun j ↦ ((v j).re : ℂ)) = v := by
        funext j
        apply Complex.ext
        · simp only [Complex.ofReal_re]
        · simp only [Complex.ofReal_im,hIm j (notMem_empty j)]
      rw [← he]
      exact hReal (fun j ↦ (v j).re) hv
    | @insert i s hi ih =>
      intro v hv hIm
      have hCont := eqOn_positiveShapeHalfPlane (hF v hv i) (hG v hv i) (fun r hr ↦ ?_)
      · have he := hCont (show v i ∈ positiveShapeHalfPlane from hv i)
        simpa only [Function.update_eq_self] using he
      · apply ih (Function.update v i (r:ℂ))
        · intro j
          by_cases hj : j = i
          · subst j
            simpa only [Function.update_self,Complex.ofReal_re] using hr
          · simpa only [Function.update_of_ne hj] using hv j
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp only [Function.update_self,Complex.ofReal_im]
          · rw [Function.update_of_ne hji]
            exact hIm j (by simp only [Finset.mem_insert,not_or]; exact ⟨hji,hj⟩)
  exact hStep univ z hz (fun j hj ↦ (hj (mem_univ j)).elim)

private abbrev RectangularShape (n : ℕ) := Fin (n+2) ⊕ Fin (n+2)

private def rectangularSignedCoordinate {n : ℕ} (i : RectangularShape n) (x : ℝ) : ℝ :=
  i.elim (fun _ ↦ x) (fun _ ↦ -x)

private lemma abs_rectangularSignedCoordinate {n : ℕ} (i : RectangularShape n) (x : ℝ) :
    |rectangularSignedCoordinate i x| = |x| := by
  cases i <;> simp [rectangularSignedCoordinate]

private lemma continuous_rectangularSignedCoordinate {n : ℕ} (i : RectangularShape n) :
    Continuous (rectangularSignedCoordinate i) := by
  cases i <;> unfold rectangularSignedCoordinate <;> dsimp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

private noncomputable def rectangularComplexWeight {n : ℕ} (a : RectangularShape n → ℂ) (x : ℝ) : ℂ :=
  ∏ i, Complex.Gamma (a i + (rectangularSignedCoordinate i x:ℂ)*Complex.I)

/-- The rectangular spectral integral with complex Gamma shapes. -/
@[expose] noncomputable def whittakerRectangularBarnesComplexIntegral {n : ℕ}
    (a b : Fin (n+2) → ℂ) : ℂ :=
  ∫ ξ : Fin (n+1) → ℝ,
    (∏ j, (∏ i, Complex.Gamma (a i + (ξ j:ℂ)*Complex.I))*
      (∏ i, Complex.Gamma (b i - (ξ j:ℂ)*Complex.I))) ∂whittakerSklyaninMeasure n

private noncomputable def rectangularRotation {n : ℕ} (i : Fin (n+1)) : ℝ :=
  π*(2*(i.val:ℝ)-(n:ℝ))

private lemma abs_rectangularRotation_le {n : ℕ} (i : Fin (n+1)) :
    |rectangularRotation i| ≤ n*π := by
  have hi : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi₀ : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  rw [rectangularRotation,abs_mul,abs_of_pos pi_pos,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) pi_pos.le

private lemma rectangularMoment_bound_of_factor_bound {n : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (f : RectangularShape n → ℝ → ℂ) (hf : ∀ i x,
      ‖f i x‖ ≤ c*(1+|x|)^k*exp (-(π*|x|)/2)) (i j : Fin (n+1)) (x : ℝ) :
    ‖(exp (rectangularRotation i*x):ℂ)*(∏ l, f l x)*(x:ℂ)^j.val‖ ≤
      c^(2*(n+2))*((1+|x|)^(k*(2*(n+2))+j.val)*exp (-π*|x|)) := by
  let m := 2*(n+2)
  let B := c*(1+|x|)^k*exp (-(π*|x|)/2)
  have hP : (∏ l : RectangularShape n, ‖f l x‖) ≤ B^m := by
    have h := prod_le_prod₀ (s := (univ : Finset (RectangularShape n)))
      (fun l _ ↦ norm_nonneg (f l x)) (fun l _ ↦ hf l x)
    simpa only [B,prod_const,card_univ,Fintype.card_sum,Fintype.card_fin,m,two_mul] using h
  have hRx : rectangularRotation i*x ≤ n*π*|x| := by
    calc
      _ ≤ |rectangularRotation i * x| := le_abs_self _
      _ = |rectangularRotation i| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_rectangularRotation_le i) (abs_nonneg x)
  have hZ : |x|^j.val ≤ (1+|x|)^j.val := by
    gcongr
    linarith
  have hE : (m:ℝ)*(-(π*|x|)/2)+(n:ℝ)*π*|x| ≤ -π*|x| := by
    have hCast : (m:ℝ) = 2*((n:ℝ)+2) := by unfold m; push_cast; ring
    rw [hCast]
    nlinarith [mul_nonneg pi_pos.le (abs_nonneg x)]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),norm_prod,norm_pow]
  calc
    _ ≤ exp (n*π*|x|)*B^m*(1+|x|)^j.val := by
      gcongr
    _ = c^m*((1+|x|)^(k*m+j.val)*exp ((m:ℝ)*(-(π*|x|)/2)+(n:ℝ)*π*|x|)) := by
      simp only [B,mul_pow,pow_mul,exp_natCast_mul,exp_add,pow_add]
      ring
    _ ≤ _ := by
      gcongr

private lemma exists_rectangularShape_box {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) :
    ∃ l u m : ℝ, 0 < l ∧ 0 ≤ m ∧ ∀ i, l < (a i).re ∧ (a i).re < u ∧ |(a i).im| < m := by
  let l := univ.inf' (Finset.univ_nonempty : (univ : Finset (RectangularShape n)).Nonempty) (fun i ↦ (a i).re)
  let u := univ.sup' (Finset.univ_nonempty : (univ : Finset (RectangularShape n)).Nonempty) (fun i ↦ (a i).re)
  let m := univ.sup' (Finset.univ_nonempty : (univ : Finset (RectangularShape n)).Nonempty) (fun i ↦ |(a i).im|)
  have hl : 0 < l := inf'_induction (p := fun t : ℝ ↦ 0 < t) univ_nonempty _
    (fun _ hv _ hw ↦ lt_min hv hw) (fun i _ ↦ ha i)
  have hm : 0 ≤ m := (abs_nonneg (a (Sum.inl 0)).im).trans
    (le_sup' (fun i ↦ |(a i).im|) (mem_univ (Sum.inl 0)))
  refine ⟨l/2,u+1,m+1,half_pos hl,by linarith,fun i ↦ ⟨?_,?_,?_⟩⟩
  · exact (half_lt_self hl).trans_le (inf'_le (fun i ↦ (a i).re) (mem_univ i))
  · exact (le_sup' (fun i ↦ (a i).re) (mem_univ i)).trans_lt (lt_add_one u)
  · exact (le_sup' (fun i ↦ |(a i).im|) (mem_univ i)).trans_lt (lt_add_one m)

private lemma rectangularGamma_vertical_re {z : ℂ} (x : ℝ) :
    (z+(x:ℂ)*Complex.I).re = z.re := by simp [Complex.mul_re]

private lemma continuous_rectangularGamma_vertical {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) (i : RectangularShape n) :
    Continuous (fun x : ℝ ↦ Complex.Gamma (a i+(rectangularSignedCoordinate i x:ℂ)*Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs := continuous_rectangularSignedCoordinate i
  have hz : 0 < (a i+(rectangularSignedCoordinate i x:ℂ)*Complex.I).re := by
    rw [rectangularGamma_vertical_re]
    exact ha i
  have hx : ContinuousAt (fun y : ℝ ↦ a i+(rectangularSignedCoordinate i y:ℂ)*Complex.I) x := by
    fun_prop
  exact (rectangularGamma_differentiableAt hz).continuousAt.comp_of_eq hx rfl

private noncomputable def rectangularComplexMomentWeight {n : ℕ} (a : RectangularShape n → ℂ)
    (i j : Fin (n+1)) (x : ℝ) : ℂ :=
  (exp (rectangularRotation i*x):ℂ)*rectangularComplexWeight a x*(x:ℂ)^j.val

private lemma continuous_rectangularComplexMomentWeight {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) (i j : Fin (n+1)) : Continuous (rectangularComplexMomentWeight a i j) := by
  have hg := continuous_rectangularGamma_vertical a ha
  unfold rectangularComplexMomentWeight rectangularComplexWeight
  fun_prop

private lemma integrable_rectangularComplexMomentWeight {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) (i j : Fin (n+1)) : Integrable (rectangularComplexMomentWeight a i j) := by
  obtain ⟨l,u,m,hl,hm,hBox⟩ := exists_rectangularShape_box a ha
  obtain ⟨c,hc,k,hGamma⟩ := exists_norm_Gamma_complex_shift_bound (b := u) hl hm
  have hf (v : RectangularShape n) (x : ℝ) :
      ‖Complex.Gamma (a v + (rectangularSignedCoordinate v x:ℂ)*Complex.I)‖ ≤ c*(1+|x|)^k*exp (-(π*|x|)/2) := by
    simpa only [abs_rectangularSignedCoordinate] using hGamma (a v)
      ⟨(hBox v).1.le,(hBox v).2.1.le⟩ (hBox v).2.2.le (rectangularSignedCoordinate v x)
  exact ((integrable_one_add_abs_pow_mul_exp_neg_abs (k*(2*(n+2))+j.val) pi_pos).const_mul
      (c^(2*(n+2)))).mono' (continuous_rectangularComplexMomentWeight a ha i j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ rectangularMoment_bound_of_factor_bound hc k
        (fun v x ↦ Complex.Gamma (a v + (rectangularSignedCoordinate v x:ℂ)*Complex.I)) hf i j x)

private noncomputable def rectangularComplexMoment {n : ℕ} (a : RectangularShape n → ℂ)
    (i j : Fin (n+1)) : ℂ := ∫ x : ℝ, rectangularComplexMomentWeight a i j x

private lemma rectangularGamma_deriv_continuousAt {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (deriv Complex.Gamma) z := by
  have ha : DifferentiableOn ℂ Complex.Gamma positiveShapeHalfPlane :=
    fun w hw ↦ (rectangularGamma_differentiableAt hw).differentiableWithinAt
  exact ((ha.analyticOnNhd isOpen_positiveShapeHalfPlane) z hz).deriv.continuousAt

private lemma differentiableOn_rectangularComplexMoment_update {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) (k : RectangularShape n) (i j : Fin (n+1)) :
    DifferentiableOn ℂ (fun s ↦ rectangularComplexMoment (Function.update a k s) i j) positiveShapeHalfPlane := by
  intro s hs
  let a₀ := Function.update a k s
  have ha₀ (v : RectangularShape n) : 0 < (a₀ v).re := by
    by_cases hv : v = k
    · subst v; simpa only [a₀,Function.update_self] using (show 0 < s.re from hs)
    · simpa only [a₀,Function.update_of_ne hv] using ha v
  obtain ⟨l,u,m,hl,hm,hBox⟩ := exists_rectangularShape_box a₀ ha₀
  let U := {s : ℂ | l < s.re ∧ s.re < u ∧ |s.im| < m}
  have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hsU : s ∈ U := by simpa only [U,a₀,Function.update_self,mem_ofPred_eq] using hBox k
  have hU : U ∈ 𝓝 s := hUopen.mem_nhds hsU
  have hBox' (w : ℂ) (hw : w ∈ U) (v : RectangularShape n) :
      (Function.update a k w v).re ∈ Icc l u ∧ |(Function.update a k w v).im| ≤ m := by
    by_cases hv : v = k
    · subst v; simp only [Function.update_self]; exact ⟨⟨hw.1.le,hw.2.1.le⟩,hw.2.2.le⟩
    · rw [Function.update_of_ne hv]
      have h := hBox v
      rw [show a₀ v = a v from Function.update_of_ne hv s a] at h
      exact ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.le⟩
  let f (w : ℂ) (v : RectangularShape n) (x : ℝ) :=
    (if v = k then deriv Complex.Gamma else Complex.Gamma)
      (Function.update a k w v+(rectangularSignedCoordinate v x:ℂ)*Complex.I)
  let F (w : ℂ) (x : ℝ) := rectangularComplexMomentWeight (Function.update a k w) i j x
  let F' (w : ℂ) (x : ℝ) := (exp (rectangularRotation i*x):ℂ)*(∏ v, f w v x)*(x:ℂ)^j.val
  obtain ⟨c₀,hc₀,k₀,hGamma⟩ := exists_norm_Gamma_complex_shift_bound (b := u) hl hm
  obtain ⟨c₁,hc₁,k₁,hDeriv⟩ := exists_norm_deriv_Gamma_complex_shift_bound (b := u) hl hm
  let c := max c₀ c₁
  let b := max k₀ k₁
  have hc : 0 < c := hc₀.trans_le (le_max_left _ _)
  have hF' (w : ℂ) (hw : w ∈ U) (v : RectangularShape n) (x : ℝ) :
      ‖f w v x‖ ≤ c*(1+|x|)^b*exp (-(π*|x|)/2) := by
    obtain ⟨hRe,hIm⟩ := hBox' w hw v
    unfold f
    split
    · refine (hDeriv _ hRe hIm _).trans ?_
      rw [abs_rectangularSignedCoordinate]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (le_max_right _ _))
          (by positivity) hc.le) (exp_pos _).le
    · refine (hGamma _ hRe hIm _).trans ?_
      rw [abs_rectangularSignedCoordinate]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (le_max_left _ _))
          (by positivity) hc.le) (exp_pos _).le
  have hDiff (w : ℂ) (hw : w ∈ U) (x : ℝ) : HasDerivAt (fun t ↦ F t x) (F' w x) w := by
    let z : ℂ := (rectangularSignedCoordinate k x:ℂ)*Complex.I
    let P : ℂ := ∏ v ∈ univ.erase k, Complex.Gamma (a v+(rectangularSignedCoordinate v x:ℂ)*Complex.I)
    have hZ : 0 < (w+z).re := hl.trans (by simpa only [z,rectangularGamma_vertical_re] using hw.1)
    have hVal (t : ℂ) : F t x = (exp (rectangularRotation i*x):ℂ)*(Complex.Gamma (t+z)*P)*(x:ℂ)^j.val := by
      unfold F rectangularComplexMomentWeight rectangularComplexWeight
      rw [← mul_prod_erase univ (fun v ↦ Complex.Gamma
        (Function.update a k t v+(rectangularSignedCoordinate v x:ℂ)*Complex.I)) (mem_univ k),Function.update_self]
      congr 2
      apply congrArg (fun q : ℂ ↦ Complex.Gamma (t+z)*q)
      apply prod_congr rfl
      intro v hv
      rw [Function.update_of_ne (mem_erase.mp hv).1]
    have hDVal : F' w x = (exp (rectangularRotation i*x):ℂ)*(deriv Complex.Gamma (w+z)*P)*(x:ℂ)^j.val := by
      unfold F'
      rw [← mul_prod_erase univ (fun v ↦ f w v x) (mem_univ k)]
      have hkk : f w k x = deriv Complex.Gamma (w+z) := by simp only [f,z,ite_true,Function.update_self]
      rw [hkk]
      congr 2
      apply congrArg (fun q : ℂ ↦ deriv Complex.Gamma (w+z)*q)
      apply prod_congr rfl
      intro v hv
      have hne := (mem_erase.mp hv).1
      simp only [f,hne,ite_false]
      rw [Function.update_of_ne hne]
    simp_rw [hVal]
    rw [hDVal]
    have hd := (rectangularGamma_differentiableAt hZ).hasDerivAt.comp w
      (show HasDerivAt (fun t : ℂ ↦ t+z) 1 w from (hasDerivAt_id w).add_const z)
    have hd' : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t+z)) (deriv Complex.Gamma (w+z)) w := by
      simpa only [Function.comp_def,mul_one] using hd
    exact ((hd'.mul_const P).const_mul _).mul_const _
  have hMeas : AEStronglyMeasurable (F' s) := by
    have hf₀ (v : RectangularShape n) : Continuous (f s v) := by
      by_cases hv : v = k
      · subst v
        apply continuous_iff_continuousAt.mpr
        intro x
        have hRe : 0 < (s+(rectangularSignedCoordinate k x:ℂ)*Complex.I).re := by
          rw [rectangularGamma_vertical_re]
          exact hs
        have hsigned := continuous_rectangularSignedCoordinate k
        have hx : ContinuousAt (fun y : ℝ ↦ s+(rectangularSignedCoordinate k y:ℂ)*Complex.I) x := by
          fun_prop
        simpa only [f,Function.update_self,ite_true,Function.comp_def] using
          (rectangularGamma_deriv_continuousAt hRe).comp_of_eq hx rfl
      · simpa only [f,hv,ite_false,a₀] using continuous_rectangularGamma_vertical a₀ ha₀ v
    have hC : Continuous (F' s) := by unfold F'; fun_prop
    exact hC.aestronglyMeasurable
  have hAEMeas : ∀ᶠ w in 𝓝 s, AEStronglyMeasurable (F w) := by
    filter_upwards [hU] with w hw
    exact (continuous_rectangularComplexMomentWeight _ (fun v ↦ hl.trans_le (hBox' w hw v).1.1)
      i j).aestronglyMeasurable
  have hI : Integrable (F s) := integrable_rectangularComplexMomentWeight a₀ ha₀ i j
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hU
    hAEMeas hI hMeas
    (ae_of_all _ fun x w hw ↦ rectangularMoment_bound_of_factor_bound hc b (f w) (hF' w hw) i j x)
    ((integrable_one_add_abs_pow_mul_exp_neg_abs (b*(2*(n+2))+j.val) pi_pos).const_mul (c^(2*(n+2))))
    (ae_of_all _ fun x w hw ↦ hDiff w hw x)).2).differentiableAt.differentiableWithinAt

private lemma rectangularComplexWeight_sumElim {n : ℕ} (a b : Fin (n+2) → ℂ) (x : ℝ) :
    rectangularComplexWeight (Sum.elim a b) x =
      (∏ i, Complex.Gamma (a i+(x:ℂ)*Complex.I))*(∏ i, Complex.Gamma (b i-(x:ℂ)*Complex.I)) := by
  simp only [rectangularComplexWeight,Fintype.prod_sum_type,rectangularSignedCoordinate,Sum.elim_inl,
    Sum.elim_inr,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]

private noncomputable def rectangularComplexIntegral {n : ℕ} (a : RectangularShape n → ℂ) : ℂ :=
  ∫ ξ : Fin (n+1) → ℝ, (∏ j, rectangularComplexWeight a (ξ j)) ∂whittakerSklyaninMeasure n

private noncomputable def rectangularComplexGammaValue {n : ℕ} (a : RectangularShape n → ℂ) : ℂ :=
  (∏ i : Fin (n+2), ∏ j : Fin (n+2), Complex.Gamma (a (.inl i)+a (.inr j)))/
    Complex.Gamma ((∑ i : Fin (n+2), a (.inl i))+(∑ j : Fin (n+2), a (.inr j)))

private lemma rectangularComplexIntegral_eq_det {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) :
    rectangularComplexIntegral a =
      (Matrix.of fun i j : Fin (n+1) ↦ rectangularComplexMoment a i j).det /
        ((2*π:ℝ):ℂ)^(n+1+(spectrumPairs (n+1)).card) := by
  exact integral_prod_eq_sklyanin_moment_det n (rectangularComplexWeight a)
    (integrable_rectangularComplexMomentWeight a ha)

private lemma differentiableOn_rectangularComplexIntegral_update {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) (k : RectangularShape n) :
    DifferentiableOn ℂ (fun w ↦ rectangularComplexIntegral (Function.update a k w)) positiveShapeHalfPlane := by
  intro w hw
  have hM (i j : Fin (n+1)) : DifferentiableWithinAt ℂ
      (fun s ↦ rectangularComplexMoment (Function.update a k s) i j) positiveShapeHalfPlane w :=
    differentiableOn_rectangularComplexMoment_update a ha k i j w hw
  have hD : DifferentiableWithinAt ℂ (fun s ↦ (Matrix.of fun i j : Fin (n+1) ↦
      rectangularComplexMoment (Function.update a k s) i j).det /
        ((2*π:ℝ):ℂ)^(n+1+(spectrumPairs (n+1)).card)) positiveShapeHalfPlane w := by
    simp only [Matrix.det_apply,Matrix.of_apply]
    fun_prop
  refine hD.congr (fun s hs ↦ ?_) ?_
  · exact rectangularComplexIntegral_eq_det _ (fun i ↦ by
      by_cases hi : i = k
      · subst i; simpa only [Function.update_self] using (show 0 < s.re from hs)
      · simpa only [Function.update_of_ne hi] using ha i)
  · exact rectangularComplexIntegral_eq_det _ (fun i ↦ by
      by_cases hi : i = k
      · subst i; simpa only [Function.update_self] using (show 0 < w.re from hw)
      · simpa only [Function.update_of_ne hi] using ha i)

private lemma differentiableOn_rectangularComplexGammaValue_update {n : ℕ} (a : RectangularShape n → ℂ)
    (ha : ∀ i, 0 < (a i).re) (k : RectangularShape n) :
    DifferentiableOn ℂ (fun w ↦ rectangularComplexGammaValue (Function.update a k w)) positiveShapeHalfPlane := by
  intro w hw
  have hfun (i : RectangularShape n) : DifferentiableAt ℂ (fun t ↦ Function.update a k t i) w := by
    by_cases hi : i = k
    · subst i; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hi]; fun_prop
  have hre (i : RectangularShape n) : 0 < (Function.update a k w i).re := by
    by_cases hi : i = k
    · subst i; simpa only [Function.update_self] using (show 0 < w.re from hw)
    · simpa only [Function.update_of_ne hi] using ha i
  have hNum (i j : Fin (n+2)) : DifferentiableAt ℂ (fun t ↦
      Complex.Gamma (Function.update a k t (.inl i)+Function.update a k t (.inr j))) w := by
    apply DifferentiableAt.comp w (g := Complex.Gamma)
    · apply rectangularGamma_differentiableAt
      rw [Complex.add_re]; exact add_pos (hre (.inl i)) (hre (.inr j))
    · fun_prop
  let S (t : ℂ) := (∑ i : Fin (n+2), Function.update a k t (.inl i))+
    (∑ i : Fin (n+2), Function.update a k t (.inr i))
  have hSum : 0 < (S w).re := by
    simp only [S,Complex.add_re,Complex.re_sum]
    exact add_pos (sum_pos (fun i _ ↦ hre (.inl i)) univ_nonempty)
      (sum_pos (fun i _ ↦ hre (.inr i)) univ_nonempty)
  have hDen : DifferentiableAt ℂ (fun t ↦ Complex.Gamma (S t)) w := by
    exact (rectangularGamma_differentiableAt hSum).comp w (by unfold S; fun_prop)
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun t ↦
    (∏ i : Fin (n+2), ∏ j : Fin (n+2),
      Complex.Gamma (Function.update a k t (.inl i)+Function.update a k t (.inr j)))/Complex.Gamma (S t)) w
  exact (by fun_prop : DifferentiableAt ℂ (fun t ↦ ∏ i : Fin (n+2), ∏ j : Fin (n+2),
    Complex.Gamma (Function.update a k t (.inl i)+Function.update a k t (.inr j))) w).div hDen
      (Complex.Gamma_ne_zero_of_re_pos hSum)

private lemma rectangularComplexIntegral_ofReal {n : ℕ} (a : RectangularShape n → ℝ) :
    rectangularComplexIntegral (fun i ↦ (a i:ℂ)) =
      whittakerRectangularBarnesIntegral (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  have ha : (fun i ↦ (a i:ℂ)) = Sum.elim (fun j ↦ (a (.inl j):ℂ)) (fun j ↦ (a (.inr j):ℂ)) := by
    funext i
    cases i <;> rfl
  simp only [rectangularComplexIntegral,ha,rectangularComplexWeight_sumElim,
    whittakerRectangularBarnesIntegral,whittakerBarnesGammaProduct,Function.comp_def]

private lemma rectangularComplexGammaValue_ofReal {n : ℕ} (a : RectangularShape n → ℝ) :
    rectangularComplexGammaValue (fun i ↦ (a i:ℂ)) =
      (∏ i : Fin (n+2), ∏ j : Fin (n+2), Complex.Gamma ((a (.inl i)+a (.inr j):ℝ):ℂ))/
        Complex.Gamma (((∑ i : Fin (n+2), a (.inl i))+(∑ j : Fin (n+2), a (.inr j)):ℝ):ℂ) := by
  simp only [rectangularComplexGammaValue,Complex.ofReal_add,Complex.ofReal_sum]

/-- The rectangular Barnes integral equals its Gamma product for complex
shapes in the common positive real-part half-plane. -/
theorem whittakerRectangularBarnesComplexIntegral_eq_gamma {n : ℕ} (a b : Fin (n+2) → ℂ)
    (ha : ∀ i, 0 < (a i).re) (hb : ∀ i, 0 < (b i).re) :
    whittakerRectangularBarnesComplexIntegral a b =
      (∏ i, ∏ j, Complex.Gamma (a i+b j))/Complex.Gamma ((∑ i, a i)+(∑ j, b j)) := by
  have hReal (s : RectangularShape n → ℝ) (hs : ∀ i, 0 < s i) :
      rectangularComplexIntegral (fun i ↦ (s i:ℂ)) = rectangularComplexGammaValue (fun i ↦ (s i:ℂ)) := by
    rw [rectangularComplexIntegral_ofReal,rectangularComplexGammaValue_ofReal]
    exact whittakerRectangularBarnesIntegral_eq_gamma (s ∘ Sum.inl) (s ∘ Sum.inr)
      (fun i ↦ hs (.inl i)) (fun i ↦ hs (.inr i))
  have hPos (i : RectangularShape n) : 0 < ((Sum.elim a b) i).re := by cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  have h := eq_of_separate_positiveShapeHalfPlane
    differentiableOn_rectangularComplexIntegral_update differentiableOn_rectangularComplexGammaValue_update
    hReal (Sum.elim a b) hPos
  simpa only [rectangularComplexIntegral,rectangularComplexWeight_sumElim,rectangularComplexGammaValue,
    Sum.elim_inl,Sum.elim_inr,whittakerRectangularBarnesComplexIntegral] using h

end HalfSpaceKPZ.Polymer
