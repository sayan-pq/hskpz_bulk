module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeLaplaceUniqueness
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Convergence of finite spectral measures from bilateral Laplace transforms -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

private def capNonnegativeContinuous (f : C(ℝ,ℝ)) (hf : ∀ x, 0 ≤ f x) (M : ℝ) (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min M (f x), continuous_const.min f.continuous⟩ (2*M)
    (fun x y => by
      change dist (min M (f x)) (min M (f y)) ≤ 2*M
      rw [Real.dist_eq,abs_le]
      have hx := min_le_left M (f x)
      have hy := min_le_left M (f y)
      have hx₀ := le_min hM (hf x)
      have hy₀ := le_min hM (hf y)
      constructor <;> linarith)

/-- The integral of a nonnegative continuous function is bounded at a weak
limit whenever its integrals are bounded along the approximating measures. -/
theorem integrable_and_integral_le_of_weak_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} (h : Tendsto μ l (𝓝 ν))
    (f : C(ℝ,ℝ)) (hf : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ i, Integrable f (μ i : Measure ℝ)) (hI : ∀ i, (∫ x,f x ∂(μ i : Measure ℝ)) ≤ M) :
    Integrable f (ν : Measure ℝ) ∧ (∫ x,f x ∂(ν : Measure ℝ)) ≤ M := by
  let F (n : ℕ) := capNonnegativeContinuous f hf n (Nat.cast_nonneg n)
  have hF (n : ℕ) (x : ℝ) : F n x = min (n:ℝ) (f x) := rfl
  have hcap (n : ℕ) : (∫ x,F n x ∂(ν : Measure ℝ)) ≤ M := by
    apply le_of_tendsto' (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h (F n))
    intro i
    exact (integral_mono ((F n).integrable _) (hi i) (fun x => by rw [hF]; exact min_le_right _ _)).trans (hI i)
  let G (n : ℕ) (x : ℝ) := ENNReal.ofReal (F n x)
  have hm : Monotone G := by
    intro i j hij x
    dsimp only [G]
    rw [hF,hF]
    exact ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast hij) le_rfl)
  have hSup (x : ℝ) : (⨆ n,G n x) = ENNReal.ofReal (f x) := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · obtain ⟨n,hn⟩ := exists_nat_ge (f x)
      apply le_iSup_of_le n
      dsimp only [G]
      rw [hF,min_eq_right hn]
  have hL : (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure ℝ)) ≤ ENNReal.ofReal M := by
    simp_rw [←hSup]
    have mG (n : ℕ) : Measurable (G n) := (F n).measurable.ennreal_ofReal
    rw [lintegral_iSup mG hm]
    apply iSup_le
    intro n
    have hFn : ∀ x, 0 ≤ F n x := fun x => le_min (Nat.cast_nonneg _) (hf x)
    rw [←ofReal_integral_eq_lintegral_ofReal ((F n).integrable _) (Eventually.of_forall hFn)]
    exact ENNReal.ofReal_le_ofReal (hcap n)
  have hInt : Integrable f (ν : Measure ℝ) := by
    refine ⟨f.continuous.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hf _)]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hf)] at hL
  exact ENNReal.ofReal_le_ofReal_iff hM |>.mp hL

/-- Uniform two-sided exponential moments permit passage of an interior
Laplace transform through weak convergence. -/
theorem tendsto_mgf_of_weak_limit_of_exp_abs_bound {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} (h : Tendsto μ l (𝓝 ν))
    {b M t : ℝ} (ht : |t| < b) (hM : 0 ≤ M)
    (hi : ∀ i, Integrable (fun x : ℝ => exp (b*|x|)) (μ i : Measure ℝ))
    (hI : ∀ i, (∫ x : ℝ, exp (b*|x|) ∂(μ i : Measure ℝ)) ≤ M) :
    Tendsto (fun i => mgf id (μ i : Measure ℝ) t) l (𝓝 (mgf id (ν : Measure ℝ) t)) := by
  let E : C(ℝ,ℝ) := ⟨fun x => exp (b*|x|),by fun_prop⟩
  let F : C(ℝ,ℝ) := ⟨fun x => exp (t*x),by fun_prop⟩
  have hE (x : ℝ) : 0 ≤ E x := exp_nonneg _
  have hF (x : ℝ) : 0 ≤ F x := exp_nonneg _
  have hν := integrable_and_integral_le_of_weak_limit h E hE hM hi hI
  have htx (x : ℝ) : t*x ≤ |t| * |x| := calc
    _ ≤ |t*x| := le_abs_self _
    _ = _ := abs_mul _ _
  have hFE (x : ℝ) : F x ≤ E x := exp_le_exp.mpr ((htx x).trans
    (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)))
  have est (ρ : FiniteMeasure ℝ) (hρ : Integrable E (ρ : Measure ℝ))
      (hρI : (∫ x,E x ∂(ρ : Measure ℝ)) ≤ M) (R : ℝ) (hR : 0 ≤ R) :
      ‖(∫ x,F x ∂(ρ : Measure ℝ))-(∫ x,capNonnegativeContinuous F hF (exp (|t| * R)) (exp_nonneg _) x ∂(ρ : Measure ℝ))‖ ≤
        M*exp (-(b-|t|)*R) := by
    let B := capNonnegativeContinuous F hF (exp (|t| * R)) (exp_nonneg _)
    have hFi : Integrable F (ρ : Measure ℝ) := hρ.mono' F.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hF x)]; exact hFE x)
    rw [←integral_sub hFi (B.integrable _)]
    calc
      _ ≤ ∫ x, ‖F x-B x‖ ∂(ρ : Measure ℝ) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, exp (-(b-|t|)*R)*E x ∂(ρ : Measure ℝ) := by
        apply integral_mono ((hFi.sub (B.integrable _)).norm) (hρ.const_mul _)
        intro x
        have hb (x : ℝ) : B x = min (exp (|t| * R)) (F x) := rfl
        change ‖F x-B x‖ ≤ exp (-(b-|t|)*R)*E x
        rw [hb,Real.norm_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
        by_cases hx : F x ≤ exp (|t| * R)
        · rw [min_eq_right hx,sub_self]
          exact mul_nonneg (exp_nonneg _) (hE x)
        · rw [min_eq_left (le_of_not_ge hx)]
          refine (sub_le_self _ (exp_nonneg _)).trans ?_
          have hlt : |t| * R < t*x := exp_lt_exp.mp (lt_of_not_ge hx)
          have hRx : R ≤ |x| := by
            by_contra! hle
            exact (not_lt_of_ge ((htx x).trans (mul_le_mul_of_nonneg_left hle.le (abs_nonneg _)))) hlt
          change exp (t*x) ≤ exp (-(b-|t|)*R)*exp (b*|x|)
          rw [←exp_add]
          apply exp_le_exp.mpr
          nlinarith only [htx x,mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hRx)]
      _ ≤ _ := by rw [integral_const_mul,mul_comm M]; exact mul_le_mul_of_nonneg_left hρI (exp_nonneg _)
  change Tendsto (fun i => ∫ x,F x ∂(μ i : Measure ℝ)) l (𝓝 (∫ x,F x ∂(ν : Measure ℝ)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : Tendsto (fun R : ℝ => M*exp (-(b-|t|)*R)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -(b-|t|)<0 by linarith))).const_mul M
  obtain ⟨R,hR,hRε⟩ := ((eventually_ge_atTop (0:ℝ)).and (hsmall.eventually_lt_const (show 0<ε/3 by positivity))).exists
  let B := capNonnegativeContinuous F hF (exp (|t| * R)) (exp_nonneg _)
  filter_upwards [Metric.tendsto_nhds.mp (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h B) (ε/3) (by positivity)]
    with i hi'
  have h₁ := (est (μ i) (hi i) (hI i) R hR).trans_lt hRε
  have h₂ := (est ν hν.1 hν.2 R hR).trans_lt hRε
  rw [Real.dist_eq] at hi' ⊢
  simp only [Real.norm_eq_abs] at h₁ h₂
  calc
    _ ≤ |(∫ x,F x ∂(μ i : Measure ℝ))-(∫ x,B x ∂(μ i : Measure ℝ))| +
        |(∫ x,B x ∂(μ i : Measure ℝ))-(∫ x,B x ∂(ν : Measure ℝ))| +
        |(∫ x,B x ∂(ν : Measure ℝ))-(∫ x,F x ∂(ν : Measure ℝ))| := by
      have h := dist_triangle4 (∫ x,F x ∂(μ i : Measure ℝ)) (∫ x,B x ∂(μ i : Measure ℝ))
        (∫ x,B x ∂(ν : Measure ℝ)) (∫ x,F x ∂(ν : Measure ℝ))
      simpa only [Real.dist_eq,add_assoc] using h
    _ < ε := by
      rw [abs_sub_comm (∫ x,B x ∂(ν : Measure ℝ))]
      linarith only [h₁,h₂,hi']

private theorem integrable_exp_of_integrable_exp_abs {μ : Measure ℝ} {b t : ℝ}
    (ht : |t| ≤ b) (hi : Integrable (fun x : ℝ => exp (b*|x|)) μ) :
    Integrable (fun x : ℝ => exp (t*x)) μ := by
  have hm : Continuous (fun x : ℝ => exp (t*x)) := by fun_prop
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖exp (t*x)‖ ≤ exp (b*|x|)
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)))

/-- Finite positive measures with a common two-sided exponential moment bound
converge weakly when their bilateral Laplace transforms converge near zero. -/
theorem tendsto_finiteMeasure_of_local_mgf_of_exp_abs_bound
    (μ : ℕ → FiniteMeasure ℝ) (ν : FiniteMeasure ℝ) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hi : ∀ n, Integrable (fun x : ℝ => exp (b*|x|)) (μ n : Measure ℝ))
    (hI : ∀ n, (∫ x : ℝ, exp (b*|x|) ∂(μ n : Measure ℝ)) ≤ M)
    (hν : ∀ t ∈ Ioo (-b) b, Integrable (fun x : ℝ => exp (t*x)) (ν : Measure ℝ))
    (hm : ∀ t ∈ Ioo (-b) b, Tendsto (fun n => mgf id (μ n : Measure ℝ) t) atTop
      (𝓝 (mgf id (ν : Measure ℝ) t))) : Tendsto μ atTop (𝓝 ν) := by
  let K (k : ℕ) := Icc (-(k:ℝ)) (k:ℝ)
  let u (k : ℕ) : ℝ≥0 := ⟨M*exp (-b*k),by positivity⟩
  let C : ℝ≥0 := ⟨M,hM⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    change Tendsto (fun k : ℕ => M*exp (-b*k)) atTop (𝓝 (0:ℝ))
    have H := (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).const_mul M
    simpa only [mul_zero,Function.comp_apply] using H
  have hK (k : ℕ) : IsCompact (K k) := isCompact_Icc
  let P := {ρ : FiniteMeasure ℝ | ρ.mass ≤ C ∧ ∀ k, ρ (K k)ᶜ ≤ u k}
  have hP : IsCompact P := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hK (Or.inl inferInstance)
  have hBound (n : ℕ) : μ n ∈ P := by
    constructor
    · apply NNReal.coe_le_coe.mp
      change (μ n : Measure ℝ).real Set.univ ≤ M
      calc
        _ = ∫ _ : ℝ, (1:ℝ) ∂(μ n : Measure ℝ) := by rw [integral_const,smul_eq_mul,mul_one]
        _ ≤ _ := (integral_mono (integrable_const _) (hi n) (fun x => one_le_exp (mul_nonneg hb.le (abs_nonneg _)))).trans (hI n)
    · intro k
      apply NNReal.coe_le_coe.mp
      change (μ n : Measure ℝ).real (K k)ᶜ ≤ M*exp (-b*k)
      have hsub : (K k)ᶜ ⊆ {x : ℝ | exp (b*k) ≤ exp (b*|x|)} := by
        intro x hx
        have hh : (k:ℝ) ≤ |x| := by by_contra! h; exact hx (abs_le.mp h.le)
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hb.le)
      have hMark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => exp_nonneg (b*|x|))
        (hi n) (exp (b*k))
      have hE : exp (b*k)*(μ n : Measure ℝ).real (K k)ᶜ ≤ M :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_nonneg _)).trans (hMark.trans (hI n))
      rw [neg_mul,exp_neg,←div_eq_mul_inv]
      apply (le_div_iff₀ (exp_pos _)).2
      rw [mul_comm]
      exact hE
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨ρ,_,hρ : Tendsto μ _ _⟩ := hP.ultrafilter_le_nhds (U.map μ)
    (le_principal_iff.mpr (mem_map.2 (Eventually.of_forall hBound)))
  have hAbs := integrable_and_integral_le_of_weak_limit hρ ⟨fun x : ℝ => exp (b*|x|),by fun_prop⟩
    (fun _ => exp_nonneg _) hM hi hI
  have he : (ρ : Measure ℝ) = (ν : Measure ℝ) := by
    apply measure_eq_of_local_mgf_id_eq hb
      (fun t ht => integrable_exp_of_integrable_exp_abs ((abs_lt.mpr ht).le) hAbs.1) hν
    intro t ht
    exact tendsto_nhds_unique (tendsto_mgf_of_weak_limit_of_exp_abs_bound hρ (abs_lt.mpr ht) hM hi hI)
      ((hm t ht).comp hU)
  exact (FiniteMeasure.toMeasure_injective he) ▸ hρ

end HalfSpaceKPZ.Polymer
