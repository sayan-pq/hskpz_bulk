module

public import HalfSpaceKPZ.Polymer.WalkPrefixHigherMoments
public import HalfSpaceKPZ.Polymer.RobinHigherMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration

/-! # Bounds for restoring the terminal weight of a lattice polymer -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem lpNorm_square_eq_moment_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ} (hr : r ≠ 0) {f : Ω → ℝ} (mf : Measurable f) :
    lpNorm (fun ω ↦ f ω^2) (r:ℝ≥0∞) μ = (∫ ω, f ω^(2*r) ∂μ)^(r:ℝ)⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hr) (by simp)
    (mf.pow_const 2).aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (sq_nonneg _),← pow_mul]

private theorem lpNorm_square_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} (hr : r ≠ 0) {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hfg : IndepFun f g μ) :
    lpNorm (fun ω ↦ (f ω*g ω)^2) (r:ℝ≥0∞) μ =
      lpNorm (fun ω ↦ f ω^2) (r:ℝ≥0∞) μ * lpNorm (fun ω ↦ g ω^2) (r:ℝ≥0∞) μ := by
  change lpNorm (fun ω ↦ (f*g) ω^2) (r:ℝ≥0∞) μ = _
  rw [lpNorm_square_eq_moment_rpow hr (mf.mul mg),lpNorm_square_eq_moment_rpow hr mf,
    lpNorm_square_eq_moment_rpow hr mg]
  simp only [Pi.mul_apply,mul_pow]
  have mpow : Measurable (fun z : ℝ ↦ z^(2*r)) := measurable_id.pow_const _
  have he := hfg.integral_fun_comp_mul_comp mf.aemeasurable mg.aemeasurable
    mpow.aestronglyMeasurable mpow.aestronglyMeasurable
  simp only [he]
  rw [mul_rpow] <;> exact integral_nonneg (fun _ ↦ by rw [pow_mul]; positivity)

private theorem lpNorm_square_affine_noise_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (r : ℕ) (hr : 2 ≤ r) {X : Ω → ℝ}
    (mX : Measurable X) (hMean : ∫ ω, X ω ∂μ = 0) {C : ℝ} (hC : 0 ≤ C)
    (hI : Integrable (fun ω ↦ |X ω|^(2*r)) μ)
    (hM : (∫ ω, |X ω|^(2*r) ∂μ) ≤ C) (a b : ℝ) :
    lpNorm (fun ω ↦ (a+b*X ω)^2) (r:ℝ≥0∞) μ ≤ a^2+((1+C)*2^(2*r))*b^2 := by
  have hr₀ : r ≠ 0 := by omega
  let M := a^2+((1+C)*2^(2*r))*b^2
  have hM₀ : 0 ≤ M := by unfold M; positivity
  have hR : 0 ≤ (∫ ω, (a+b*X ω)^(2*r) ∂μ) :=
    integral_nonneg fun _ ↦ by rw [pow_mul]; positivity
  rw [lpNorm_square_eq_moment_rpow hr₀ (by fun_prop)]
  refine (rpow_le_rpow hR (integral_even_pow_add_centered_le r hr X mX hMean hC hI hM a b)
    (by positivity)).trans_eq ?_
  change (M^r)^((r:ℝ)⁻¹) = M
  rw [← rpow_natCast_mul hM₀,mul_inv_cancel₀ (by exact_mod_cast hr₀),rpow_one]

/-- Under any fixed even moment, adding the independent terminal bulk weight
has a square-norm error of order N⁻¹ᐟ². -/
theorem bulkLogGamma_terminal_lpNorm_sq_uniform (A : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, 2* |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q : Site), kind ≠ .reflected → time p ≤ time q →
        τ*N ≤ (stepCount p q:ℝ) → (stepCount p q:ℝ) ≤ T*N →
      let P := bulkLogGammaPrefix kind N p q
      lpNorm (fun ω ↦ (P ω*(bulkLogGammaWalkWeight N q ω-1))^2)
        (r:ℝ≥0∞) (environmentLaw (latticeTheta N)) ≤ H/sqrt N := by
  obtain ⟨C,hC,hCmom⟩ := bulkNoise_even_moment_uniform r
  obtain ⟨M,hM,hPrefix⟩ := walkModelPrefix_lpNorm_sq_uniform A hτ hT r hr
  let K := (1+C)*2^(2*r)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨M*K/2,by positivity,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hCmom,hPrefix,eventually_gt_atTop 0,hsN.eventually_ge_atTop 3] with N hCmom hPrefix hN hs
  change (3:ℝ) ≤ sqrt (N:ℝ) at hs
  intro hlarge kind p q hkind hpq hlow hhigh P
  let μ := environmentLaw (latticeTheta N)
  have hθ : 0 < latticeTheta (N:ℝ) := by unfold latticeTheta; positivity
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  let V := bulkLogGammaWalkWeight N
  let U (ω : Environment) := V q ω-1
  have mV := measurable_bulkLogGammaWalkWeight N
  have mU : Measurable U := (mV q).sub measurable_const
  have hEq (ω : Environment) : U ω = 0+bulkWalkNoiseCoefficient N*bulkNoise N q ω := by
    unfold U V
    rw [bulkLogGammaWalkWeight_eq_one_add_noise hN]
    ring
  have hU : lpNorm (fun ω ↦ U ω^2) (r:ℝ≥0∞) μ ≤ K/(2*sqrt N) := by
    simp_rw [hEq]
    refine (lpNorm_square_affine_noise_le r hr (measurable_bulkNoise N q)
      (bulkNoise_moments (N := N) (by linarith) q).2.1 hC (hCmom q).1 (hCmom q).2 0
      (bulkWalkNoiseCoefficient N)).trans_eq ?_
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    change K*(bulkWalkNoiseCoefficient N)^2 = _
    rw [bulkWalkNoiseCoefficient,inv_pow,sq_sqrt (by positivity),← div_eq_mul_inv]
  have mP : Measurable P := (measurable_walkPrefix V mV kind p q).const_mul _
  have hInd : IndepFun P U μ :=
    ((indepFun_terminal_walkPrefix V (iIndepFun_bulkLogGammaWalkWeight hθ) mV kind p q).comp
      (measurable_id.sub measurable_const) (measurable_id.const_mul _)).symm
  have hP : lpNorm (fun ω ↦ P ω^2) (r:ℝ≥0∞) μ ≤ M := by
    have h := hPrefix hlarge kind p q hpq hlow hhigh
    cases kind with
    | full => simpa only [walkModelPrefix_full_eq N hN] using h
    | killed => simpa only [walkModelPrefix_killed_eq N hN] using h
    | reflected => exact (hkind rfl).elim
  rw [lpNorm_square_mul_of_indep (by omega : r ≠ 0) mP mU hInd]
  exact (mul_le_mul hP hU lpNorm_nonneg hM).trans_eq (by ring)

/-- Restoring the final weight also has a vanishing higher-moment error for
the actual Robin prefix, including a terminal endpoint on the wall. -/
theorem robinLogGamma_terminal_lpNorm_sq_uniform (α : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (p q : Site), time p ≤ time q → τ*N ≤ (stepCount p q:ℝ) →
        (stepCount p q:ℝ) ≤ T*N → 0 ≤ position p → 0 ≤ position q →
      let P := robinLogGammaPrefix N α p q
      lpNorm (fun ω ↦ (P ω*(robinLogGammaWalkWeight N α q ω-1))^2)
        (r:ℝ≥0∞) (environmentLaw (latticeTheta N)) ≤ H/sqrt N := by
  let A := α-1/2
  obtain ⟨C,hC,hCmom⟩ := robinMeanOneWeight_even_moment_uniform r α
  obtain ⟨M,hM,hPrefix⟩ := robinLogGammaPrefix_lpNorm_sq_uniform α hτ hT r hr
  let K := (1+C)*2^(2*r)
  let H₀ := 4*|A|^2+8*K
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨M*H₀,by unfold H₀; positivity,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hCmom,hPrefix,eventually_gt_atTop 0,
    hsN.eventually_ge_atTop (2*(|A|+1))] with N hCmom hPrefix hN hLarge
  change 2*(|A|+1) ≤ sqrt (N:ℝ) at hLarge
  intro p q hpq hlow hhigh hp hq P
  let μ := environmentLaw (latticeTheta N)
  let s := sqrt (N:ℝ)
  have hs : 0 < s := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hs₁ : 1 ≤ s := one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
  have hhalf : s/2 ≤ s+A := by change 2*(|A|+1) ≤ s at hLarge; linarith [neg_abs_le A]
  have hden : 0 < s+A := (by positivity : 0 < s/2).trans_le hhalf
  have hθ : 0 < latticeTheta (N:ℝ) := by unfold latticeTheta; positivity
  have hα : 0 < latticeTheta N+α := by unfold latticeTheta; dsimp [A] at hden; exact lt_of_lt_of_le hden (by dsimp [s]; linarith)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  let V := robinLogGammaWalkWeight N α
  let W := robinMeanOneWeight N α
  let m (v : Site) := if position v = 0 then s/(s+A) else 1
  have hV (v : Site) (ω : Environment) : V v ω = m v*W v ω :=
    robinLogGammaWalkWeight_eq_mean_mul hden v ω
  have mV (v : Site) : Measurable (V v) := by
    rw [funext (hV v)]
    exact (measurable_robinMeanOneWeight N α v).const_mul _
  have hIndV : iIndepFun V μ := by
    have h := (iIndepFun_robinMeanOneWeight hθ α).comp (fun v x ↦ m v*x)
      (fun v ↦ measurable_id.const_mul _)
    rw [show V = (fun v ω ↦ m v*W v ω) from funext (fun v ↦ funext (hV v))]
    exact h
  let u (ω : Environment) := V q ω-1
  let b := sqrt (robinSiteShape N α q-1)
  let X (ω : Environment) := b*(W q ω-1)
  have hShape := robinSiteShape_sub_two_lower hLarge q
  have hShape₂ : 2 < robinSiteShape N α q := by linarith only [hShape,hs]
  have hb : 0 < b := sqrt_pos.mpr (by linarith only [hShape₂])
  have hbSq : b^2 = robinSiteShape N α q-1 := sq_sqrt (by linarith only [hShape₂])
  have hInv : b⁻¹^2 ≤ 2/s := by
    rw [inv_pow,hbSq,inv_eq_one_div]
    apply (div_le_div_iff₀ (by linarith only [hShape₂]) hs).mpr
    linarith only [hShape]
  have hm₀ : 0 ≤ m q := by unfold m; split <;> positivity
  have hm₂ : m q ≤ 2 := by
    unfold m
    split
    · exact (div_le_iff₀ hden).mpr (by linarith only [hhalf])
    · norm_num
  have hmDiff : (m q-1)^2 ≤ 4*|A|^2/s := by
    by_cases hWall : position q = 0
    · have he : m q-1 = (-A)/(s+A) := by simp only [m,hWall,ite_true]; field_simp [hden.ne']; ring
      have hAbs : |m q-1| ≤ 2*|A|/s := by
        rw [he,abs_div,abs_neg,abs_of_pos hden]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < s/2) hhalf).trans_eq (by ring)
      rw [← sq_abs (m q-1)]
      refine (pow_le_pow_left₀ (abs_nonneg _) hAbs 2).trans ?_
      calc
        _ ≤ (2*|A|/s)*(2*|A|) := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr
            (le_mul_of_one_le_right (by positivity) hs₁)) (by positivity)
        _ = _ := by ring
    · simp only [m,hWall,ite_false,sub_self,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hCenter : ∫ ω, X ω ∂μ = 0 := by
    obtain ⟨hInt,_,hOne,_⟩ := robinMeanOneWeight_moments hθ hα q hShape₂
    unfold X
    rw [integral_const_mul,integral_sub hInt (integrable_const _),hOne,integral_const]
    simp
  have hU (ω : Environment) : u ω = (m q-1)+(m q*b⁻¹)*X ω := by
    unfold u
    rw [hV]
    unfold X
    rw [mul_assoc (m q),← mul_assoc b⁻¹,inv_mul_cancel₀ hb.ne',one_mul]
    ring
  have hTerm : lpNorm (fun ω ↦ (u ω)^2) (r:ℝ≥0∞) μ ≤ H₀/s := by
    simp_rw [hU]
    refine (lpNorm_square_affine_noise_le r hr
      (((measurable_robinMeanOneWeight N α q).sub measurable_const).const_mul _)
      hCenter hC (hCmom q).1 (hCmom q).2 _ _).trans ?_
    change (m q-1)^2+K*(m q*b⁻¹)^2 ≤ _
    rw [mul_pow]
    have hb' : (m q)^2*b⁻¹^2 ≤ 4*(2/s) := by
      have hmSq : (m q)^2 ≤ 4 := (pow_le_pow_left₀ hm₀ hm₂ 2).trans_eq (by norm_num)
      exact mul_le_mul hmSq hInv (sq_nonneg _) (by norm_num)
    exact (add_le_add hmDiff (mul_le_mul_of_nonneg_left hb' hK)).trans_eq (by unfold H₀; ring)
  have mP : Measurable P := (measurable_walkPrefix V mV .reflected p q).const_mul _
  have mu : Measurable u := (mV q).sub measurable_const
  have hInd : IndepFun P u μ := ((indepFun_terminal_walkPrefix V hIndV mV .reflected p q).comp
    (measurable_id.sub measurable_const) (measurable_id.const_mul _)).symm
  have hP := (hPrefix p q hpq hlow hhigh hp hq).1
  rw [lpNorm_square_mul_of_indep (by omega : r ≠ 0) mP mu hInd]
  exact (mul_le_mul hP hTerm lpNorm_nonneg hM).trans_eq (by ring)

end HalfSpaceKPZ.Polymer
