module

public import HalfSpaceKPZ.Polymer.UniformChaosMoment
public import HalfSpaceKPZ.Polymer.WalkChaosExpansion
public import HalfSpaceKPZ.Polymer.LogGammaHigherMoments

/-! # Higher moments of Robin prefixes and the wall replacement -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem robinPrefix_scaledNoise_chaos
    {Ω : Type*} (X : Site → Ω → ℝ) (c : Site → ℝ) (F m : ℝ) (p q : Site)
    (req : Bool) (ω : Ω) :
    let mean (v : Site) := if position v = 0 then m else 1
    let P := walkPrefixExpectation .reflected (fun v ↦ mean v * (1+c v*X v ω)) p q
    let Pmean := walkPrefixExpectation .reflected
      (fun v ↦ mean v * (1+if position v ≠ 0 then c v*X v ω else 0)) p q
    F * (if req then P-Pmean else P) =
      discreteChaos X ((robinDepartureUniverse p q).powerset.filter
        (fun M ↦ req = true → ∃ v ∈ M, position v = 0))
        (fun M ↦ F * (∏ v ∈ M, c v) * robinConstrainedPrefix m p q M) ω := by
  classical
  intro mean P Pmean
  let U := robinDepartureUniverse p q
  have hP := walkPrefixExpectation_mul_one_add_eq_discreteChaos .reflected mean
    (fun v ↦ c v*X v ω) p q U (departures_subset_robinDepartureUniverse p q)
  have hPm := walkPrefixExpectation_mul_one_add_eq_discreteChaos .reflected mean
    (fun v ↦ if position v ≠ 0 then c v*X v ω else 0) p q U (departures_subset_robinDepartureUniverse p q)
  change P = _ at hP
  change Pmean = _ at hPm
  rw [hP,hPm]
  cases req
  · simp only [Bool.false_eq_true, false_implies, Finset.filter_true, ite_false, discreteChaos,
      Finset.mul_sum, Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun M _ ↦ by
      change F * (robinConstrainedPrefix m p q M *
        ((∏ v ∈ M, c v)*(∏ v ∈ M, X v ω))) = _
      ring
  · simp only [ite_true,true_implies,discreteChaos,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hM : ∃ v ∈ M, position v = 0
    · obtain ⟨v,hv,hv₀⟩ := hM
      have hM : ∃ v ∈ M, position v = 0 := ⟨v,hv,hv₀⟩
      have hz : (∏ u ∈ M, if position u ≠ 0 then c u*X u ω else 0) = 0 :=
        Finset.prod_eq_zero hv (by simp [hv₀])
      rw [ite_eq_left hM,hz,mul_zero,sub_zero,
        Finset.prod_mul_distrib]
      change F * (robinConstrainedPrefix m p q M * ((∏ v ∈ M, c v)*(∏ v ∈ M, X v ω))) = _
      ring
    · have he : (∏ v ∈ M, if position v ≠ 0 then c v*X v ω else 0) = ∏ v ∈ M, c v*X v ω :=
        Finset.prod_congr rfl fun v hv ↦ ite_eq_left (fun hz ↦ hM ⟨v,hv,hz⟩)
      rw [ite_eq_right hM,he,sub_self,mul_zero]

/-- Uniform higher-moment control of the Robin walk prefix and the random-wall
replacement, using the same marked overlap bound as for the second moment. -/
theorem robinPrefix_lpNorm_sq_uniform (A : ℝ) {τ T L C : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (r : ℕ) (hr : 2 ≤ r) {Ω : Type*} [MeasurableSpace Ω] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ p q : Site, time p ≤ time q → τ*N ≤ (stepCount p q:ℝ) →
      (stepCount p q:ℝ) ≤ T*N → 0 ≤ position p → 0 ≤ position q →
      ∀ (μ : Measure Ω) (X : Site → Ω → ℝ) (c : Site → ℝ),
      iIndepFun X μ → (∀ v, Measurable (X v)) → (∀ v, ∫ ω, X v ω ∂μ = 0) →
      (∀ v, Integrable (fun ω ↦ |X v ω|^(2*r)) μ) →
      (∀ v, (∫ ω, |X v ω|^(2*r) ∂μ) ≤ C) → (∀ v, (c v)^2 ≤ L / sqrt N) →
      ∀ req : Bool,
      let m := sqrt N / (sqrt N + A)
      let mean (v : Site) := if position v = 0 then m else 1
      let P (ω : Ω) := walkPrefixExpectation .reflected (fun v ↦ mean v * (1+c v*X v ω)) p q
      let Pmean (ω : Ω) := walkPrefixExpectation .reflected
        (fun v ↦ mean v * (1+if position v ≠ 0 then c v*X v ω else 0)) p q
      lpNorm (fun ω ↦ (robinEndpointFactor N q * (if req then P ω-Pmean ω else P ω))^2)
        (r:ℝ≥0∞) μ ≤ K * (if req then (1+log (N:ℝ))/sqrt N else 1) := by
  classical
  let D : ℝ := (1+C)*2^(2*r)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨K,hK,hU⟩ := robinMarkedPrefixMoment_uniform A hτ hT (L := D*L) (mul_nonneg hD hL)
  refine ⟨K,hK,?_⟩
  filter_upwards [hU] with N hN
  intro p q hpq ht htime hp hq μ X c hind hM h0 hI hMom hc req m mean P Pmean
  let V := robinDepartureUniverse p q
  let S := V.powerset.filter (fun M ↦ req = true → ∃ v ∈ M, position v = 0)
  let F := robinEndpointFactor N q
  let a (M : Finset Site) := F * (∏ v ∈ M, c v) * robinConstrainedPrefix m p q M
  have hsubset : S ⊆ V.powerset := Finset.filter_subset _ _
  have he (ω : Ω) : F*(if req then P ω-Pmean ω else P ω) =
      discreteChaos X S a ω := robinPrefix_scaledNoise_chaos X c F m p q req ω
  change lpNorm (fun ω ↦ (F*(if req then P ω-Pmean ω else P ω))^2) (r:ℝ≥0∞) μ ≤ _
  simp_rw [he]
  refine (lpNorm_discreteChaos_sq_le_of_subset X hM hind h0 r hr hC hI hMom V S hsubset a).trans ?_
  let w (v : Site) := D*(c v)^2
  have hw₀ (v : Site) : 0 ≤ w v := by unfold w; positivity
  have hw (v : Site) : w v ≤ D*L/sqrt N := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hc v) hD
  have hB := hN p q hpq ht htime hp hq (D*L/sqrt N) (D*L/sqrt N)
    (by positivity) (by positivity) le_rfl le_rfl w hw₀ (fun v ↦ by rw [ite_self]; exact hw v) req
  refine le_trans ?_ hB
  calc
    _ = F^2 * robinMarkedPrefixMoment m p q w req := by
      unfold robinMarkedPrefixMoment
      rw [Finset.mul_sum]
      change (∑ M ∈ S, D^M.card * (a M)^2) =
        ∑ M ∈ S, F^2*((∏ v ∈ M, w v)*robinConstrainedPrefix m p q M^2)
      apply Finset.sum_congr rfl
      intro M _
      rw [show (∏ v ∈ M, w v) = D^M.card*(∏ v ∈ M, c v)^2 by
        unfold w
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]]
      unfold a
      ring
    _ ≤ (N:ℝ) * robinMarkedPrefixMoment m p q w req :=
      mul_le_mul_of_nonneg_right (robinEndpointFactor_sq_le (Nat.cast_nonneg _) q)
        (Finset.sum_nonneg fun M _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hw₀ _) (sq_nonneg _))

/-- Higher moments of the actual log-gamma Robin prefix and its difference
from the prefix with deterministic wall weights. -/
theorem robinLogGammaPrefix_lpNorm_sq_uniform (α : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ p q : Site, time p ≤ time q → τ*N ≤ (stepCount p q:ℝ) →
        (stepCount p q:ℝ) ≤ T*N → 0 ≤ position p → 0 ≤ position q →
      let μ := environmentLaw (latticeTheta N)
      let P := robinLogGammaPrefix N α p q
      let Pmean := robinLogGammaMeanWallPrefix N α p q
      lpNorm (fun ω ↦ P ω^2) (r:ℝ≥0∞) μ ≤ K ∧
      lpNorm (fun ω ↦ (P ω-Pmean ω)^2) (r:ℝ≥0∞) μ ≤ K*((1+log (N:ℝ))/sqrt N) := by
  let A := α-1/2
  obtain ⟨C,hC,hMom⟩ := robinMeanOneWeight_even_moment_uniform r α
  obtain ⟨K,hK,hP⟩ := robinPrefix_lpNorm_sq_uniform A hτ hT
    (L := 2) (by norm_num) hC r hr (Ω := Environment)
  refine ⟨K,hK,?_⟩
  have hLarge : ∀ᶠ N : ℕ in atTop, 2*(|A|+1) ≤ sqrt (N:ℝ) :=
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [hP,hMom,hLarge,eventually_gt_atTop 0] with N hP hMom hLarge hN
  intro p q hpq ht htime hp hq μ P Pmean
  let s (v : Site) := sqrt (robinSiteShape N α v-1)
  let c (v : Site) := (s v)⁻¹
  let X (v : Site) (ω : Environment) := s v*(robinMeanOneWeight N α v ω-1)
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < sqrt (N:ℝ) := sqrt_pos.mpr hN'
  have hden : 0 < sqrt (N:ℝ)+A := by linarith [abs_nonneg A,neg_abs_le A]
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hα : 0 < latticeTheta N+α := by unfold latticeTheta; dsimp [A] at hden; linarith
  have hLower (v : Site) := robinSiteShape_sub_two_lower hLarge v
  have hShape (v : Site) : 2 < robinSiteShape N α v := by linarith [hLower v]
  have hs (v : Site) : 0 < s v := sqrt_pos.mpr (by linarith [hShape v])
  have hScale (v : Site) : c v^2 ≤ 2/sqrt N := by
    have h₂ : (s v)^2 = robinSiteShape N α v-1 := sq_sqrt (by linarith [hShape v])
    change (s v)⁻¹^2 ≤ _
    rw [inv_pow,h₂,inv_eq_one_div]
    apply (div_le_div_iff₀ (by linarith [hShape v]) hsN).mpr
    linarith [hLower v]
  have hcenter (v : Site) : ∫ ω, X v ω ∂μ = 0 := by
    obtain ⟨hInt,_,hOne,_⟩ := robinMeanOneWeight_moments hθ hα v (hShape v)
    let : IsProbabilityMeasure μ := (iIndepFun_robinMeanOneWeight hθ α).isProbabilityMeasure
    unfold X
    rw [integral_const_mul,integral_sub hInt (integrable_const _),hOne,integral_const]
    simp
  have hind : iIndepFun X μ := (iIndepFun_robinMeanOneWeight hθ α).comp
    (fun v x ↦ s v*(x-1)) (fun _ ↦ by fun_prop)
  have hMeas (v : Site) : Measurable (X v) :=
    ((measurable_robinMeanOneWeight N α v).sub measurable_const).const_mul _
  have h := hP p q hpq ht htime hp hq μ X c hind hMeas hcenter
    (fun v ↦ (hMom v).1) (fun v ↦ (hMom v).2) hScale
  have hX (v : Site) (ω : Environment) : c v*X v ω = robinMeanOneWeight N α v ω-1 := by
    simp only [c,X,← mul_assoc,inv_mul_cancel₀ (hs v).ne',one_mul]
  have hWeight (v : Site) (ω : Environment) :
      (if position v = 0 then sqrt N/(sqrt N+(α-1/2)) else 1)*(1+c v*X v ω) =
        robinLogGammaWalkWeight N α v ω := by
    rw [hX,show ∀ x : ℝ, 1+(x-1) = x by intro; ring]
    exact (robinLogGammaWalkWeight_eq_mean_mul hden v ω).symm
  have hMeanWeight (v : Site) (ω : Environment) :
      (if position v = 0 then sqrt N/(sqrt N+(α-1/2)) else 1)*
        (1+if position v ≠ 0 then c v*X v ω else 0) =
      if position v = 0 then sqrt N/(sqrt N+(α-1/2)) else robinLogGammaWalkWeight N α v ω := by
    by_cases hv : position v = 0
    · simp [hv]
    · simpa only [hv,ne_eq,not_false_eq_true,ite_true,ite_false] using hWeight v ω
  dsimp only [A] at h
  simp only [hWeight,hMeanWeight] at h
  refine ⟨?_,?_⟩
  · simpa only [Bool.false_eq_true,ite_false,mul_one,P,robinLogGammaPrefix] using h false
  · simpa only [ite_true,P,Pmean,robinLogGammaPrefix,robinLogGammaMeanWallPrefix,mul_sub] using h true

end HalfSpaceKPZ.Polymer
