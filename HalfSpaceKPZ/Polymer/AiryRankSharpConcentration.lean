module

public import HalfSpaceKPZ.Polymer.AiryRankedOneTimeTails
public import HalfSpaceKPZ.Polymer.HermiteEdgeCountVariance
public import HalfSpaceKPZ.Polymer.AiryKernelVariance
public import HalfSpaceKPZ.Polymer.AiryTraceAsymptotic
public import HalfSpaceKPZ.Polymer.AiryHighRankConcentration
import HalfSpaceKPZ.Polymer.AiryDiagonalLaplace
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Airy rank concentration at the one-time counting scale -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Centered one-time count tail bounds expressed through the positions of
the ranks. Both tilts use the Airy kernel energy across the cutoff. -/
theorem airyRankedProcessLaw_oneTime_tail_variance (rank : ℕ) (s b : ℝ) :
    let A := ∫ x in Ioi b, airyKernel x x
    let V := ∫ x in Ioi b, ∫ y in Iic b, airyKernel x y^2
    airyRankedProcessLaw.real {x | x (rank,s) ≤ b} ≤ exp (2*((rank:ℝ)-A)+8*V) ∧
    airyRankedProcessLaw.real {x | b < x (rank,s)} ≤ exp (2*(A-((rank+1:ℕ):ℝ))+8*V) := by
  intro A V
  let trace (n : ℕ) := hermiteUpperRayCovariance (n+1) (hermiteSoftEdgePosition (n+1) b)
  let defect (n : ℕ) := (trace n).trace - (trace n * trace n).trace
  let F (θ : ℝ) (n : ℕ) := exp (θ * (trace n).trace + 2*θ^2*defect n)
  have hT := tendsto_hermiteUpperRayCovariance_trace s b
  have hV := tendsto_hermiteUpperRayCovariance_trace_defect s b
  have hLimit (θ : ℝ) : Tendsto (F θ) atTop (𝓝 (exp (θ*A+2*θ^2*V))) :=
    ((hT.const_mul θ).add (hV.const_mul (2*θ^2))).rexp
  have h := airyRankedProcessLaw_oneTime_tilt_tail_of_stationary_bounds rank s b (exp (-2)) (exp 2)
    (exp_nonneg _) (exp_le_one_iff.mpr (by norm_num)) (one_le_exp_iff.mpr (by norm_num))
    (F (-2)) (F 2) _ _ (hLimit (-2)) (hLimit 2)
    (Eventually.of_forall fun n ↦ noncollidingOUStationaryLaw_upperRay_pgf_le_variance (n+1) _ (by norm_num))
    (Eventually.of_forall fun n ↦ noncollidingOUStationaryLaw_upperRay_pgf_le_variance (n+1) _ (by norm_num))
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (-2)) rank)
    refine h.1.trans ?_
    rw [← exp_natCast_mul, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  · apply le_of_mul_le_mul_right _ (pow_pos (exp_pos 2) (rank+1))
    refine h.2.trans ?_
    rw [← exp_natCast_mul, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))

/-- At negative cutoffs, the centered counting tails use classical trace
centering with only a logarithmic term in the exponent. -/
theorem exists_airyRankedProcessLaw_oneTime_classical_count_tails :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 2, ∀ (rank : ℕ) (s : ℝ),
      let m := (2/(3*π))*a*sqrt a
      let r := C*(1+log (1+a))
      airyRankedProcessLaw.real {x | x (rank,s) ≤ -a} ≤ exp (2*((rank:ℝ)-m)+r) ∧
      airyRankedProcessLaw.real {x | -a < x (rank,s)} ≤ exp (2*(m-((rank+1:ℕ):ℝ))+r) := by
  obtain ⟨B,hB,hTrace⟩ := exists_airyKernel_negative_trace_error_bound
  obtain ⟨D,hD,hDefect⟩ := exists_airyKernel_cross_cutoff_sq_le_log
  refine ⟨2*B+8*D,by positivity,?_⟩
  intro a ha rank s m r
  have hT := abs_le.mp (hTrace a (by linarith))
  have hV := hDefect a ha
  have h := airyRankedProcessLaw_oneTime_tail_variance rank s (-a)
  have hLog : 0 ≤ log (1+a) := log_nonneg (by linarith)
  have hB' := mul_nonneg hB hLog
  dsimp only [m, r]
  exact ⟨h.1.trans (exp_le_exp.mpr (by nlinarith only [hT.1,hV,hB'])),
    h.2.trans (exp_le_exp.mpr (by nlinarith only [hT.2,hV,hB']))⟩

/-- The right tail at any rank is bounded by an exponential in the
three-halves power of the positive cutoff. -/
theorem airyRankedProcessLaw_oneTime_right_tail_three_halves (rank : ℕ) (time : ℝ)
    {b : ℝ} (hb : 1 ≤ b) :
    airyRankedProcessLaw.real {x | b < x (rank,time)} ≤
      exp (sqrt (π/(2*π)^2) - b*sqrt b/2) := by
  let a := sqrt b
  let u := b*a/2
  let A := ∫ x in Ioi b, airyKernel x x
  let D := sqrt (π/(2*π)^2)
  have ha : 1 ≤ a := by
    simpa only [sqrt_one] using sqrt_le_sqrt hb
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hu : 0 ≤ u := by unfold u; positivity
  have hDiag (x : ℝ) : 0 ≤ airyKernel x x := by
    unfold airyKernel
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  have hA : 0 ≤ A := integral_nonneg hDiag
  obtain ⟨hI,hL⟩ := integral_exp_mul_airyKernel_diagonal ha₀
  have hAt : exp (a*b)*A ≤ a⁻¹*exp (a^3/12)*sqrt (π/(a*(2*π)^2)) := by
    rw [← hL, ← integral_const_mul]
    refine (setIntegral_mono_on ((integrableOn_airyKernel_diagonal b).const_mul _) hI.integrableOn
      measurableSet_Ioi (fun x hx ↦ ?_)).trans ?_
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx.le ha₀.le)) (hDiag x)
    · exact setIntegral_le_integral hI
        (ae_of_all _ fun x ↦ mul_nonneg (exp_nonneg _) (hDiag x))
  have hUt : exp u*A ≤ D := by
    have hr : exp (-u)*exp (a*b) = exp u := by rw [← exp_add]; unfold u; congr 1; ring
    have hW : sqrt (π/(a*(2*π)^2)) ≤ D := by
      apply sqrt_le_sqrt
      exact div_le_div_of_nonneg_left pi_pos.le (by positivity)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (sq_nonneg (2*π)))
    have hEn : exp (-u+a^3/12) ≤ 1 := by
      apply exp_le_one_iff.mpr
      have hS : a^3 = b*a := by
        rw [pow_succ, show a^2 = b from sq_sqrt (zero_le_one.trans hb)]
      unfold u
      rw [hS]
      nlinarith only [mul_nonneg (zero_le_one.trans hb) ha₀.le]
    calc
      _ = exp (-u)*(exp (a*b)*A) := by rw [← mul_assoc, hr]
      _ ≤ exp (-u)*(a⁻¹*exp (a^3/12)*sqrt (π/(a*(2*π)^2))) :=
        mul_le_mul_of_nonneg_left hAt (exp_nonneg _)
      _ = exp (-u+a^3/12)*(a⁻¹*sqrt (π/(a*(2*π)^2))) := by rw [exp_add]; ring
      _ ≤ 1*(1*D) := mul_le_mul hEn
        (mul_le_mul (inv_le_one_of_one_le₀ ha) hW (sqrt_nonneg _) zero_le_one)
        (by positivity) zero_le_one
      _ = D := by ring
  have h := (airyRankedProcessLaw_oneTime_tilt_tail_trace rank time b 1 (exp u)
    zero_le_one le_rfl (one_le_exp_iff.mpr hu)).2
  have hE : (exp u-1)*A ≤ D :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hA).trans hUt
  apply le_of_mul_le_mul_right _ (pow_pos (exp_pos u) (rank+1))
  refine h.trans ?_
  rw [← exp_natCast_mul, ← exp_add]
  apply exp_le_exp.mpr
  have hr : 1 ≤ ((rank+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le rank))
  change (exp u-1)*A ≤ D-u+((rank+1:ℕ):ℝ)*u
  nlinarith only [hE, mul_nonneg (sub_nonneg.mpr hr) hu]


private theorem exists_log_rank_absorption {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N ≥ 1, ∀ m ≥ B * log (N+1),
      C*(1+log (1+κ*N+m)) ≤ m/κ := by
  let η := 1/(2*C*κ)
  have hη : 0 < η := by unfold η; positivity
  let D := |log (1+κ)+η-log η|
  have hD : 0 ≤ D := abs_nonneg _
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  let B := 2*κ*C*(1+D/log 2)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro N hN m hm
  let W := log (N+1)
  have hW : log 2 ≤ W := log_le_log (by norm_num) (by linarith)
  have hm₀ : 0 ≤ m := hm.trans' (mul_nonneg (by unfold B; positivity) (hlog₂.le.trans hW))
  have hln : log (1+m) ≤ η*m+η-1-log η := by
    have h := log_le_sub_one_of_pos (mul_pos hη (by linarith : 0 < 1+m))
    rw [log_mul hη.ne' (by linarith : 1+m ≠ 0)] at h
    linarith
  have hprod : 1+κ*N+m ≤ (1+κ)*(N+1)*(1+m) := by
    have hcoeff : 1 ≤ (1+κ)*(N+1) := by
      have h := mul_le_mul (show (1:ℝ) ≤ 1+κ by linarith) (show (1:ℝ) ≤ N+1 by linarith)
        zero_le_one (by positivity)
      linarith
    have hcoeff' : 1+κ*N ≤ (1+κ)*(N+1) := by nlinarith
    nlinarith only [hcoeff', mul_nonneg (sub_nonneg.mpr hcoeff) hm₀]
  have hL : log (1+κ*N+m) ≤ log (1+κ)+W+log (1+m) := by
    have hp : 0 < 1+κ*N+m := by positivity
    refine (log_le_log hp hprod).trans_eq ?_
    have hpκ : 1+κ ≠ 0 := by positivity
    have hpN : N+1 ≠ 0 := by positivity
    have hpm : 1+m ≠ 0 := by positivity
    rw [log_mul (mul_ne_zero hpκ hpN) hpm, log_mul hpκ hpN]
  have hDprod : D ≤ D/log 2*W := by
    calc
      _ = D/log 2*log 2 := by field_simp [hlog₂.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (div_nonneg hD hlog₂.le)
  have hBnd : C*(D+W) ≤ m/(2*κ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*κ)).mpr
    calc
      _ ≤ (C*(D/log 2*W+W))*(2*κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hDprod le_rfl) hC.le)
          (by positivity)
      _ = B*W := by unfold B; ring
      _ ≤ m := hm
  have hη' : C*η = 1/(2*κ) := by unfold η; field_simp
  have hDp : log (1+κ)+η-log η ≤ D := le_abs_self _
  have hU : 1+log (1+κ*N+m) ≤ D+W+η*m := by linarith only [hln,hL,hDp]
  calc
    _ ≤ C*(D+W+η*m) := mul_le_mul_of_nonneg_left hU hC.le
    _ = C*(D+W)+(m/(2*κ)) := by rw [mul_add, ← mul_assoc, hη']; ring
    _ ≤ _ := by
      have he : m/(2*κ) = (m/κ)/2 := by ring
      linarith only [hBnd, he]

theorem two_le_airyClassicalRankConstant : 2 ≤ airyClassicalRankConstant := by
  by_contra! h
  have hK := airyClassicalRankConstant_pos
  have hS : sqrt airyClassicalRankConstant ≤ 3/2 := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 3/2)]
    exact sqrt_le_sqrt (by linarith : airyClassicalRankConstant ≤ (3/2)^2)
  have hB := mul_le_mul h.le hS (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [airyClassicalRankConstant_sqrt_product] at hB
  linarith only [Real.pi_gt_three,hB]

/-- At every rank, an error above a logarithmic number of local spacings
has exponentially small probability, uniformly in the observation time. -/
theorem exists_airyRankedProcessLaw_classical_location_tails :
    ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∀ (rank : ℕ) (time m : ℝ),
      B * log ((rank:ℝ)+2) ≤ m →
      let N := ((rank+1:ℕ):ℝ)
      let p := airyClassicalRankConstant * N^(2/3:ℝ)
      airyRankedProcessLaw.real {x | m*N^(-(1/3:ℝ)) < |x (rank,time)+p|} ≤
        C * exp (-c*m) := by
  obtain ⟨D,hD,hTail⟩ := exists_airyRankedProcessLaw_oneTime_classical_count_tails
  let κ := airyClassicalRankConstant
  have hκ : 0 < κ := airyClassicalRankConstant_pos
  let g := 2/(3*π)
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨B,hB,hLog⟩ := exists_log_rank_absorption hD hκ
  let c := min (1/κ) (1/(4*g*κ))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let H := 2*(g*2*sqrt 2)+D*(1+log 3)
  let J := sqrt (π/(2*π)^2)
  let C := 1+exp H+exp J
  refine ⟨B,c,2*C,hB,hc,by unfold C; positivity,?_⟩
  intro rank time m hm N p
  have hN : 1 ≤ N := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) rank]
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hW : m ≥ B*log (N+1) := by simpa only [N, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hm₀ : 0 ≤ m := (mul_nonneg hB.le (log_nonneg (by linarith : 1 ≤ N+1))).trans hW
  let v := N^(-(1/3:ℝ))
  have hv : 0 < v := rpow_pos_of_pos hN₀ _
  have hv' : v ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hpκ : κ ≤ p := by
    have h := mul_le_mul_of_nonneg_left (one_le_rpow hN (by norm_num : (0:ℝ) ≤ 2/3)) hκ.le
    simpa only [mul_one] using h
  have hp : 2 ≤ p := two_le_airyClassicalRankConstant.trans hpκ
  have hp' : p ≤ κ*N := mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hN (by norm_num)) hκ.le
  have hNv : N*v = N^(2/3:ℝ) := by
    calc
      _ = N^(1:ℝ) * N^(-(1/3:ℝ)) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hN₀]; norm_num
  have hBase : g*p*sqrt p = N := by
    have hp'' : p*sqrt p = (κ*sqrt κ)*N := scaled_rank_sqrt_product hκ.le hN₀
    rw [mul_assoc, hp'', show κ*sqrt κ = (3*π)/2 from airyClassicalRankConstant_sqrt_product]
    unfold g
    field_simp [pi_ne_zero]
  have hScale : g*v*sqrt p = 1/κ := by
    apply (eq_div_iff hκ.ne').mpr
    apply mul_right_cancel₀ hN₀.ne'
    calc
      _ = g*(κ*(N*v))*sqrt p := by ring
      _ = N := by rw [hNv]; exact hBase
      _ = _ := by ring
  have hmv : g*(m*v)*sqrt p = m/κ := by
    calc
      _ = m*(g*v*sqrt p) := by ring
      _ = _ := by rw [hScale]; ring
  have hlog (a : ℝ) (ha : 2 ≤ a) (ha' : a ≤ κ*N+m) :
      D*(1+log (1+a)) ≤ m/κ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ?_) hD.le).trans (hLog N hN m hW)
    exact log_le_log (by linarith) (by linarith)
  have hc₁ : c*m ≤ m/κ := by
    rw [div_eq_mul_inv, mul_comm m _, ← one_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hm₀
  let P := airyRankedProcessLaw
  let lower := {x : ℕ × ℝ → ℝ | x (rank,time) ≤ -(p+m*v)}
  let upper := {x : ℕ × ℝ → ℝ | -p+m*v < x (rank,time)}
  have hLower : P.real lower ≤ exp (-c*m) := by
    let a := p+m*v
    have hpa : p ≤ a := le_add_of_nonneg_right (mul_nonneg hm₀ hv.le)
    have ha : 2 ≤ a := hp.trans hpa
    have ha' : a ≤ κ*N+m := add_le_add hp' (mul_le_of_le_one_right hm₀ hv')
    have hM : N+m/κ ≤ g*a*sqrt a := by
      calc
        _ = g*a*sqrt p := by unfold a; linear_combination -hBase -hmv
        _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hpa) (by positivity)
    refine (hTail a ha rank time).1.trans (exp_le_exp.mpr ?_)
    have hR := hlog a ha ha'
    have hRank : (rank:ℝ) ≤ N := by
      change (rank:ℝ) ≤ ((rank+1:ℕ):ℝ)
      exact_mod_cast Nat.le_succ rank
    change 2*((rank:ℝ)-g*a*sqrt a)+D*(1+log (1+a)) ≤ -c*m
    linarith only [hR,hM,hRank,hc₁]
  have hUpper : P.real upper ≤ C * exp (-c*m) := by
    let a := p-m*v
    have hCut : -a = -p+m*v := by unfold a; ring
    have hC₁ : 1 ≤ C := by unfold C; linarith only [exp_nonneg H, exp_nonneg J]
    have hCH : exp H ≤ C := by unfold C; linarith only [exp_nonneg J]
    have hCJ : exp J ≤ C := by unfold C; linarith only [exp_nonneg H]
    by_cases ha : 2 ≤ a
    · have hap : a ≤ p := sub_le_self _ (mul_nonneg hm₀ hv.le)
      have ha' : a ≤ κ*N+m := by linarith only [hap,hp',hm₀]
      have hM : g*a*sqrt a ≤ N-m/κ := by
        calc
          _ ≤ g*a*sqrt p := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hap) (by positivity)
          _ = _ := by unfold a; linear_combination hBase - hmv
      rw [show upper = {x | -a < x (rank,time)} from by simp only [upper,hCut]]
      refine (hTail a ha rank time).2.trans ?_
      refine (exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (exp_nonneg _) hC₁)
      have hR := hlog a ha ha'
      change 2*(g*a*sqrt a-N)+D*(1+log (1+a)) ≤ -c*m
      linarith only [hM,hR,hc₁]
    by_cases hm' : m ≤ 2*κ*N
    · have hProb : P.real upper ≤ P.real {x | -2 < x (rank,time)} := by
        apply measureReal_mono _
        intro x hx
        change -p+m*v < x (rank,time) at hx
        have hx' : -a < x (rank,time) := by simpa only [hCut] using hx
        exact lt_trans (by linarith) hx'
      refine hProb.trans ((hTail 2 le_rfl rank time).2.trans ?_)
      have hc' : c*m ≤ 2*N := by
        have h := (div_le_iff₀ hκ).mpr (show m ≤ (2*N)*κ by nlinarith only [hm'])
        exact hc₁.trans h
      change exp (2*(g*2*sqrt 2-N)+D*(1+log (1+2))) ≤ C * exp (-c*m)
      rw [show (1:ℝ)+2 = 3 by norm_num,
        show 2*(g*2*sqrt 2-N)+D*(1+log 3) = H-2*N by unfold H; ring,
        exp_sub, div_eq_mul_inv, ← exp_neg]
      exact mul_le_mul hCH (exp_le_exp.mpr (by linarith)) (exp_nonneg _) (zero_le_one.trans hC₁)
    · let u := m*v-p
      have h₂p : 2*p < m*v := by
        have h := mul_lt_mul_of_pos_right (lt_of_not_ge hm') hv
        have he : (2*κ*N)*v = 2*p := by
          calc
            _ = 2*κ*(N*v) := by ring
            _ = _ := by rw [hNv]; ring
        rwa [he] at h
      have hup : p ≤ u := by unfold u; linarith
      have hU : 1 ≤ u := by linarith only [hup,hp]
      have hu' : m*v/2 ≤ u := by unfold u; linarith only [h₂p]
      have hS : m/(2*g*κ) ≤ u*sqrt u := by
        have h := mul_le_mul hu' (sqrt_le_sqrt hup) (sqrt_nonneg _) (by linarith : 0 ≤ u)
        refine le_trans ?_ h
        have hSc : v*sqrt p = 1/(g*κ) := by
          apply (eq_div_iff (mul_ne_zero hg.ne' hκ.ne')).mpr
          have h := (eq_div_iff hκ.ne').mp hScale
          linear_combination h
        apply le_of_eq
        calc
          m/(2*g*κ) = m/2*(v*sqrt p) := by rw [hSc]; ring
          _ = m*v/2*sqrt p := by ring
      rw [show upper = {x | u < x (rank,time)} from by
        ext x
        change -p+m*v < x (rank,time) ↔ u < x (rank,time)
        rw [show -p+m*v = u by unfold u; ring]]
      refine (airyRankedProcessLaw_oneTime_right_tail_three_halves rank time hU).trans ?_
      have heC : c*m ≤ m/(4*g*κ) := by
        have h := mul_le_mul_of_nonneg_right (min_le_right (1/κ) (1/(4*g*κ))) hm₀
        exact h.trans_eq (by ring)
      have heC' : c*m ≤ u*sqrt u/2 := by
        have h : m/(4*g*κ) = (m/(2*g*κ))/2 := by ring
        rw [h] at heC
        linarith only [heC,hS]
      rw [exp_sub, div_eq_mul_inv, ← exp_neg]
      exact mul_le_mul hCJ (exp_le_exp.mpr (by linarith)) (exp_nonneg _) (zero_le_one.trans hC₁)
  have hSub : {x : ℕ × ℝ → ℝ | m*v < |x (rank,time)+p|} ⊆ lower ∪ upper := by
    intro x hx
    change m*v < |x (rank,time)+p| at hx
    by_cases hPos : 0 ≤ x (rank,time)+p
    · right
      rw [abs_of_nonneg hPos] at hx
      change -p+m*v < x (rank,time)
      linarith
    · left
      rw [abs_of_neg (lt_of_not_ge hPos)] at hx
      change x (rank,time) ≤ -(p+m*v)
      linarith
  have hC₁ : 1 ≤ C := by unfold C; linarith only [exp_nonneg H, exp_nonneg J]
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
  have hL := hLower.trans (le_mul_of_one_le_left (exp_nonneg _) hC₁)
  exact (add_le_add hL hUpper).trans_eq (by ring)

end HalfSpaceKPZ.Polymer
