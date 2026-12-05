module

public import HalfSpaceKPZ.Polymer.WhittakerTerminalComposition
public import HalfSpaceKPZ.Polymer.WhittakerOddBoundaryAbsolute

/-! # A terminal Baxter potential becomes an ordinary Whittaker rank link -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The terminal potential supplies the missing reciprocal cost of a
same-width Baxter link when an outer terminal coordinate is appended. -/
theorem whittakerBaxter_absorb_terminal {n : ℕ} (p : ℂ) {r : ℝ} (hr : 0 < r)
    (u z : Fin (n+1) → ℝ) :
    whittakerTerminalLaplace r (whittakerLogCoordinates z)*
        whittakerBaxterKernel p (whittakerLogCoordinates u) (whittakerLogCoordinates z) =
      Complex.exp (p*(log r:ℂ))*whittakerGiventalLink (-p)
        (whittakerLogCoordinates (Fin.snoc (α := fun _ ↦ ℝ) u (log r))) (whittakerLogCoordinates z) := by
  let x := Fin.snoc (α := fun _ ↦ ℝ) u (log r)
  have hTotal : (∑ i : Fin (n+2), x i) = (∑ i : Fin (n+1), u i)+log r := by
    rw [Fin.sum_univ_castSucc]
    simp only [x,Fin.snoc_castSucc,Fin.snoc_last]
  have hRecip : (∑ i : Fin (n+1), exp (x i.succ)/exp (z i)) =
      (∑ i : Fin n, exp (u i.succ)/exp (z i.castSucc))+r/exp (z (Fin.last n)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [x,← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,exp_log hr]
  have hQ : (∑ i : Fin (n+1), if i.val = 0 then (0:ℝ) else exp (u i)/exp (z (previousIndex i))) =
      (∑ i : Fin n, exp (u i.succ)/exp (z i.castSucc)) := by
    rw [Fin.sum_univ_succ]
    have hPred (i : Fin n) : previousIndex i.succ = i.castSucc := Fin.ext (by simp [previousIndex])
    simp [hPred]
  change _ = Complex.exp (p*(log r:ℂ))*whittakerGiventalLink (-p)
    (whittakerLogCoordinates x) (whittakerLogCoordinates z)
  simp only [whittakerTerminalLaplace,whittakerBaxterKernel,whittakerGiventalLink,whittakerLogCoordinates,
    Real.log_exp,← Complex.exp_add,Finset.sum_add_distrib,hQ,hRecip,hTotal]
  simp only [x,Fin.snoc_castSucc]
  congr 1
  push_cast
  ring

/-- A terminal same-width kernel is absolutely integrable against any
Whittaker spectral character. -/
theorem integrable_whittakerTerminalBaxter_grskWhittaker {n : ℕ} (p : ℂ)
    (ν : Fin (n+1) → ℂ) {r : ℝ} (hr : 0 < r) (u : Fin (n+1) → ℝ) :
    Integrable (fun z : Fin (n+1) → ℝ ↦ whittakerTerminalLaplace r (whittakerLogCoordinates z)*
      whittakerBaxterKernel p (whittakerLogCoordinates u) (whittakerLogCoordinates z)*
      grskComplexWhittakerIntegral ν (fun i ↦ -z i)) := by
  let ν' := Fin.snoc (α := fun _ ↦ ℂ) ν (-p)
  let u' := Fin.snoc (α := fun _ ↦ ℝ) u (log r)
  have hI := integrable_whittakerGiventalLink_grskComplexWhittakerIntegral ν' u'
  simp only [ν',Fin.snoc_castSucc,Fin.snoc_last] at hI
  simp_rw [whittakerBaxter_absorb_terminal p hr,mul_assoc]
  exact hI.const_mul _

/-- The left leg of the harmonic boundary pairing evaluates the same
Whittaker function with the last spatial coordinate pinned at the rate. -/
theorem integral_whittakerTerminalGivental_zero_grskWhittaker {n : ℕ}
    (ρ : Fin (n+2) → ℂ) (hρ : ∀ i, (ρ i).re < 0) {r : ℝ} (hr : 0 < r) (u : Fin (n+1) → ℝ) :
    (∫ x : Fin (n+2) → ℝ, whittakerTerminalLaplace r (whittakerLogCoordinates x)*
      whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates u)*
        grskComplexWhittakerIntegral ρ (fun i ↦ -x i)) =
      (∏ i, Complex.Gamma (-ρ i))*
        grskComplexWhittakerIntegral ρ (fun i ↦ -Fin.snoc (α := fun _ ↦ ℝ) u (log r) i) := by
  let Y := Fin (n+1) → ℝ
  let X := Fin (n+2) → ℝ
  let l := ρ (Fin.last (n+1))
  let ν (i : Fin (n+1)) := ρ i.castSucc
  let P (v : Y) := grskComplexWhittakerIntegral ν (fun i ↦ -v i)
  let P₀ (v : Y) := grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -v i)
  let B {m : ℕ} (x : Fin (m+1) → ℝ) := whittakerTerminalLaplace r (whittakerLogCoordinates x)
  let Q (p : ℂ) (v z : Y) := whittakerBaxterKernel p (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let L (p : ℂ) (x : X) (v : Y) := whittakerGiventalLink p (whittakerLogCoordinates x) (whittakerLogCoordinates v)
  let F (t : Y × Y) := B t.1*Q (-l) u t.1*(Q 0 t.2 t.1*P t.2)
  let C₀ := ∏ i : Fin (n+1), Real.Gamma (-(ν i).re)
  let γ₀ := ∏ i : Fin (n+1), Complex.Gamma (-ν i)
  have hl : l.re < 0 := hρ _
  have hν (i : Fin (n+1)) : 0 < -(ν i).re := neg_pos.mpr (hρ i.castSucc)
  have mP : Measurable P := (measurable_grskComplexWhittakerIntegral ν).comp (by fun_prop)
  have hAdj (z : Y) := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n 0 ν
    (fun i ↦ by simpa only [zero_sub,Complex.neg_re] using hν i) z
  have hF : Integrable F ((volume : Measure Y).prod volume) := by
    have mB : Measurable (fun z : Y ↦ B z) := (continuous_whittakerTerminalLaplace_logs r).measurable
    have mQ (p : ℂ) : Measurable (fun w : Y × Y ↦ Q p w.1 w.2) :=
      (continuous_whittakerBaxterKernel_logs p).measurable
    have m1 : Measurable (fun w : Y × Y ↦ (u,w.1)) := measurable_const.prodMk measurable_fst
    have m2 : Measurable (Prod.fst : Y × Y → Y) := measurable_fst
    have m3 : Measurable (Prod.snd : Y × Y → Y) := measurable_snd
    have m4 : Measurable (Prod.swap : Y × Y → Y × Y) := measurable_swap
    have mB' := mB.comp m2
    have mQ₁ := (mQ (-l)).comp m1
    have mQ₂ := (mQ 0).comp m4
    have mP' := mP.comp m3
    have mF : Measurable F := (mB'.mul mQ₁).mul (mQ₂.mul mP')
    have hI : Integrable (fun z : Y ↦ C₀*‖B z*Q (-l) u z*P₀ z‖) :=
      (integrable_whittakerTerminalBaxter_grskWhittaker (-l) (fun i ↦ ((ν i).re:ℂ)) hr u).norm.const_mul C₀
    refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun z ↦ ?_
      change Integrable (fun v : Y ↦ B z*Q (-l) u z*(Q 0 v z*P v))
      exact ((hAdj z).1).const_mul _
    · refine hI.mono' mF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hZ : (∫ v : Y, ‖F (z,v)‖) = ‖B z*Q (-l) u z‖*(∫ v : Y, ‖Q 0 v z*P v‖) := by
        change (∫ v : Y, ‖B z*Q (-l) u z*(Q 0 v z*P v)‖) = _
        simp_rw [norm_mul (B z*Q (-l) u z),integral_const_mul]
      rw [hZ]
      have hBound := integral_whittakerAdjointBaxter_norm_le 0 ν (fun i ↦ by simpa only [zero_sub] using hν i) z
      simp only [zero_sub,Complex.ofReal_zero] at hBound
      calc
        _ ≤ ‖B z*Q (-l) u z‖*(C₀*‖P₀ z‖) := mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
        _ = _ := by rw [norm_mul (B z*Q (-l) u z)]; ring
  have h := integral_whittakerGivental_terminal_compose 0 l (by simpa only [zero_add] using hl) hr u mP
    (by simpa only [neg_zero] using hF)
  simp only [zero_add,neg_zero] at h
  have hRec (x : X) : (∫ v : Y, L l x v*P v) = grskComplexWhittakerIntegral ρ (fun i ↦ -x i) :=
    rank_step_log_integral ρ x
  have hEig (z : Y) : (∫ v : Y, Q 0 v z*P v) = γ₀*P z := by
    simpa only [Q,P,γ₀,zero_sub] using (hAdj z).2
  change (∫ x : X, B x*L 0 x u*(∫ v : Y, L l x v*P v)) =
    Complex.Gamma (-l)*Complex.exp (l*(log r:ℂ))*(∫ z : Y, B z*Q (-l) u z*(∫ v : Y, Q 0 v z*P v)) at h
  simp_rw [hRec,hEig] at h
  have hR (z : Y) : B z*Q (-l) u z*(γ₀*P z) =
      (γ₀*Complex.exp (-l*(log r:ℂ)))*(L l (Fin.snoc (α := fun _ ↦ ℝ) u (log r)) z*P z) := by
    rw [show B z*Q (-l) u z = Complex.exp (-l*(log r:ℂ))*L l (Fin.snoc (α := fun _ ↦ ℝ) u (log r)) z by
      simpa only [neg_neg] using whittakerBaxter_absorb_terminal (-l) hr u z]
    ring
  simp_rw [hR,integral_const_mul,hRec] at h
  change (∫ x : X, B x*L 0 x u*grskComplexWhittakerIntegral ρ (fun i ↦ -x i)) = _
  rw [h,Fin.prod_univ_castSucc]
  have hExp : Complex.exp (l*(log r:ℂ))*Complex.exp (-l*(log r:ℂ)) = 1 := by
    rw [← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
  calc
    _ = (γ₀*Complex.Gamma (-l))*(Complex.exp (l*(log r:ℂ))*Complex.exp (-l*(log r:ℂ)))*
      grskComplexWhittakerIntegral ρ (fun i ↦ -Fin.snoc (α := fun _ ↦ ℝ) u (log r) i) := by ring
    _ = _ := by rw [hExp,mul_one]

end HalfSpaceKPZ.Polymer
