module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundaryNorm
public import HalfSpaceKPZ.Polymer.WhittakerBoundaryAbsoluteContraction

/-! # Terminal Givental contraction with an integrated profile -/

noncomputable section

public section

open Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- The terminal Givental contraction can be composed with a measurable
profile when the smaller-row absolute integrability condition holds. -/
theorem integral_whittakerGivental_terminal_compose {n : ℕ} (γ a : ℂ) (hs : (γ+a).re < 0)
    {r : ℝ} (hr : 0 < r) (u : Fin (n+1) → ℝ) {P : (Fin (n+1) → ℝ) → ℂ}
    (mP : Measurable P)
    (hPost : Integrable (fun q : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      whittakerTerminalLaplace r (whittakerLogCoordinates q.1) *
        whittakerBaxterKernel (-a) (whittakerLogCoordinates u) (whittakerLogCoordinates q.1) *
        (whittakerBaxterKernel (-γ) (whittakerLogCoordinates q.2) (whittakerLogCoordinates q.1)*P q.2))
      (volume.prod volume)) :
    (∫ x : Fin (n+2) → ℝ, whittakerTerminalLaplace r (whittakerLogCoordinates x) *
      whittakerGiventalLink γ (whittakerLogCoordinates x) (whittakerLogCoordinates u) *
        (∫ v : Fin (n+1) → ℝ, whittakerGiventalLink a (whittakerLogCoordinates x)
          (whittakerLogCoordinates v)*P v)) =
      Complex.Gamma (-(γ+a))*Complex.exp ((γ+a)*(log r:ℂ)) *
        ∫ z : Fin (n+1) → ℝ, whittakerTerminalLaplace r (whittakerLogCoordinates z)*
          whittakerBaxterKernel (-a) (whittakerLogCoordinates u) (whittakerLogCoordinates z) *
            (∫ v : Fin (n+1) → ℝ, whittakerBaxterKernel (-γ) (whittakerLogCoordinates v)
              (whittakerLogCoordinates z)*P v) := by
  let X := Fin (n+2) → ℝ
  let Y := Fin (n+1) → ℝ
  let B {m : ℕ} (x : Fin (m+1) → ℝ) := whittakerTerminalLaplace r (whittakerLogCoordinates x)
  let L (s : ℂ) (x : X) (v : Y) := whittakerGiventalLink s (whittakerLogCoordinates x) (whittakerLogCoordinates v)
  let Q (s : ℂ) (v z : Y) := whittakerBaxterKernel s (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let F (x : X) (v : Y) := B x*L γ x u*L a x v
  let G (z v : Y) := B z*Q (-a) u z*Q (-γ) v z
  let J (q : X × Y) := F q.1 q.2*P q.2
  let K (q : Y × Y) := G q.1 q.2*P q.2
  let c := Complex.Gamma (-(γ+a))*Complex.exp ((γ+a)*(log r:ℂ))
  let d := Real.Gamma (-(γ+a).re)*exp ((γ+a).re*log r)
  have hstrip : 0 < (-a-γ).re := by simp only [Complex.sub_re,Complex.neg_re,Complex.add_re] at hs ⊢; linarith
  have hd : 0 < d := mul_pos (Real.Gamma_pos_of_pos (neg_pos.mpr hs)) (exp_pos _)
  have hFnorm (v : Y) : (∫ x : X, ‖F x v‖) = d*(∫ z : Y, ‖G z v‖) :=
    integral_norm_whittakerGiventalLinks_terminalLaplace γ a hs hr u v
  have hFG (v : Y) : (∫ x : X, F x v) = c*(∫ z : Y, G z v) :=
    integral_whittakerGiventalLinks_terminalLaplace γ a hs hr
      (whittakerLogCoordinates u) (whittakerLogCoordinates v) (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _)
  have cF (v : Y) : Continuous (fun x : X ↦ F x v) := by
    have hL (s : ℂ) (w : Y) : Continuous (fun x : X ↦ L s x w) :=
      (continuous_whittakerGiventalLink_logs s).comp (continuous_id.prodMk continuous_const)
    exact (((continuous_whittakerTerminalLaplace_logs r).mul (hL γ u)).mul (hL a v))
  have hFI (v : Y) : Integrable (fun x : X ↦ F x v) := by
    have hI : Integrable (fun z : Y ↦ G z v) :=
      integrable_whittakerBaxterKernel_shared_output_terminal (-a) (-γ) hstrip u v hr.le
    have hSupport : Function.support (fun z : Y ↦ ‖G z v‖) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rw [Function.mem_support,norm_ne_zero_iff]
      unfold G B Q whittakerTerminalLaplace whittakerBaxterKernel
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    have hPos : 0 < (∫ z : Y, ‖G z v‖) := by
      apply (integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hI.norm).mpr
      rw [hSupport]
      exact Measure.measure_univ_pos.mpr (NeZero.ne _)
    by_contra h
    have hNot : ¬ Integrable (fun x : X ↦ ‖F x v‖) := fun hi ↦
      (integrable_norm_iff (cF v).aestronglyMeasurable).mp hi |> h
    have hzero := integral_undef hNot
    rw [hFnorm v] at hzero
    exact (mul_pos hd hPos).ne' hzero
  have mB : Measurable (fun x : X ↦ B x) := (continuous_whittakerTerminalLaplace_logs r).measurable
  have mLγ : Measurable (fun x : X ↦ L γ x u) :=
    ((continuous_whittakerGiventalLink_logs γ).comp (continuous_id.prodMk continuous_const)).measurable
  have mLa : Measurable (fun q : X × Y ↦ L a q.1 q.2) :=
    (continuous_whittakerGiventalLink_logs a).measurable
  have mFst : Measurable (Prod.fst : X × Y → X) := measurable_fst
  have mSnd : Measurable (Prod.snd : X × Y → Y) := measurable_snd
  have mB' := mB.comp mFst
  have mLγ' := mLγ.comp mFst
  have mP' := mP.comp mSnd
  have mJ : Measurable J := ((mB'.mul mLγ').mul mLa).mul mP'
  have hK : Integrable K ((volume : Measure Y).prod volume) := by
    have he (q : Y × Y) : K q = B q.1*Q (-a) u q.1*(Q (-γ) q.2 q.1*P q.2) := by unfold K G; ring
    change Integrable (fun q : Y × Y ↦ K q) _
    simp_rw [he]
    exact hPost
  have hJ : Integrable J ((volume : Measure X).prod volume) := by
    apply integrable_swap_iff.mp
    refine (integrable_prod_iff (mJ.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun v ↦ ?_
      change Integrable (fun x : X ↦ F x v*P v)
      exact (hFI v).mul_const _
    · have hN (v : Y) : (∫ x : X, ‖J (x,v)‖) = d*(∫ z : Y, ‖K (z,v)‖) := by
        simp only [J,K,norm_mul,integral_mul_const,hFnorm]
        ring
      have h := hK.swap.norm.integral_prod_left.const_mul d
      exact h.congr (ae_of_all _ fun v ↦ (hN v).symm)
  change (∫ x : X, B x*L γ x u*(∫ v : Y, L a x v*P v)) =
    c*∫ z : Y, B z*Q (-a) u z*(∫ v : Y, Q (-γ) v z*P v)
  have hLeft (x : X) : B x*L γ x u*(∫ v : Y, L a x v*P v) = ∫ v : Y, J (x,v) := by
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    unfold J F
    ring
  have hRight (z : Y) : B z*Q (-a) u z*(∫ v : Y, Q (-γ) v z*P v) = ∫ v : Y, K (z,v) := by
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    unfold K G
    ring
  simp_rw [hLeft,hRight]
  rw [integral_integral_swap (f := fun x v ↦ J (x,v)) hJ,
    integral_integral_swap (f := fun z v ↦ K (z,v)) hK,← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  change (∫ x : X, F x v*P v) = c*(∫ z : Y, G z v*P v)
  rw [integral_mul_const,integral_mul_const,hFG]
  ring

end HalfSpaceKPZ.Polymer
