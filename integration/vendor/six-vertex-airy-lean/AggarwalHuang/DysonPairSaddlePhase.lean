import AggarwalHuang.DysonPairSaddleSlope

/-!
# Local cubic and quadratic bounds along the tilted conjugate-saddle paths
-/

namespace AggarwalHuang

open Complex Set
open scoped Interval

noncomputable section

private theorem antitoneOn_interval_of_derivative_nonpos {H : ℝ → ℝ} {a b : ℝ}
    (h : ∀ q ∈ Icc a b, ∃ d : ℝ, HasDerivAt H d q ∧ d≤0) :
    AntitoneOn H (Icc a b) := by
  have hC : ContinuousOn H (Icc a b) := fun q hq =>
    ((h q hq).choose_spec.1.continuousAt).continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hC ?_ ?_
  · intro q hq
    have hq' := interior_subset hq
    exact (h q hq').choose_spec.1.differentiableAt.differentiableWithinAt
  · intro q hq
    obtain ⟨d,hd,hd'⟩ := h q (interior_subset hq)
    rw [hd.deriv]
    exact hd'

private theorem monotoneOn_interval_of_derivative_nonneg {H : ℝ → ℝ} {a b : ℝ}
    (h : ∀ q ∈ Icc a b, ∃ d : ℝ, HasDerivAt H d q ∧ 0≤d) :
    MonotoneOn H (Icc a b) := by
  have h' : AntitoneOn (fun q => -H q) (Icc a b) := by
    apply antitoneOn_interval_of_derivative_nonpos
    intro q hq
    obtain ⟨d,hd,hd'⟩ := h q hq
    exact ⟨-d,hd.neg,neg_nonpos.mpr hd'⟩
  intro r hr s hs hrs
  exact neg_le_neg_iff.mp (h' hr hs hrs)

/-- The two local contours through an upper conjugate saddle gain
opposite signed phase, cubic on the outward portion and quadratic
between the saddle and the real axis. -/
theorem signed_re_finiteDysonPhase_pairRay_le {n : ℕ} {x : Fin n → ℝ}
    {t u v σ ρ : ℝ} (ht : 0<t) (hv : 0<v) (hσ : σ^2=1)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (hBand : ∀ q ∈ [[0,ρ]], v+q∈Icc (0:ℝ) (1/8))
    (hNodes : ∀ q ∈ [[0,ρ]], ∀ i, u+σ*q/2-x i∈Icc (1/2:ℝ) (3/2)) :
    let y := dysonGraphEdge t x u v
    let z := (u:ℂ)+(v:ℂ)*I
    σ*((finiteDysonPhase t y x (dysonPairSaddleRay σ u v ρ)).re-(finiteDysonPhase t y x z).re) ≤
      -t⁻¹*(v*ρ^2/40+(max ρ 0)^3/15) := by
  intro y z
  let H (q : ℝ) := σ*(finiteDysonPhase t y x (dysonPairSaddleRay σ u v q)).re
  have h0 : H 0=σ*(finiteDysonPhase t y x z).re := by simp [H,z,dysonPairSaddleRay]
  rw [mul_sub]
  change H ρ-σ*(finiteDysonPhase t y x z).re ≤ _
  rw [← h0]
  have hDeriv (q : ℝ) (hq : q∈[[0,ρ]]) :
      ∃ d : ℝ, HasDerivAt H d q ∧
        (0≤q → d≤ -(t⁻¹/5)*(q^2+v*q)) ∧ (q≤0 → t⁻¹/20*v*(-q)≤d) :=
    hasDerivAt_signed_re_finiteDysonPhase_pairRay x ht hv hσ hMass (hBand q hq) (hNodes q hq)
  rcases le_or_gt 0 ρ with hρ | hρ
  · rw [max_eq_left hρ]
    let P (q : ℝ) := t⁻¹*(q^3/15+v*q^2/10)
    have hP (q : ℝ) : HasDerivAt P (t⁻¹/5*(q^2+v*q)) q := by
      have hq := hasDerivAt_id q
      have hh := (((hq.pow 3).div_const 15).add
        (((hq.pow 2).const_mul v).div_const 10)).const_mul t⁻¹
      convert hh using 1
      · rfl
      · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
        ring
    have hAnti : AntitoneOn (H+P) (Icc 0 ρ) := by
      apply antitoneOn_interval_of_derivative_nonpos
      intro q hq
      obtain ⟨d,hd,hD,-⟩ := hDeriv q (by rwa [uIcc_of_le hρ])
      exact ⟨_,hd.add (hP q),by linarith only [hD hq.1]⟩
    have hh := hAnti (show 0∈Icc 0 ρ from ⟨le_rfl,hρ⟩)
      (show ρ∈Icc 0 ρ from ⟨hρ,le_rfl⟩) hρ
    have hP0 : P 0=0 := by simp [P]
    simp only [Pi.add_apply,hP0,add_zero] at hh
    have hvP : 0≤t⁻¹*v*ρ^2 := by positivity
    dsimp only [P] at hh
    nlinarith only [hh,hvP]
  · rw [max_eq_right hρ.le]
    let P (q : ℝ) := t⁻¹*v*q^2/40
    have hP (q : ℝ) : HasDerivAt P (t⁻¹*v*q/20) q := by
      have hh := ((((hasDerivAt_id q).pow 2).const_mul (t⁻¹*v)).div_const 40)
      convert hh using 1
      · rfl
      · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
        ring
    have hMono : MonotoneOn (H+P) (Icc ρ 0) := by
      apply monotoneOn_interval_of_derivative_nonneg
      intro q hq
      obtain ⟨d,hd,-,hD⟩ := hDeriv q (by rwa [uIcc_comm,uIcc_of_le hρ.le])
      exact ⟨_,hd.add (hP q),by linarith only [hD hq.2]⟩
    have hh := hMono (show ρ∈Icc ρ 0 from ⟨le_rfl,hρ.le⟩)
      (show 0∈Icc ρ 0 from ⟨hρ.le,le_rfl⟩) hρ.le
    have hP0 : P 0=0 := by simp [P]
    simp only [Pi.add_apply,hP0,add_zero] at hh
    dsimp only [P] at hh
    simp only [zero_pow (by decide : 3 ≠ 0),zero_div,add_zero]
    nlinarith only [hh]

/-- A uniform local steep-phase bound for the small-support Dyson family
on the right-hand bulk saddle. -/
theorem smallSupport_signed_re_finiteDysonPhase_pairRay_le {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {t u v σ ρ : ℝ}
    (ht : 0<t) (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hσ : σ^2=1) (hMass : dysonHeightMass x u v=t⁻¹)
    (hρ : ρ∈Icc (-v) (1/8-v)) :
    let y := dysonGraphEdge t x u v
    let z := (u:ℂ)+(v:ℂ)*I
    σ*((finiteDysonPhase t y x (dysonPairSaddleRay σ u v ρ)).re-(finiteDysonPhase t y x z).re) ≤
      -t⁻¹*(v*ρ^2/40+(max ρ 0)^3/15) := by
  apply signed_re_finiteDysonPhase_pairRay_le ht hv hσ hMass
  · intro q hq
    have hI : q∈Icc (-v) (1/8-v) := by
      have h0 : 0∈Icc (-v) (1/8-v) := ⟨by linarith,by linarith⟩
      exact (uIcc_subset_Icc h0 hρ) hq
    exact ⟨by linarith [hI.1],by linarith [hI.2]⟩
  · intro q hq i
    have hq' : q∈Icc (-v) (1/8-v) := by
      have h0 : 0∈Icc (-v) (1/8-v) := ⟨by linarith,by linarith⟩
      exact (uIcc_subset_Icc h0 hρ) hq
    have hAbsQ : |q|≤(1/8:ℝ) := abs_le.mpr ⟨by linarith [hq'.1],by linarith [hq'.2]⟩
    have hAbsσ : |σ|=1 := by rw [← Real.sqrt_sq_eq_abs,hσ,Real.sqrt_one]
    have hTilt : |σ*q/2|≤(1/16:ℝ) := by
      rw [abs_div,abs_mul,hAbsσ,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    obtain ⟨htl,htu⟩ := abs_le.mp hTilt
    obtain ⟨hxl,hxu⟩ := abs_le.mp (hx i)
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩

end
end AggarwalHuang
