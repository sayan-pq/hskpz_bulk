import AggarwalHuang.ContinuumInverseHeightPDE
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.Compact

/-!
# The maximum principle for the inverse-height equation
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def inverseHeightPartialY (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => F (p.1,y)) p.2

def inverseHeightSecondT (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun t => F (t,p.2))) p.1

def inverseHeightSecondY (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun y => F (p.1,y))) p.2

def SatisfiesInverseHeightEquation (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  inverseHeightSecondT F p + Real.pi^2 * (inverseHeightPartialY F p)⁻¹^4 *
    inverseHeightSecondY F p = 0

theorem secondDeriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hMax : IsLocalMax f x) (hCont : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hPos : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hMin := isLocalMin_of_deriv_deriv_pos hPos hMax.deriv_eq_zero hCont
  have hEq : f =ᶠ[𝓝 x] (fun _ => f x) := (hMax.and hMin).mono
    (fun y hy => le_antisymm hy.1 hy.2)
  have hZero := hEq.deriv.deriv_eq
  simp only [deriv_const',deriv_const] at hZero
  exact hPos.ne' hZero

theorem contDiffAt_deriv_differentiable {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have H : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (1:ℝ)) x :=
    (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  exact H.differentiableAt (by norm_num)

theorem inverseHeightEquation_comparison
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    {F G : ℝ × ℝ → ℝ} (hF : ContinuousOn F (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hF₂ : ContDiffOn ℝ 2 F Ω) (hG₂ : ContDiffOn ℝ 2 G Ω)
    (hFEq : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hGEq : ∀ p ∈ Ω, SatisfiesInverseHeightEquation G p)
    (hBoundary : ∀ p ∈ frontier Ω, F p ≤ G p) :
    ∀ p ∈ closure Ω, F p ≤ G p := by
  intro p hp
  by_contra hFail
  have hDiff : 0 < F p-G p := sub_pos.mpr (lt_of_not_ge hFail)
  have hK : IsCompact (closure Ω) := hBound.isCompact_closure
  obtain ⟨M,hM⟩ := (hK.image (continuous_fst.pow 2)).bddAbove
  let R := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hSquare (q : ℝ × ℝ) (hq : q ∈ closure Ω) : q.1^2 ≤ R :=
    (hM (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  let ε := (F p-G p)/(2*R)
  have hε : 0 < ε := div_pos hDiff (by positivity)
  let U (q : ℝ × ℝ) := F q-G q+ε*q.1^2
  have hU : ContinuousOn U (closure Ω) :=
    (hF.sub hG).add ((continuous_const.mul (continuous_fst.pow 2)).continuousOn)
  obtain ⟨q,hq,hMax⟩ := hK.exists_isMaxOn ⟨p,hp⟩ hU
  have hTop : ε*R < U q := by
    have h : U p ≤ U q := hMax hp
    have hLower : F p-G p ≤ U p := le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg p.1))
    have hHalf : ε*R = (F p-G p)/2 := by dsimp only [ε]; field_simp [hR.ne']
    rw [hHalf]
    linarith only [h,hLower,hDiff]
  have hqΩ : q ∈ Ω := by
    by_contra h
    have hFront : q ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hq,subset_closure h⟩
    have hb := hBoundary q hFront
    have hUB : U q ≤ ε*R := by
      have hS := mul_le_mul_of_nonneg_left (hSquare q hq) hε.le
      dsimp only [U]
      linarith only [hb,hS]
    exact hTop.not_ge hUB
  have hMaxLocal : IsLocalMax U q := hMax.isLocalMax
    (mem_of_superset (hΩ.mem_nhds hqΩ) subset_closure)
  have hContU : ContinuousAt U q := hU.continuousAt
    (mem_of_superset (hΩ.mem_nhds hqΩ) subset_closure)
  have hFt : ContDiffAt ℝ 2 (fun t : ℝ => F (t,q.2)) q.1 :=
    (hF₂.contDiffAt (hΩ.mem_nhds hqΩ)).comp q.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hGt : ContDiffAt ℝ 2 (fun t : ℝ => G (t,q.2)) q.1 :=
    (hG₂.contDiffAt (hΩ.mem_nhds hqΩ)).comp q.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hFy : ContDiffAt ℝ 2 (fun y : ℝ => F (q.1,y)) q.2 :=
    (hF₂.contDiffAt (hΩ.mem_nhds hqΩ)).comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hGy : ContDiffAt ℝ 2 (fun y : ℝ => G (q.1,y)) q.2 :=
    (hG₂.contDiffAt (hΩ.mem_nhds hqΩ)).comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hPairY : ContinuousAt (fun y : ℝ => (q.1, y)) q.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hPairT : ContinuousAt (fun t : ℝ => (t, q.2)) q.1 :=
    continuousAt_id.prodMk continuousAt_const
  have hY : IsLocalMax (fun y : ℝ => U (q.1,y)) q.2 :=
    hMaxLocal.comp_continuous (g := fun y : ℝ => (q.1, y)) hPairY
  have hT : IsLocalMax (fun t : ℝ => U (t,q.2)) q.1 :=
    hMaxLocal.comp_continuous (g := fun t : ℝ => (t, q.2)) hPairT
  have hFirstY : inverseHeightPartialY F q = inverseHeightPartialY G q := by
    have H := hY.deriv_eq_zero
    have hDer := (((hFy.differentiableAt (by norm_num)).hasDerivAt.sub
      (hGy.differentiableAt (by norm_num)).hasDerivAt).add_const (ε*q.1^2)).deriv
    change deriv (fun y => (F (q.1,y)-G (q.1,y))+ε*q.1^2) q.2 = 0 at H
    have hD := hDer.symm.trans (by simpa only [Pi.sub_apply] using H)
    exact sub_eq_zero.mp hD
  have hSecond (f g : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f q.2) (hg : ContDiffAt ℝ 2 g q.2)
      (c : ℝ) :
      deriv (deriv (fun y => f y-g y+c)) q.2 =
        deriv (deriv f) q.2-deriv (deriv g) q.2 := by
    have hNear := hf.eventually (by norm_num)
    have hNear' := hg.eventually (by norm_num)
    have hDer : deriv (fun y => f y-g y+c) =ᶠ[𝓝 q.2] (fun y => deriv f y-deriv g y) := by
      filter_upwards [hNear,hNear'] with y hfy hgy
      exact (((hfy.differentiableAt (by norm_num)).hasDerivAt.sub
        (hgy.differentiableAt (by norm_num)).hasDerivAt).add_const c).deriv
    rw [hDer.deriv_eq]
    exact ((contDiffAt_deriv_differentiable hf).hasDerivAt.sub
      (contDiffAt_deriv_differentiable hg).hasDerivAt).deriv
  have hYY : inverseHeightSecondY F q-inverseHeightSecondY G q ≤ 0 := by
    have H := secondDeriv_nonpos_of_localMax hY
      (hContU.comp' hPairY)
    rw [hSecond _ _ hFy hGy (ε*q.1^2)] at H
    exact H
  have hTT : inverseHeightSecondT F q-inverseHeightSecondT G q+2*ε ≤ 0 := by
    have H := secondDeriv_nonpos_of_localMax hT
      (hContU.comp' hPairT)
    have hNearF := hFt.eventually (by norm_num)
    have hNearG := hGt.eventually (by norm_num)
    have hD : deriv (fun t => U (t,q.2)) =ᶠ[𝓝 q.1]
        (fun t => deriv (fun t => F (t,q.2)) t-deriv (fun t => G (t,q.2)) t+ε*(2*t)) := by
      filter_upwards [hNearF,hNearG] with t htF htG
      have h := ((htF.differentiableAt (by norm_num)).hasDerivAt.sub
        (htG.differentiableAt (by norm_num)).hasDerivAt).add
        (((hasDerivAt_id t).pow 2).const_mul ε)
      have hFun :
          (fun w => F (w,q.2) - G (w,q.2) + ε * w^2) = (fun w => U (w,q.2)) := rfl
      rw [← hFun]
      convert h.deriv using 1
      · rfl
      · simp only [id_eq, mul_one, pow_one, Nat.cast_ofNat, show (2:ℕ)-1=1 by decide]
    have hD2 := (((contDiffAt_deriv_differentiable hFt).hasDerivAt.sub
      (contDiffAt_deriv_differentiable hGt).hasDerivAt).add
      (((hasDerivAt_id q.1).const_mul 2).const_mul ε)).deriv
    have hD2' : deriv (fun t => deriv (fun t => F (t,q.2)) t-
        deriv (fun t => G (t,q.2)) t+ε*(2*t)) q.1 =
        inverseHeightSecondT F q-inverseHeightSecondT G q+2*ε := by
      convert hD2 using 1
      · rfl
      · simp only [id_eq, mul_one, mul_comm ε 2, inverseHeightSecondT]
    rw [hD.deriv_eq,hD2'] at H
    exact H
  have hEquation : inverseHeightSecondT F q-inverseHeightSecondT G q+
      (Real.pi^2*(inverseHeightPartialY F q)⁻¹^4)*
        (inverseHeightSecondY F q-inverseHeightSecondY G q) = 0 := by
    have hF := hFEq q hqΩ
    have hG := hGEq q hqΩ
    unfold SatisfiesInverseHeightEquation at hF hG
    rw [← hFirstY] at hG
    linarith only [hF,hG]
  have hSign : (Real.pi^2*(inverseHeightPartialY F q)⁻¹^4)*
      (inverseHeightSecondY F q-inverseHeightSecondY G q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hYY
  linarith only [hTT,hEquation,hSign,hε]

theorem SatisfiesInverseHeightEquation.add_const {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : SatisfiesInverseHeightEquation F p) (c : ℝ) :
    SatisfiesInverseHeightEquation (fun q => F q+c) p := by
  simpa only [SatisfiesInverseHeightEquation,inverseHeightPartialY,inverseHeightSecondT,
    inverseHeightSecondY,deriv_add_const,deriv_add_const'] using hF

theorem inverseHeightEquation_uniform_comparison
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    {F G : ℝ × ℝ → ℝ} (hF : ContinuousOn F (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hF₂ : ContDiffOn ℝ 2 F Ω) (hG₂ : ContDiffOn ℝ 2 G Ω)
    (hFEq : ∀ p ∈ Ω, SatisfiesInverseHeightEquation F p)
    (hGEq : ∀ p ∈ Ω, SatisfiesInverseHeightEquation G p)
    {M : ℝ} (hBoundary : ∀ p ∈ frontier Ω, |F p-G p| ≤ M) :
    ∀ p ∈ closure Ω, |F p-G p| ≤ M := by
  intro p hp
  have hUpper : F p ≤ G p+M := inverseHeightEquation_comparison hΩ hBound hF
    (hG.add continuousOn_const) hF₂ (hG₂.add contDiffOn_const) hFEq
    (fun q hq => (hGEq q hq).add_const M)
    (fun q hq => by
      change F q ≤ G q + M
      calc
        F q = (F q - G q) + G q := (sub_add_cancel _ _).symm
        _ ≤ M + G q := add_le_add_left (abs_le.mp (hBoundary q hq)).2 _
        _ = G q + M := add_comm _ _) p hp
  have hLower : G p ≤ F p+M := inverseHeightEquation_comparison hΩ hBound hG
    (hF.add continuousOn_const) hG₂ (hF₂.add contDiffOn_const) hGEq
    (fun q hq => (hFEq q hq).add_const M)
    (fun q hq => by
      change G q ≤ F q + M
      linarith only [(abs_le.mp (hBoundary q hq)).1]) p hp
  exact abs_le.mpr ⟨by linarith only [hLower],by linarith only [hUpper]⟩

end

end AggarwalHuang
