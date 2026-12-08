import AggarwalHuang.InverseHeightMaximumPrinciple

/-!
# A maximum principle with vertical drift
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def verticalDriftEllipticOperator (a b : ℝ × ℝ → ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  inverseHeightSecondT U p+a p*inverseHeightSecondY U p+b p*inverseHeightPartialY U p

theorem verticalDriftEllipticOperator_maximum_principle
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContinuousOn U (closure Ω)) (hU₂ : ContDiffOn ℝ 2 U Ω)
    {a b : ℝ × ℝ → ℝ} (ha : ∀ p ∈ Ω, 0 ≤ a p)
    (hEquation : ∀ p ∈ Ω, 0 ≤ verticalDriftEllipticOperator a b U p)
    (hBoundary : ∀ p ∈ frontier Ω, U p ≤ 0) : ∀ p ∈ closure Ω, U p ≤ 0 := by
  intro p hp
  by_contra hFail
  have hPos : 0 < U p := lt_of_not_ge hFail
  have hK : IsCompact (closure Ω) := hBound.isCompact_closure
  obtain ⟨M,hM⟩ := (hK.image (continuous_fst.pow 2)).bddAbove
  let R := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hSquare (q : ℝ × ℝ) (hq : q ∈ closure Ω) : q.1^2 ≤ R :=
    (hM (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  let ε := U p/(2*R)
  have hε : 0 < ε := div_pos hPos (by positivity)
  let V (q : ℝ × ℝ) := U q+ε*q.1^2
  have hV : ContinuousOn V (closure Ω) :=
    hU.add ((continuous_const.mul (continuous_fst.pow 2)).continuousOn)
  obtain ⟨q,hq,hMax⟩ := hK.exists_isMaxOn ⟨p,hp⟩ hV
  have hTop : ε*R < V q := by
    have h : V p ≤ V q := hMax hp
    have hLower : U p ≤ V p := le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg p.1))
    have hHalf : ε*R = U p/2 := by dsimp only [ε]; field_simp [hR.ne']
    rw [hHalf]
    linarith only [h,hLower,hPos]
  have hqΩ : q ∈ Ω := by
    by_contra h
    have hFront : q ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hq,subset_closure h⟩
    have hb := hBoundary q hFront
    have hVB : V q ≤ ε*R := by
      have hS := mul_le_mul_of_nonneg_left (hSquare q hq) hε.le
      dsimp only [V]
      linarith only [hb,hS]
    exact hTop.not_ge hVB
  have hMaxLocal : IsLocalMax V q := hMax.isLocalMax
    (mem_of_superset (hΩ.mem_nhds hqΩ) subset_closure)
  have hContV : ContinuousAt V q := hV.continuousAt
    (mem_of_superset (hΩ.mem_nhds hqΩ) subset_closure)
  have hUt : ContDiffAt ℝ 2 (fun t : ℝ => U (t,q.2)) q.1 :=
    (hU₂.contDiffAt (hΩ.mem_nhds hqΩ)).comp q.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hUy : ContDiffAt ℝ 2 (fun y : ℝ => U (q.1,y)) q.2 :=
    (hU₂.contDiffAt (hΩ.mem_nhds hqΩ)).comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hYCont : ContinuousAt (fun y : ℝ => (q.1,y)) q.2 := by fun_prop
  have hTCont : ContinuousAt (fun t : ℝ => (t,q.2)) q.1 := by fun_prop
  have hY : IsLocalMax (fun y : ℝ => V (q.1,y)) q.2 := by
    have h := hMaxLocal.comp_continuous hYCont
    exact h
  have hT : IsLocalMax (fun t : ℝ => V (t,q.2)) q.1 := by
    have h := hMaxLocal.comp_continuous hTCont
    exact h
  have hFirstY : inverseHeightPartialY U q = 0 := by
    have H := hY.deriv_eq_zero
    simpa only [V,inverseHeightPartialY,deriv_add_const] using H
  have hYY : inverseHeightSecondY U q ≤ 0 := by
    have hC := hContV.comp hYCont
    have H := secondDeriv_nonpos_of_localMax hY hC
    simpa only [V,inverseHeightSecondY,deriv_add_const'] using H
  have hTT : inverseHeightSecondT U q+2*ε ≤ 0 := by
    have hC := hContV.comp hTCont
    have H := secondDeriv_nonpos_of_localMax hT hC
    have hNear := hUt.eventually (by norm_num)
    have hD : deriv (fun t => V (t,q.2)) =ᶠ[𝓝 q.1]
        (fun t => deriv (fun t => U (t,q.2)) t+ε*(2*t)) := by
      filter_upwards [hNear] with t ht
      have h := (ht.differentiableAt (by norm_num)).hasDerivAt.add
        (((hasDerivAt_id t).pow 2).const_mul ε)
      have h' := h.deriv
      change deriv (fun u : ℝ => V (u,q.2)) t = _ at h'
      simpa only [id_eq,mul_one,pow_one,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide] using h'
    have hD2 := ((contDiffAt_deriv_differentiable hUt).hasDerivAt.add
      (((hasDerivAt_id q.1).const_mul 2).const_mul ε)).deriv
    have hD2' : deriv (fun t => deriv (fun t => U (t,q.2)) t+ε*(2*t)) q.1 =
        inverseHeightSecondT U q+2*ε := by
      change deriv (fun t => deriv (fun t => U (t,q.2)) t+ε*(2*t)) q.1 = _ at hD2
      simpa only [id_eq,mul_one,mul_comm ε 2,inverseHeightSecondT] using hD2
    rw [hD.deriv_eq,hD2'] at H
    exact H
  have hEq := hEquation q hqΩ
  dsimp only [verticalDriftEllipticOperator] at hEq
  rw [hFirstY,mul_zero,add_zero] at hEq
  have hSign : a q*inverseHeightSecondY U q ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ha q hqΩ) hYY
  linarith only [hTT,hEq,hSign,hε]

end

end AggarwalHuang
