import AggarwalHuang.SmallSupportDysonRightTailLog
import AggarwalHuang.SquareRootQuantileWindows

/-!
# The small-support upper tail at the highest ranks
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped Topology Interval

noncomputable section

/-- At ranks at most `log⁶(n)`, the upper end of the allowed
`log¹⁷(n) (i+1)^(-1/3)` rank window lies far enough to the right of the
edge for the direct expected-count estimate. -/
theorem eventually_smallSupport_topRank_upper_count {a bD : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ x : strictChamber (m+1), (∀ j, |x.val j| ≤ (1/100:ℝ)) →
    ∀ b ∈ Icc (99/100:ℝ) (101/100:ℝ), finiteDysonReciprocalMoment x.val b 2=criticalCount m →
    ∀ (L : ℝ) (f : ℝ → ℝ), Continuous f →
    let N := criticalCount m
    let t := N⁻¹
    let E := dysonGraphEdge t x.val b 0
    (∀ y ∈ Icc L E, a*Real.sqrt (E-y) ≤ f y ∧ f y ≤ bD*Real.sqrt (E-y)) →
    ∀ (i : Fin (m+1)) (γ : ℝ), (i.val:ℝ)+1 ≤ (Real.log N)^6 → γ ∈ Icc L E →
    (∫ y in γ..E, f y)=((i.val:ℝ)+1)/N →
    deformedDysonCountMean t x.val
      (γ+(Real.log N)^17*onScaleInverseRank i/onScaleTime (m+1)^2) ≤ Real.exp (-(Real.log N)^2) := by
  let A : ℝ := (2/3:ℝ)*a
  have hA : 0 < A := by dsimp [A]; positivity
  let C := A^(-(2/3:ℝ))
  have hC : 0 < C := Real.rpow_pos_of_pos hA _
  have hNInfinity : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hLInfinity := Real.tendsto_log_atTop.comp hNInfinity
  filter_upwards [eventually_smallSupport_dysonCountMean_right_edge_tail,
    hLInfinity.eventually_ge_atTop (1+C)] with m hTail hLog
  intro x hx b hb hMass L f hf N t E hDen i γ hi hγ hCount
  let ℓ := Real.log N
  let S := onScaleTime (m+1)
  let k : ℝ := (i.val:ℝ)+1
  have hN : 0 < N := criticalCount_pos m
  have hS : 0 < S := onScaleTime_pos (by omega)
  have hk : 0 < k := by unfold k; positivity
  change 1+C ≤ ℓ at hLog
  have hℓ : 1 ≤ ℓ := by linarith [hC]
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hDepth := edgeQuantile_depth_le_mass_rpow hf ha hDen hγ hCount
  change E-γ ≤ ((k/N)/A)^(2/3:ℝ) at hDepth
  have hD : S^2*(E-γ) ≤ C*k^(2/3:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hDepth (sq_nonneg S)).trans_eq ?_
    change onScaleTime (m+1)^2*(((k/N)/A)^(2/3:ℝ)) = _
    rw [onScaleTime_sq,Real.div_rpow (div_nonneg hk.le hN.le) hA.le,
      Real.div_rpow hk.le hN.le]
    rw [show ((m+1:ℕ):ℝ)=N by simp [N,criticalCount] ]
    change N^(2/3:ℝ)*(k^(2/3:ℝ)/N^(2/3:ℝ)/A^(2/3:ℝ)) = _
    unfold C
    rw [Real.rpow_neg hA.le]
    have hp (z : ℝ) (hz : 0 < z) : z^(2/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    field_simp [hp N hN,hp A hA]
  have hKK : k^(2/3:ℝ) ≤ ℓ^4 := by
    have hh := Real.rpow_le_rpow hk.le hi (show (0:ℝ)≤2/3 by norm_num)
    rw [← Real.rpow_natCast_mul hℓ₀.le,show (6:ℕ)*(2/3:ℝ)=4 by norm_num] at hh
    have hP : ℓ^(4:ℝ)=ℓ^(4:ℕ) := by exact_mod_cast Real.rpow_natCast ℓ 4
    simpa only [hP] using hh
  have hDepth' : S^2*(E-γ) ≤ C*ℓ^4 := hD.trans (mul_le_mul_of_nonneg_left hKK hC.le)
  have hKK' : (ℓ^2)⁻¹ ≤ onScaleInverseRank i := by
    have hh := Real.rpow_le_rpow_of_nonpos hk hi (show -(1/3:ℝ)≤0 by norm_num)
    rw [← Real.rpow_natCast_mul hℓ₀.le,show (6:ℕ)*(-(1/3:ℝ))= -(2:ℝ) by norm_num,
      Real.rpow_neg hℓ₀.le] at hh
    have hP : ℓ^(2:ℝ)=ℓ^(2:ℕ) := by exact_mod_cast Real.rpow_natCast ℓ 2
    simpa only [hP,onScaleInverseRank,k] using hh
  let ε := ℓ^17*onScaleInverseRank i
  have hErr : ℓ^15 ≤ ε := by
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hKK' (pow_nonneg hℓ₀.le _))
    rw [show (17:ℕ)=15+2 by decide,pow_add,mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos hℓ₀).ne',mul_one]
  have hP : 1 ≤ ℓ^10 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hℓ 10
  have hLarge : (C+1)*ℓ^4 ≤ ℓ^15 := by
    rw [show (15:ℕ)=11+4 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hℓ₀.le _)
    have hQ := mul_le_mul_of_nonneg_left hP hℓ₀.le
    rw [mul_one,← pow_succ'] at hQ
    exact (by linarith only [hLog] : C+1 ≤ ℓ).trans hQ
  let d := γ+ε/S^2-E
  have hd : ℓ^4/S^2 ≤ d := by
    apply (div_le_iff₀ (sq_pos_of_pos hS)).mpr
    have hE : d*S^2 = ε-S^2*(E-γ) := by unfold d; field_simp [hS.ne']; ring
    rw [hE]
    have hQ := hLarge.trans hErr
    linarith only [hQ,hDepth',show (C+1)*ℓ^4=C*ℓ^4+ℓ^4 by ring]
  have h := hTail x hx b hb hMass d hd
  change deformedDysonCountMean t x.val (E+d) ≤ Real.exp (-(Real.log N)^2) at h
  have hY : E+d=γ+ε/S^2 := by unfold d; ring
  rwa [hY] at h

end
end AggarwalHuang
