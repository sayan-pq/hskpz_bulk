import AggarwalHuang.CriticalSemicircleLimit
import AggarwalHuang.WatermelonReferenceGapComparison

/-!
# From a watermelon wall and gap event to the critical reference
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The joint event needed in (19.2), with the shifted top gap
thresholds and the vanishing finite-rank smoothing error. -/
def HasCriticalWatermelonJointApprox (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (δ : ℕ → ℝ), Antitone δ → (∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) →
    Tendsto δ atTop (𝓝 0) →
    (∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) →
    ∀ (t : ℝ) (k : ℕ) (r : Fin k → ℝ), ∀ q < airyGapLaw A k (Ici r),
      ∀ᶠ m in atTop, ∀ hk : k ≤ m,
        let T := criticalRadius m (δ m)
        let d := Real.sqrt (T-(-T))
        let C := criticalSemicircleCoefficient m (δ m)
        let ε := criticalCount m^(-(1/6:ℝ))
        let f := normalizedSemicircleWall T C 0 d
        let u := criticalUnitTime (-T) T t
        let r' := fun j => r j+2*Real.sqrt 2*Real.sqrt (δ m)+2*Real.sqrt 2*Real.sqrt ε
        ∃ l : ℕ, criticalSemicircleCount m (δ m) = (m+1)+(l+1) ∧
          q+ENNReal.ofReal (2*((k:ℝ)+1)*Real.sqrt (δ m)+4*((k:ℝ)+1)*Real.sqrt ε) <
            (closedWatermelonLaw ((m+1)+l) : Measure (Block ((m+1)+l)))
              (watermelonReferenceOpenEvent (m := l) hk f (ε/d) u (Real.sqrt 2*d) r')

private theorem exists_pos_below_endpointGaps {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    ∃ D > 0, ∀ i, D ≤ endpointGap x i ∧ D ≤ endpointGap y i := by
  have h (i : Fin m) : 0 < endpointGap x i ∧ 0 < endpointGap y i :=
    ⟨sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := i))),sub_pos.mpr (hy (Fin.castSucc_lt_succ (i := i)))⟩
  have hNear : ∀ᶠ D in 𝓝 (0:ℝ), ∀ i,
      D ≤ endpointGap x i ∧ D ≤ endpointGap y i := by
    rw [eventually_all]
    intro i
    have hL : ∀ᶠ D in 𝓝 (0:ℝ), D ≤ endpointGap x i := Iic_mem_nhds (h i).1
    have hR : ∀ᶠ D in 𝓝 (0:ℝ), D ≤ endpointGap y i := Iic_mem_nhds (h i).2
    exact hL.and hR
  have hPos : ∀ᶠ D in 𝓝[>] (0:ℝ), 0 < D := self_mem_nhdsWithin
  obtain ⟨D,hD,hGap⟩ := (hPos.and (hNear.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).exists
  exact ⟨D,hD,hGap⟩

theorem hasCriticalSemicircleReferenceLimit_of_watermelonJoint
    {A : ProbabilityMeasure Ensemble} (hW : HasCriticalWatermelonJointApprox A) :
    HasCriticalSemicircleReferenceLimit A := by
  intro δ hAnti hδ hδ₀ hMin t k r q hq
  filter_upwards [hW δ hAnti hδ hδ₀ hMin t k r q hq] with m hm
  intro hk
  let T := criticalRadius m (δ m)
  let d := Real.sqrt (T-(-T))
  let C := criticalSemicircleCoefficient m (δ m)
  let ε := criticalCount m^(-(1/6:ℝ))
  let f := normalizedSemicircleWall T C 0 d
  let u := criticalUnitTime (-T) T t
  let r₀ : Fin k → ℝ := fun j => r j+2*Real.sqrt 2*Real.sqrt (δ m)
  let tol := Real.sqrt ε/d
  let err₀ := 2*((k:ℝ)+1)*Real.sqrt (δ m)
  let err₁ := 4*((k:ℝ)+1)*Real.sqrt ε
  have hT : 0 < T := div_pos (criticalTimeScale_pos m) (hδ m).1
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hε : 0 < ε := Real.rpow_pos_of_pos (criticalCount_pos m) _
  have hTol : 0 < tol := div_pos (Real.sqrt_pos.mpr hε) hd
  obtain ⟨l,_,hWprob⟩ := hm hk
  intro x y a₀ b₀ hx hy ha hb
  obtain ⟨D',hD',hGap⟩ := exists_pos_below_endpointGaps hx hy
  let D := min D' (min a₀ b₀/2)
  let η := min ε (d*min a₀ b₀/2)
  have hD : 0 < D := lt_min hD' (div_pos (lt_min ha hb) (by norm_num))
  have hη : 0 < η := lt_min hε (div_pos (mul_pos hd (lt_min ha hb)) (by norm_num))
  let g := normalizedSemicircleWall T C η d
  have hDist : ‖f-g‖ ≤ ε/d := by
    apply (ContinuousMap.norm_le _ (div_nonneg hε.le hd.le)).mpr
    intro v
    have hVal : (f-g) v = η/d := by
      simp only [ContinuousMap.sub_apply,f,g,normalizedSemicircleWall,ContinuousMap.coe_mk]
      ring
    rw [hVal,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hη.le hd.le)]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hd.le
  have hg₀ : g unitTimeZero < 0 := by
    have hTime : physicalTime (-T) T unitTimeZero = -T := by
      rw [physicalTime_apply]; change -T+(T-(-T))*0 = -T; ring
    change (semicircleWall T C (physicalTime (-T) T unitTimeZero)-η)/d < 0
    rw [hTime,semicircleWall]
    simp only [neg_sq,sub_self,Real.sqrt_zero,mul_zero,zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hη) hd
  have hg₁ : g unitTimeOne < 0 := by
    have hTime : physicalTime (-T) T unitTimeOne = T := by
      rw [physicalTime_apply]; change -T+(T-(-T))*1 = T; ring
    change (semicircleWall T C (physicalTime (-T) T unitTimeOne)-η)/d < 0
    rw [hTime,semicircleWall]
    simp only [sub_self,Real.sqrt_zero,mul_zero,zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hη) hd
  have hShift : (fun j => r₀ j+2*(Real.sqrt 2*d)*tol) =
      fun j => r j+2*Real.sqrt 2*Real.sqrt (δ m)+2*Real.sqrt 2*Real.sqrt ε := by
    funext j
    dsimp only [r₀,tol]
    field_simp [hd.ne']
  have hWp : q+ENNReal.ofReal (err₀+err₁) <
      (closedWatermelonLaw ((m+1)+l) : Measure (Block ((m+1)+l)))
        (watermelonReferenceOpenEvent (m := l) hk f (ε/d) u (Real.sqrt 2*d)
          (fun j => r₀ j+2*(Real.sqrt 2*d)*tol)) := by
    rw [hShift]
    exact hWprob
  obtain ⟨z,hz,hzD,hzP,hzBound⟩ := exists_smallStrict_referenceGapTail hk f g
    (div_pos hε hd) (div_nonneg hε.le hd.le) hTol hD hDist hg₀ hg₁ u
    (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hd) r₀ hWp
  have hErr : 2*((k:ℝ)+1)*(ε/d+ε/d)/tol = err₁ := by
    have hS := Real.sqrt_pos.mpr hε
    dsimp only [tol,err₁]
    field_simp [hd.ne',hS.ne']
    nlinarith only [Real.sq_sqrt hε.le]
  rw [hErr,ENNReal.ofReal_add (by dsimp [err₀]; positivity)
    (by dsimp [err₁]; positivity),← add_assoc] at hzBound
  have hzB := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hzBound
  have hzCut := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hzB
  have hEnd (u₀ : UnitTime) (hu₀ : u₀ = unitTimeZero ∨ u₀ = unitTimeOne) : g u₀ = -η/d := by
    rcases hu₀ with rfl | rfl
    · have hTime : physicalTime (-T) T unitTimeZero = -T := by
        rw [physicalTime_apply]; change -T+(T-(-T))*0 = -T; ring
      change (semicircleWall T C (physicalTime (-T) T unitTimeZero)-η)/d = _
      rw [hTime,semicircleWall,neg_sq,sub_self,Real.sqrt_zero,mul_zero,zero_sub]
    · have hTime : physicalTime (-T) T unitTimeOne = T := by
        rw [physicalTime_apply]; change -T+(T-(-T))*1 = T; ring
      change (semicircleWall T C (physicalTime (-T) T unitTimeOne)-η)/d = _
      rw [hTime,semicircleWall,sub_self,Real.sqrt_zero,mul_zero,zero_sub]
  have hClear : z (Fin.last m)+η/d ≤ min a₀ b₀ := by
    have h₁ := (hzD (Fin.last m)).2.le.trans (min_le_right _ _)
    have h₂ : η/d ≤ min a₀ b₀/2 := by
      apply (div_le_iff₀ hd).mpr
      exact (min_le_right ε (d*min a₀ b₀/2)).trans_eq (by ring)
    linarith
  refine ⟨z,z,η,hη,hz,hz,fun i => ?_,?_,?_,hzP,hzCut⟩
  · have hZ : endpointGap z i ≤ D' := by
      change z i.castSucc-z i.succ ≤ D'
      exact (sub_le_self _ (hzD _).1).trans ((hzD _).2.le.trans (min_le_left _ _))
    exact ⟨hZ.trans (hGap i).1,hZ.trans (hGap i).2⟩
  · rw [show g unitTimeZero = -η/d from hEnd _ (Or.inl rfl), neg_div,sub_neg_eq_add]
    have hh := hClear.trans (min_le_left a₀ b₀)
    linarith
  · rw [show g unitTimeOne = -η/d from hEnd _ (Or.inr rfl), neg_div,sub_neg_eq_add]
    have hh := hClear.trans (min_le_right a₀ b₀)
    linarith

end

end AggarwalHuang
