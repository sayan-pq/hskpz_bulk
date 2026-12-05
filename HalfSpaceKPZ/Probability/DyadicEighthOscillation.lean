module

public import HalfSpaceKPZ.Probability.DyadicEighthHolder

/-! # A uniform probability bound for unit-interval oscillations -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

private def dyadicOscillationConstant : ℝ :=
  ((1+2*dyadicEighthRatio/(1-dyadicEighthRatio))*(2:ℝ)^(17/48:ℝ))^8/
    (1-dyadicEighthTailRatio)

private theorem dyadicOscillationConstant_nonneg : 0 ≤ dyadicOscillationConstant := by
  unfold dyadicOscillationConstant
  exact div_nonneg (pow_nonneg
    (mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) dyadicEighthRatio_pos.le)
      (sub_nonneg.mpr dyadicEighthRatio_lt_one.le))) (Real.rpow_nonneg (by norm_num) _)) _)
    (sub_nonneg.mpr (by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]))

/-- Eighth increment moments with power four on the time difference
give an inverse-eighth-power tail for unit-interval oscillation. -/
theorem exists_measure_unitOscillation_le_of_eighthMoment :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
      (_hCont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (a C : ℝ) (_hC : 0 ≤ C)
      (_h : ∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
        Integrable (fun ω ↦ (X s ω-X t ω)^8) P ∧
        (∫ ω, (X s ω-X t ω)^8 ∂P) ≤ C*dist s t^4) (M : ℝ) (_hM : 0 < M),
      P {ω | ∃ t ∈ Icc a (a+1), M < |X t ω-X a ω|} ≤ ENNReal.ofReal (D*C/M^8) := by
  refine ⟨dyadicOscillationConstant,dyadicOscillationConstant_nonneg,?_⟩
  intro Ω _ P X hCont a C hC h M hM
  let Y (s : ℝ) (ω : Ω) := X (a+s) ω
  have hY : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω ↦ (Y s ω-Y t ω)^8) P ∧
      (∫ ω, (Y s ω-Y t ω)^8 ∂P) ≤ C*dist s t^4 := by
    intro s hs t ht
    have e : dist (a+s) (a+t) = dist s t := by simp only [Real.dist_eq,add_sub_add_left_eq_sub]
    simpa only [Y,e] using h (a+s) ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
      (a+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let α : ℝ := 17/48
  let r := dyadicEighthRatio
  let B := (1+2*r/(1-r))*(2:ℝ)^α
  have hα : 0 < α := by norm_num [α]
  have hr : 0 < r := dyadicEighthRatio_pos
  have hr₁ : r < 1 := dyadicEighthRatio_lt_one
  have hB : 0 < B := by
    have h : 0 < 1-r := sub_pos.mpr hr₁
    unfold B
    positivity
  let A := M/B
  have hA : 0 < A := div_pos hM hB
  have hAmp : ((A+2*(A*r)/(1-r))*(2:ℝ)^α) = M := by
    calc
      _ = A*B := by unfold B; ring
      _ = _ := div_mul_cancel₀ _ hB.ne'
  have hBad : P {ω | ∃ t ∈ Icc a (a+1), M < |X t ω-X a ω|} ≤
      P (⋃ n, dyadicEighthBadEdges Y A n) := by
    apply measure_mono_ae
    filter_upwards [hCont] with ω hω hBad
    obtain ⟨t,ht,hBad⟩ := hBad
    by_contra hGood
    have hEdge (j : ℕ) (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < ((2^j:ℕ):ℤ)) :
        dist (Y (dyadicGridPoint j (k+1)) ω) (Y (dyadicGridPoint j k) ω) ≤ A*r^j := by
      have hk : ((k.toNat:ℕ):ℤ) = k := Int.toNat_of_nonneg hk₀
      have hk' : k.toNat < 2^j := by exact_mod_cast (hk ▸ hk₁)
      apply le_of_not_gt
      intro hE
      apply hGood
      refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨k.toNat,hk'⟩,?_⟩⟩
      change A*r^j < dist (Y (dyadicGridPoint j (((k.toNat:ℕ):ℤ)+1)) ω)
        (Y (dyadicGridPoint j (((k.toNat:ℕ):ℤ))) ω)
      rwa [hk]
    have hYc : Continuous (fun w ↦ Y w ω) := hω.comp (continuous_const.add continuous_id)
    have hT : t-a ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hBound := dyadic_holder_bound_of_continuous (fun t ↦ Y t ω) hYc hA.le hα hr hr₁
      dyadicEighthRatio_le_rpow hEdge (t-a) hT 0 ⟨le_rfl,zero_le_one⟩
    simp only [hAmp,Real.dist_eq,sub_zero,abs_of_nonneg hT.1] at hBound
    have h : t-a ≤ (1:ℝ) := hT.2
    have hpow : (t-a)^α ≤ 1 := by
      rw [← Real.one_rpow α]
      exact Real.rpow_le_rpow hT.1 h hα.le
    have e : |X t ω-X a ω| ≤ M := by
      exact (by simpa only [Y,show a+(t-a)=t by ring,add_zero] using hBound :
        |X t ω-X a ω| ≤ M*(t-a)^α).trans (mul_le_of_le_one_right hM.le hpow)
    exact (not_lt_of_ge e) hBad
  have hSum := (measure_iUnion_le (μ := P) (dyadicEighthBadEdges Y A)).trans
    (tsum_le_tsum (measure_dyadicEighthBadEdges hY hA))
  refine hBad.trans (hSum.trans_eq ?_)
  have hR₀ : 0 ≤ dyadicEighthTailRatio := by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]
  have hR₁ : dyadicEighthTailRatio < 1 := by norm_num [dyadicEighthTailRatio,dyadicEighthRatio]
  have hCoef : 0 ≤ C/A^8 := div_nonneg hC (pow_nonneg hA.le _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hCoef (pow_nonneg hR₀ j))
    ((summable_geometric_of_lt_one hR₀ hR₁).mul_left _),tsum_mul_left,
    tsum_geometric_of_lt_one hR₀ hR₁]
  congr 1
  change C/(M/B)^8 * (1-dyadicEighthTailRatio)⁻¹ =
    (B^8/(1-dyadicEighthTailRatio))*C/M^8
  rw [div_pow]
  field_simp [pow_ne_zero 8 hB.ne',pow_ne_zero 8 hM.ne',(sub_pos.mpr hR₁).ne']

end HalfSpaceKPZ
