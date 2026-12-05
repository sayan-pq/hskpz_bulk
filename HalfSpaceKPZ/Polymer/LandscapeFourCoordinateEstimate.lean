module

public import HalfSpaceKPZ.Polymer.LandscapeSpatialGridEstimate
public import HalfSpaceKPZ.Polymer.LandscapeTemporalGridEstimate
public import HalfSpaceKPZ.Polymer.LandscapeTimeReversal

/-! # Four-coordinate increments of the landscape-scaled SHE height -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The absolute increment at a pair of endpoint configurations is
invariant in law under time reversal. -/
theorem measure_landscapeSHE_abs_increment_eq_reverse
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0 < T) (e f : SHEEndpointDomain univ) (J : ℝ) :
    whiteNoiseLaw {ω | J < |landscapeSHEHeight Z hT e ω-landscapeSHEHeight Z hT f ω|} =
    whiteNoiseLaw {ω | J < |landscapeSHEHeight Z hT (reverseSHEEndpointTime e) ω-
      landscapeSHEHeight Z hT (reverseSHEEndpointTime f) ω|} := by
  let η := reindexWhiteNoise measurePreserving_reflectTime
  have hη := measurePreserving_reindexWhiteNoise measurePreserving_reflectTime
  let H := landscapeSHEHeight Z hT
  let A := {ω | J < |H e ω-H f ω|}
  let B := {ω | J < |H (reverseSHEEndpointTime e) ω-H (reverseSHEEndpointTime f) ω|}
  have mH (u : SHEEndpointDomain univ) : Measurable (H u) := by
    unfold H landscapeSHEHeight
    exact (((mZ.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _
  have mB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((mH _).sub (mH _)))
  have hAB : η ⁻¹' B =ᵐ[whiteNoiseLaw] A := by
    filter_upwards [ae_landscapeSHEHeight_reverseTime Z] with ω hω
    change (J < |H (reverseSHEEndpointTime e) (η ω)-H (reverseSHEEndpointTime f) (η ω)|) ↔
      J < |H e ω-H f ω|
    rw [show H (reverseSHEEndpointTime e) (η ω) = H e ω from hω T hT e,
      show H (reverseSHEEndpointTime f) (η ω) = H f ω from hω T hT f]
  change whiteNoiseLaw A = whiteNoiseLaw B
  rw [← hη.measure_preimage mB.nullMeasurableSet,measure_congr hAB]

/-- When all four coordinates change by at most `A⁻¹⁶` in a compact box
away from zero duration, the full landscape-scaled increment obeys a
uniform `B/A` threshold with arbitrary polynomial failure probability. -/
theorem exists_landscapeSHE_fourCoordinate_grid_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    {lo hi R₀ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hR₀ : 0 ≤ R₀)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ A : ℝ in atTop, ∀ {T : ℝ} (hT : 0 < T), 1 ≤ T → 4 ≤ (T*lo/2)^(1/3:ℝ) →
      ∀ x x' y y' s s' t t' : ℝ,
      |x| ≤ R₀ → |x'| ≤ R₀ → |y| ≤ R₀ → |y'| ≤ R₀ →
      lo ≤ min t t'-max s s' → max t t'-min s s' ≤ hi →
      |x-x'| ≤ 1/A^16 → |y-y'| ≤ 1/A^16 → |s-s'| ≤ 1/A^16 → |t-t'| ≤ 1/A^16 →
      ∀ (hst : s < t) (hst' : s' < t'),
      whiteNoiseLaw {ω | B/A <
        |landscapeSHEHeight Z hT ⟨((x',s'),(y',t')),mem_univ _,mem_univ _,hst'⟩ ω-
         landscapeSHEHeight Z hT ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω|} ≤
      C/(ENNReal.ofReal A)^(2*m) := by
  obtain ⟨Bsp,hBsp,Csp,hCsp,hSp⟩ := exists_landscapeSHE_terminalSpace_grid_bound_of_crossoverLaw
    Z mZ hLaw hlo hhi hR₀ m
  obtain ⟨Btm,hBtm,Ctm,hCtm,hTm⟩ := exists_landscapeSHE_terminalTime_grid_bound_of_crossoverLaw
    Z mZ hLaw hlo hhi hR₀ m hm
  let B := Bsp+Btm+Bsp+Btm
  let C := Csp+Ctm+Csp+Ctm
  refine ⟨B,by unfold B; positivity,C,ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hCsp,hCtm⟩,hCsp⟩,hCtm⟩,?_⟩
  filter_upwards [hSp,hTm,eventually_ge_atTop (1:ℝ)] with A hSpA hTmA hA
  intro T hT hT₁ hκ x x' y y' s s' t t' hx hx' hy hy' hLo hHi hxx hyy hss htt hst hst'
  have hA₀ : 0 < A := by linarith
  let I := Icc (min s s') (max s s')
  let J := Icc (min t t') (max t t')
  have hDs (u v : ℝ) (hu : u ∈ I) (hv : v ∈ J) : lo ≤ v-u ∧ v-u ≤ hi := by
    unfold I at hu
    unfold J at hv
    exact ⟨by linarith [hu.2,hv.1],by linarith [hu.1,hv.2]⟩
  have hTime (u v : ℝ) (hu : u ∈ I) (hv : v ∈ J) : u < v :=
    sub_pos.mp (hlo.trans_le (hDs u v hu hv).1)
  have hPhys (u v : ℝ) (huv : lo ≤ v-u) : 4 ≤ (T*(v-u)/2)^(1/3:ℝ) :=
    hκ.trans (rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv hT.le) (by norm_num))
      (by norm_num))
  let H := landscapeSHEHeight Z hT
  let P (a u b v : ℝ) (h : u < v) : SHEEndpointDomain univ := ⟨((a,u),(b,v)),mem_univ _,mem_univ _,h⟩
  let η := (ENNReal.ofReal A)^(2*m)
  let Wsp := Bsp/A
  let Wtm := Btm/A
  have hSP (a b c u v : ℝ) (huv : u < v) (ha : |a| ≤ R₀) (hb : |b| ≤ R₀) (hc : |c| ≤ R₀)
      (hd : lo ≤ v-u) (hD : v-u ≤ hi) (hbc : |b-c| ≤ 1/A^16) :
      whiteNoiseLaw {ω | Wsp < |H (P a u c v huv) ω-H (P a u b v huv) ω|} ≤ Csp/η := by
    by_cases hb₀ : b ≤ c
    · rw [abs_sub_comm b c,abs_of_nonneg (sub_nonneg.mpr hb₀)] at hbc
      exact hSpA hT a b c u v huv ha hb hb₀ hd hD (hPhys u v hd) hbc
    · have hc₀ := le_of_not_ge hb₀
      rw [abs_of_nonneg (sub_nonneg.mpr hc₀)] at hbc
      simp_rw [abs_sub_comm (H (P a u c v huv) _)]
      exact hSpA hT a c b u v huv ha hc hc₀ hd hD (hPhys u v hd) hbc
  have hTM (a b u v v' : ℝ) (huv : u < v) (huv' : u < v') (ha : |a| ≤ R₀) (hb : |b| ≤ R₀)
      (hd : lo ≤ v-u) (hd' : lo ≤ v'-u) (hD : v-u ≤ hi) (hD' : v'-u ≤ hi)
      (hvv : |v-v'| ≤ 1/A^16) :
      whiteNoiseLaw {ω | Wtm < |H (P a u b v' huv') ω-H (P a u b v huv) ω|} ≤ Ctm/η := by
    rcases lt_trichotomy v v' with hv | rfl | hv
    · rw [abs_sub_comm v v',abs_of_pos (sub_pos.mpr hv)] at hvv
      exact hTmA hT hT₁ a b u v v' huv hv ha hb hd hD (hPhys u v hd) hvv
    · have hZ : 0 ≤ Wtm := by unfold Wtm; positivity
      have he : {ω | Wtm < |H (P a u b v huv') ω-H (P a u b v huv) ω|} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq,sub_self,abs_zero,not_lt.mpr hZ,mem_empty_iff_false]
      rw [he]
      simp
    · rw [abs_of_pos (sub_pos.mpr hv)] at hvv
      simp_rw [abs_sub_comm (H (P a u b v' huv') _)]
      exact hTmA hT hT₁ a b u v' v huv' hv ha hb hd' hD' (hPhys u v' hd') hvv
  have hs : s ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have hs' : s' ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  have ht : t ∈ J := ⟨min_le_left _ _,le_max_left _ _⟩
  have ht' : t' ∈ J := ⟨min_le_right _ _,le_max_right _ _⟩
  have hst₁ := hTime s' t hs' ht
  let e₀ := P x s y t hst
  let e₁ := P x' s y t hst
  let e₂ := P x' s' y t hst₁
  let e₃ := P x' s' y' t hst₁
  let e₄ := P x' s' y' t' hst'
  let U := {ω | Wsp < |H e₁ ω-H e₀ ω|}
  let V := {ω | Wtm < |H e₂ ω-H e₁ ω|}
  let W := {ω | Wsp < |H e₃ ω-H e₂ ω|}
  let X := {ω | Wtm < |H e₄ ω-H e₃ ω|}
  have hU : whiteNoiseLaw U ≤ Csp/η := by
    unfold U H
    rw [measure_landscapeSHE_abs_increment_eq_reverse Z mZ hT]
    have hd : -s-(-t) = t-s := by ring
    exact hSP y x x' (-t) (-s) (neg_lt_neg hst) hy hx hx'
      (hd.symm ▸ (hDs s t hs ht).1) (hd.symm ▸ (hDs s t hs ht).2) hxx
  have hV : whiteNoiseLaw V ≤ Ctm/η := by
    unfold V H
    rw [measure_landscapeSHE_abs_increment_eq_reverse Z mZ hT]
    have hd : -s-(-t) = t-s := by ring
    have hd' : -s'-(-t) = t-s' := by ring
    have hsAbs : |-s-(-s')| ≤ 1/A^16 := by
      rw [show -s-(-s') = -(s-s') by ring,abs_neg]
      exact hss
    exact hTM y x' (-t) (-s) (-s') (neg_lt_neg hst) (neg_lt_neg hst₁) hy hx'
      (hd.symm ▸ (hDs s t hs ht).1) (hd'.symm ▸ (hDs s' t hs' ht).1)
      (hd.symm ▸ (hDs s t hs ht).2) (hd'.symm ▸ (hDs s' t hs' ht).2) hsAbs
  have hW : whiteNoiseLaw W ≤ Csp/η := hSP x' y y' s' t hst₁ hx' hy hy'
    (hDs s' t hs' ht).1 (hDs s' t hs' ht).2 hyy
  have hX : whiteNoiseLaw X ≤ Ctm/η := hTM x' y' s' t t' hst₁ hst' hx' hy'
    (hDs s' t hs' ht).1 (hDs s' t' hs' ht').1 (hDs s' t hs' ht).2 (hDs s' t' hs' ht').2 htt
  have hIncl : {ω | B/A < |H e₄ ω-H e₀ ω|} ⊆ (((U ∪ V) ∪ W) ∪ X) := by
    intro ω hBad
    by_contra hn
    have hu : |H e₁ ω-H e₀ ω| ≤ Wsp := le_of_not_gt fun h => hn (Or.inl (Or.inl (Or.inl h)))
    have hv : |H e₂ ω-H e₁ ω| ≤ Wtm := le_of_not_gt fun h => hn (Or.inl (Or.inl (Or.inr h)))
    have hw : |H e₃ ω-H e₂ ω| ≤ Wsp := le_of_not_gt fun h => hn (Or.inl (Or.inr h))
    have hx : |H e₄ ω-H e₃ ω| ≤ Wtm := le_of_not_gt fun h => hn (Or.inr h)
    have h₁ := abs_sub_le (H e₄ ω) (H e₃ ω) (H e₀ ω)
    have h₂ := abs_sub_le (H e₃ ω) (H e₂ ω) (H e₀ ω)
    have h₃ := abs_sub_le (H e₂ ω) (H e₁ ω) (H e₀ ω)
    change B/A < |H e₄ ω-H e₀ ω| at hBad
    have hsum : B/A = Wsp+Wtm+Wsp+Wtm := by unfold B Wsp Wtm; ring
    rw [hsum] at hBad
    linarith
  change whiteNoiseLaw {ω | B/A < |H e₄ ω-H e₀ ω|} ≤ C/η
  calc
    _ ≤ whiteNoiseLaw (((U ∪ V) ∪ W) ∪ X) := measure_mono hIncl
    _ ≤ whiteNoiseLaw ((U ∪ V) ∪ W)+whiteNoiseLaw X := measure_union_le _ _
    _ ≤ whiteNoiseLaw (U ∪ V)+whiteNoiseLaw W+whiteNoiseLaw X :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ whiteNoiseLaw U+whiteNoiseLaw V+whiteNoiseLaw W+whiteNoiseLaw X :=
      add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ ≤ Csp/η+Ctm/η+Csp/η+Ctm/η := add_le_add (add_le_add (add_le_add hU hV) hW) hX
    _ = _ := by unfold C; simp only [ENNReal.add_div]

end HalfSpaceKPZ.Polymer
