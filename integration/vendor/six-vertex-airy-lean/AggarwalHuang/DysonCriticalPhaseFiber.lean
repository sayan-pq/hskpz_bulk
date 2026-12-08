import AggarwalHuang.DysonMorseComplementBranchPair
import AggarwalHuang.DysonPhaseOppositeAscentEnds
import AggarwalHuang.DysonGlobalRegularPhaseEndpoint

/-!
# Uniqueness in the critical phase fiber

Far injectivity identifies ascent lifts with the same real end.
The two genuine Morse ascent branches exhaust the two possible ends,
so every additional upper ascent lift is one of them and has their
actual saddle endpoint.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_ascent_phase_lift_off_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) (t u v : ℝ) (W : C(Ioi (0:ℝ),ℂ))
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) :
    ∀ q,W q ≠ stieltjesSpectralPoint u v := by
  intro q hSame
  have h := hWP q
  rw [hSame] at h
  have hq : (q.val:ℂ)=0 := by linear_combination -h
  exact q.property.ne' (Complex.ofReal_injective hq)

theorem dyson_ascent_lifts_eq_of_same_real_end {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W Z : C(Ioi (0:ℝ),ℂ))
    (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hEnds :
      (Tendsto (fun q => (W q).re) atTop atTop ∧ Tendsto (fun q => (Z q).re) atTop atTop) ∨
      (Tendsto (fun q => (W q).re) atTop atBot ∧ Tendsto (fun q => (Z q).re) atTop atBot)) : W=Z := by
  let E := dysonGraphEdge t x u v
  let R := (∑ i,|x i|)+|E|
  have hx (i : Fin (m+1)) : |x i| ≤ R :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (abs_nonneg E))
  have hE : |E| ≤ R := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hMeet : ∃ q,W q=Z q := by
    rcases hEnds with ⟨hW,hZ⟩|⟨hW,hZ⟩
    · obtain ⟨q,hqW,hqZ⟩ := ((hW.eventually_ge_atTop (R+2)).and (hZ.eventually_ge_atTop (R+2))).exists
      refine ⟨q,injectiveOn_finiteDysonPhase_far_right x ht hx hE
        ⟨hWUpper q,by linarith only [hqW]⟩ ⟨hZUpper q,by linarith only [hqZ]⟩ ?_⟩
      exact (hWP q).trans (hZP q).symm
    · obtain ⟨q,hqW,hqZ⟩ := (((tendsto_atBot.mp hW) (-R-2)).and ((tendsto_atBot.mp hZ) (-R-2))).exists
      refine ⟨q,injectiveOn_finiteDysonPhase_far_left x ht hx hE
        ⟨hWUpper q,by linarith only [hqW]⟩ ⟨hZUpper q,by linarith only [hqZ]⟩ ?_⟩
      exact (hWP q).trans (hZP q).symm
  obtain ⟨q,hq⟩ := hMeet
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi (0:ℝ)).isPreconnected
  exact finiteDysonPhase_lift_unique x ht hv hMass W Z hWUpper
    (dyson_ascent_phase_lift_off_saddle x t u v W hWP)
    (fun a => (hWP a).trans (hZP a).symm) q hq

/-- No third upper ascent lift exists beyond a disjoint pair. -/
theorem dyson_ascent_lift_eq_one_of_disjoint_pair {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W Z U : C(Ioi (0:ℝ),ℂ))
    (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im) (hUUpper : ∀ q,0 < (U q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hUP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (U q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hDistinct : ∀ q,W q ≠ Z q) : U=W ∨ U=Z := by
  have hPair := dyson_distinct_ascent_branches_have_opposite_ends x ht (dysonGraphEdge t x u v)
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) W Z
    hWUpper hZUpper hWP hZP hDistinct
  have hU := tendsto_re_shifted_ascent_atTop_or_atBot x ht (dysonGraphEdge t x u v)
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) U hUUpper hUP
  rcases hPair with ⟨hWT,hZB⟩|⟨hWB,hZT⟩
  · rcases hU with hUT|hUB
    · exact Or.inl (dyson_ascent_lifts_eq_of_same_real_end x ht hv hMass U W hUUpper hWUpper hUP hWP (Or.inl ⟨hUT,hWT⟩))
    · exact Or.inr (dyson_ascent_lifts_eq_of_same_real_end x ht hv hMass U Z hUUpper hZUpper hUP hZP (Or.inr ⟨hUB,hZB⟩))
  · rcases hU with hUT|hUB
    · exact Or.inr (dyson_ascent_lifts_eq_of_same_real_end x ht hv hMass U Z hUUpper hZUpper hUP hZP (Or.inl ⟨hUT,hZT⟩))
    · exact Or.inl (dyson_ascent_lifts_eq_of_same_real_end x ht hv hMass U W hUUpper hWUpper hUP hWP (Or.inr ⟨hUB,hWB⟩))

/-- Every actual upper ascent lift from the critical phase value has
the saddle endpoint; the two comparison lifts are constructed internally. -/
theorem dyson_critical_phase_ascent_endpoint_eq_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (U : C(Ioi (0:ℝ),ℂ)) (hUUpper : ∀ q,0 < (U q).im)
    (hUP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (U q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (w₀ : ℂ) (hLimit : Tendsto U (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 w₀)) :
    w₀=stieltjesSpectralPoint u v := by
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,-,hc,-,hAsc,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hDirection : dysonSaddleHessian x u v*c^2=((1*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    simpa only [one_mul] using hAsc
  obtain ⟨W,Z,hWU,hZU,hWP,hZP,-,-,-,-,hWLimit,hZLimit,hDisjoint⟩ :=
    exists_dyson_disjoint_global_steep_branch_pair_from_morse x ht hv hMass k hHalf
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hG hSrc hTarget c hc hDirection
  have hWP' : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ) := by
    intro q
    simpa only [Complex.ofReal_one,mul_one] using hWP q
  have hZP' : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ) := by
    intro q
    simpa only [Complex.ofReal_one,mul_one] using hZP q
  have hEq := dyson_ascent_lift_eq_one_of_disjoint_pair x ht hv hMass W Z U hWU hZU hUUpper hWP' hZP' hUP
    (fun q => hDisjoint q q)
  haveI : (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)).NeBot := by
    apply (Filter.map_neBot_iff (Subtype.val : Ioi (0:ℝ) → ℝ)).mp
    rw [Filter.map_comap_setCoe_val]
    change (𝓝[>] (0:ℝ)).NeBot
    infer_instance
  rcases hEq with hEq|hEq
  · have hUS : Tendsto U (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
        (𝓝 (stieltjesSpectralPoint u v)) := by rw [hEq]; exact hWLimit
    exact tendsto_nhds_unique hLimit hUS
  · have hUS : Tendsto U (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
        (𝓝 (stieltjesSpectralPoint u v)) := by rw [hEq]; exact hZLimit
    exact tendsto_nhds_unique hLimit hUS

/-- The actual half-phase saddle is the only upper point over its
critical phase value.  A putative regular point would construct a
third ascent endpoint, which the genuine global geometry excludes. -/
theorem eq_dysonSaddle_of_upper_criticalPhase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) {w : ℂ} (hw : 0 < w.im)
    (hAt : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) :
    w=stieltjesSpectralPoint u v := by
  by_contra hOff
  obtain ⟨U,hUpper,hUP,-,hLimit⟩ := exists_dyson_global_ascent_from_regular_critical_phase
    x ht hv hMass k hHalf hw hOff hAt
  exact hOff (dyson_critical_phase_ascent_endpoint_eq_saddle x ht hv hMass k hHalf U hUpper hUP w hLimit)

theorem finiteDysonPhase_critical_fiber_upper_eq_singleton {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    {w : ℂ | 0 < w.im ∧ finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)}=
        {stieltjesSpectralPoint u v} := by
  ext w
  constructor
  · intro hw
    exact eq_dysonSaddle_of_upper_criticalPhase x ht hv hMass k hHalf hw.1 hw.2
  · intro hw
    have hEq : w=stieltjesSpectralPoint u v := hw
    subst w
    exact ⟨by simpa only [stieltjesSpectralPoint_im] using hv,rfl⟩

end
end AggarwalHuang
