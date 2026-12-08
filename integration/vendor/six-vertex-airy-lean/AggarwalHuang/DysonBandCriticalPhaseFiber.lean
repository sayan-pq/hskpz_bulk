import AggarwalHuang.DysonBandSteepBranchPair
import AggarwalHuang.DysonCriticalPhaseFiber
import AggarwalHuang.DysonPhaseOppositeAscentEnds
import AggarwalHuang.DysonBandGlobalRegularPhaseEndpoint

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

/-- Every actual upper ascent lift from the critical phase value has
the saddle endpoint; the two comparison lifts are constructed internally. -/
theorem dyson_band_critical_phase_ascent_endpoint_eq_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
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
    exists_dyson_band_disjoint_global_steep_branch_pair_from_morse x ht hv hMass k hBand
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

/-- The actual band-phase saddle is the only upper point over its
critical phase value.  A putative regular point would construct a
third ascent endpoint, which the genuine global geometry excludes. -/
theorem eq_dysonSaddle_of_upper_band_criticalPhase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) {w : ℂ} (hw : 0 < w.im)
    (hAt : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) :
    w=stieltjesSpectralPoint u v := by
  by_contra hOff
  obtain ⟨U,hUpper,hUP,-,hLimit⟩ := exists_dyson_band_global_ascent_from_regular_critical_phase
    x ht hv hMass k hBand hw hOff hAt
  exact hOff (dyson_band_critical_phase_ascent_endpoint_eq_saddle x ht hv hMass k hBand U hUpper hUP w hLimit)

theorem finiteDysonPhase_band_critical_fiber_upper_eq_singleton {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    {w : ℂ | 0 < w.im ∧ finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)}=
        {stieltjesSpectralPoint u v} := by
  ext w
  constructor
  · intro hw
    exact eq_dysonSaddle_of_upper_band_criticalPhase x ht hv hMass k hBand hw.1 hw.2
  · intro hw
    have hEq : w=stieltjesSpectralPoint u v := hw
    subst w
    exact ⟨by simpa only [stieltjesSpectralPoint_im] using hv,rfl⟩

end
end AggarwalHuang
