import AggarwalHuang.DysonSourceImaginaryLevelCone
import AggarwalHuang.NormalizedComplexVelocity
import AggarwalHuang.DysonMorseComplementGradientEnds

/-!
# Bounded normalized phase velocity at an actual source endpoint

The exact positive source residue combines with non-tangential approach
of the half-phase curve. The height-normalized true steep velocity is
therefore bounded on an actual late tail, including repeated sources.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_eventual_bound_dyson_source_heightNormalizedVelocity
    {A : Type*} {l : Filter A} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E : ℝ) (i : Fin n) (k : ℕ) (W : A → ℂ)
    (hUpper : ∀ᶠ q in l,0 < (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=Real.pi*((k:ℝ)+1/2))
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    ∃ M : ℝ,0 < M ∧ ∀ᶠ q in l,
      let V := -(deriv (finiteDysonPhase t E x) (W q))⁻¹
      V.im < 0 ∧ ‖V/(V.im:ℂ)‖ ≤ M := by
  classical
  let d : ℝ := (Finset.univ.filter (fun j => x j=x i)).card
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast (Finset.card_pos.mpr ⟨i,by simp⟩ : 0 < (Finset.univ.filter (fun j => x j=x i)).card)
  let c := d⁻¹
  have hc : 0 < c := inv_pos.mpr hd
  have hAway : ∀ᶠ q in l,W q ≠ (x i:ℂ) := hUpper.mono fun q hq he => by
    exact hq.ne' (by rw [he]; simp)
  have hPunctured : Tendsto W l (𝓝[≠] (x i:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hEnd,hAway⟩
  have hResidue := (tendsto_source_mul_phaseGradient_multiplicity x t E i).comp hPunctured
  change Tendsto (fun q => (W q-(x i:ℂ))*finiteDysonPhaseGradient x t E (W q)) l (𝓝 (d:ℂ)) at hResidue
  have hdNZ : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  let S := fun q => -(finiteDysonPhaseGradient x t E (W q))⁻¹/(W q-(x i:ℂ))
  have hS : Tendsto S l (𝓝 (-(c:ℂ))) := by
    have h := (hResidue.inv₀ hdNZ).neg
    convert h using 1
    · funext q
      dsimp only [S]
      rw [mul_inv_rev,div_eq_mul_inv,neg_mul]
    · simp only [c,Complex.ofReal_inv]
  obtain ⟨K,hK,hCone⟩ := eventually_dysonSource_halfPhase_cone x t E i k W hUpper hPhase hEnd
  refine ⟨4*K,by positivity,?_⟩
  have hClose : ∀ᶠ q in l,‖S q+(c:ℂ)‖ ≤ c/(2*K) := by
    have hPos : 0 < c/(2*K) := div_pos hc (by linarith only [hK])
    have h := Metric.tendsto_nhds.mp hS (c/(2*K)) hPos
    exact h.mono fun q hq => by simpa only [dist_eq_norm,sub_neg_eq_add] using hq.le
  filter_upwards [hUpper,hAway,hCone,hClose] with q hq hAvoid hC hSBound
  let V := -(finiteDysonPhaseGradient x t E (W q))⁻¹
  have hV : V=(W q-(x i:ℂ))*S q := by
    dsimp only [V,S]
    field_simp [sub_ne_zero.mpr hAvoid]
  have hIm : 0 < (W q-(x i:ℂ)).im := by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hq
  have hC' : ‖W q-(x i:ℂ)‖ ≤ K*(W q-(x i:ℂ)).im := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hC
  have h := norm_heightNormalizedVelocity_le_of_near_negative_real hK hc hIm hC' hV hSBound
  rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E hq]
  exact h

end
end AggarwalHuang
