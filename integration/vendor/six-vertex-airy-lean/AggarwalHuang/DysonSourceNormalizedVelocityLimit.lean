import AggarwalHuang.DysonSourceDirectionLimit
import AggarwalHuang.DysonMorseHeightVelocityLimit

/-!
# The actual normalized velocity limit at a source endpoint

The source residue gives the velocity after division by source distance.
The selected limiting direction has positive imaginary part, so dividing
by the imaginary velocity gives a genuine finite limit.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_source_heightNormalizedVelocity_limit {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (i : Fin n) (k : ℕ)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,(finiteDysonPhase t E x (W q)).im=Real.pi*((k:ℝ)+1/2))
    (hEnd : Tendsto W atTop (𝓝 (x i:ℂ))) :
    ∃ ζ : ℂ,0 < ζ.im ∧ ‖ζ‖=1 ∧
      Tendsto (fun q =>
        let V := -(deriv (finiteDysonPhase t E x) (W q))⁻¹
        V/(V.im:ℂ)) atTop (𝓝 (ζ/(ζ.im:ℂ))) := by
  classical
  obtain ⟨ζ,hζ,hNorm,-,hDirection⟩ := exists_dyson_source_direction_limit x t E i k W hUpper hPhase hEnd
  let d : ℝ := (Finset.univ.filter (fun j => x j=x i)).card
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast (Finset.card_pos.mpr ⟨i,by simp⟩ : 0 < (Finset.univ.filter (fun j => x j=x i)).card)
  have hAvoid (q : Ioi (0:ℝ)) : W q ≠ (x i:ℂ) := fun he =>
    (hUpper q).ne' (by rw [he]; simp)
  have hPunctured : Tendsto W atTop (𝓝[≠] (x i:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hEnd,Eventually.of_forall hAvoid⟩
  have hResidue := (tendsto_source_mul_phaseGradient_multiplicity x t E i).comp hPunctured
  change Tendsto (fun q => (W q-(x i:ℂ))*finiteDysonPhaseGradient x t E (W q)) atTop (𝓝 (d:ℂ)) at hResidue
  have hdNZ : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  let V := fun q => -(deriv (finiteDysonPhase t E x) (W q))⁻¹
  let T := -(ζ/(d:ℂ))
  have hScaled : Tendsto (fun q => V q/(‖W q-(x i:ℂ)‖:ℂ)) atTop (𝓝 T) := by
    have h := (hResidue.inv₀ hdNZ).neg.mul hDirection
    have hTarget : -(d:ℂ)⁻¹*ζ=T := by dsimp only [T]; ring
    rw [hTarget] at h
    apply h.congr'
    exact Eventually.of_forall fun q => by
      dsimp only [V]
      rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E (hUpper q),mul_inv_rev]
      field_simp [sub_ne_zero.mpr (hAvoid q)]
  have hTIm : T.im ≠ 0 := by
    dsimp only [T]
    rw [Complex.neg_im,Complex.div_ofReal_im]
    exact neg_ne_zero.mpr (div_ne_zero hζ.ne' hd.ne')
  have hImag := Complex.continuous_im.continuousAt.tendsto.comp hScaled
  have hNormalized := hScaled.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hImag)
    (Complex.ofReal_ne_zero.mpr hTIm)
  have hValue : T/(T.im:ℂ)=ζ/(ζ.im:ℂ) := by
    dsimp only [T]
    rw [heightNormalized_neg_direction,heightNormalized_div_real ζ hd.ne']
  rw [hValue] at hNormalized
  refine ⟨ζ,hζ,hNorm,hNormalized.congr' ?_⟩
  exact Eventually.of_forall fun q => heightNormalized_div_real (V q)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hAvoid q)))

end
end AggarwalHuang
