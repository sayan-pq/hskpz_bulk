module

public import HalfSpaceKPZ.Polymer.LandscapeTemporalGridMass
public import HalfSpaceKPZ.Polymer.LandscapeTimeReversal

/-! # Spatial edges on compact subsets of the landscape domain -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The terminal spatial edge has the same inverse-scale threshold and
arbitrary inverse-power error as the temporal grid estimate. -/
theorem exists_landscapeSHE_terminalSpace_grid_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    {lo hi R₀ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hR₀ : 0 ≤ R₀)
    (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ A : ℝ in atTop, ∀ {T : ℝ} (hT : 0 < T),
      ∀ (a x y s t : ℝ) (hst : s < t),
      |a| ≤ R₀ → |x| ≤ R₀ → x ≤ y → lo ≤ t-s → t-s ≤ hi →
      4 ≤ (T*(t-s)/2)^(1/3:ℝ) → y-x ≤ 1/A^16 →
      whiteNoiseLaw {ω | B/A <
        |landscapeSHEHeight Z hT ⟨((a,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω-
         landscapeSHEHeight Z hT ⟨((a,s),(x,t)),mem_univ _,mem_univ _,hst⟩ ω|} ≤
        C/(ENNReal.ofReal A)^(2*m) := by
  obtain ⟨C,c,B,L₀,hC,hc,hB,hL₀,hOsc⟩ :=
    exists_landscapeSHE_terminalSpatialWindow_modulus_exp_bound_of_crossoverLaw Z mZ hLaw
  let γ := (2:ℝ)^(1/3:ℝ)
  let w₀ := lo^(2/3:ℝ)/γ
  let R := 2*R₀/w₀+1
  let L := max L₀ (64*(R+1))
  have hγ : 0 < γ := rpow_pos_of_pos two_pos _
  have hw₀ : 0 < w₀ := by unfold w₀; positivity
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  let P := γ*hi^(1/3:ℝ)*(B*L)
  have hP : 0 < P := by unfold P; positivity
  let Q := ENNReal.ofReal (C*((2*m).factorial:ℝ)/(c*L)^(2*m))
  refine ⟨P,hP,Q,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (1/w₀))] with A hA
  intro T hT a x y s t hst ha hx hxy hLow hHigh hκ hStep
  have hA₁ : 1 ≤ A := (le_max_left _ _).trans hA
  have hAge : 1/w₀ ≤ A := (le_max_right _ _).trans hA
  have hA₀ : 0 < A := by linarith
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  let S := (T*(t-s))^(1/3:ℝ)
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hS : 0 < S := rpow_pos_of_pos (mul_pos hT (sub_pos.mpr hst)) _
  have hSp : S^2/σ = (t-s)^(2/3:ℝ)/γ := by
    unfold S
    rw [← rpow_mul_natCast (by positivity),show (1/3:ℝ)*↑(2:ℕ)=2/3 by norm_num,
      mul_rpow hT.le (sub_nonneg.mpr hst.le)]
    change _/(γ*T^(2/3:ℝ)) = _
    field_simp [hγ.ne',(rpow_pos_of_pos hT (2/3:ℝ)).ne']
  have hSp₀ : w₀ ≤ S^2/σ := by
    rw [hSp]
    exact div_le_div_of_nonneg_right (rpow_le_rpow hlo.le hLow (by norm_num)) hγ.le
  have hw : 1/A^16 ≤ S^2/(σ*A^4) := by
    have hpow := (div_le_iff₀ hw₀).mp (hAge.trans (le_self_pow₀ hA₁ (show (12:ℕ) ≠ 0 by decide)))
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ σ*A^4 by positivity)
    have h' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hσ).mp hSp₀) (show 0 ≤ A^16 by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [h,h']
  have hR : |σ*(x-a)/S^2|+1 ≤ R := by
    have hxa : |x-a| ≤ 2*R₀ := (abs_sub _ _).trans (by linarith)
    rw [abs_div,abs_mul,abs_of_pos hσ,abs_of_pos (sq_pos_of_pos hS),
      show σ*|x-a|/S^2 = |x-a|/(S^2/σ) by field_simp [hσ.ne',hS.ne']]
    exact add_le_add
      ((div_le_div_of_nonneg_right hxa (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hw₀ hSp₀)) le_rfl
  have hOsc' := hOsc hT a s t x R A L hst hκ hR hA₁ (le_max_left _ _) (le_max_right _ _)
  have hSc : S/β ≤ γ*hi^(1/3:ℝ) := by
    have he : S/β = γ*(t-s)^(1/3:ℝ) := by
      unfold S
      rw [mul_rpow hT.le (sub_nonneg.mpr hst.le)]
      change _/(T^(1/3:ℝ)/γ) = _
      field_simp [(rpow_pos_of_pos hT (1/3:ℝ)).ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (sub_nonneg.mpr hst.le) hHigh (by norm_num)) hγ.le
  let F (v : ℝ) := landscapeSHEHeight Z hT ⟨((a,s),(v,t)),mem_univ _,mem_univ _,hst⟩
  have hThr : S/β*(B*L/A) ≤ P/A :=
    (mul_le_mul_of_nonneg_right hSc (by positivity)).trans_eq (by unfold P; ring)
  refine ((measure_mono (t := {ω | ∃ v ∈ Icc x (x+S^2/(σ*A^4)),
    S/β*(B*L/A) < |F v ω-F x ω|}) ?_).trans hOsc').trans ?_
  · intro ω h
    exact ⟨y,⟨hxy,by linarith only [hStep.trans hw]⟩,hThr.trans_lt h⟩
  · unfold Q
    rw [← ENNReal.ofReal_pow hA₀.le,← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -c*L*A = -(c*L)*A by ring]
    exact (mul_le_mul_of_nonneg_left (exp_neg_mul_le_inverse_natPow (mul_pos hc hL) hA₀ (2*m))
      hC.le).trans_eq (by ring)

end HalfSpaceKPZ.Polymer
