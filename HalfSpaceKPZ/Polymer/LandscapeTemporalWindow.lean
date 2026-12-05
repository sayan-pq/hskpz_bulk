module

public import HalfSpaceKPZ.Polymer.LandscapeTemporalProbability

/-! # Explicit time-edge bounds on the landscape scaling -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Choosing the cut window about the chord gives the explicit retention
bound, and centering its spatial oscillation at the terminal location costs
at most twice the left-anchored oscillation. -/
theorem exists_landscapeSHE_terminalTime_increment_window_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c B L₀ D d : ℝ, 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < L₀ ∧ 0 < D ∧ 0 < d ∧
      ∀ {T : ℝ} (hT : 0 < T) (x y s r t R A L K ε : ℝ) (hsr : s < r) (hrt : r < t),
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let S := (T*(r-s))^(1/3:ℝ)
      let p := x+(y-x)/(t-s)*(r-s)
      let w := S^2/(2*σ*A^4)
      4 ≤ (T*(r-s)/2)^(1/3:ℝ) → 1 ≤ A → L₀ ≤ L → 64*(R+1) ≤ L →
      |σ*(p-w-x)/S^2|+1 ≤ R → |p-y| ≤ w → 0 < ε → ε ≤ 1/2 →
      let H := landscapeSHEHeight Z hT ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hsr.trans hrt⟩
      let F := landscapeSHEHeight Z hT ⟨((x,s),(y,r)),mem_univ _,mem_univ _,hsr⟩
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,r),(y,t)),mem_univ _,mem_univ _,hrt⟩
      let M (ω : NoiseTests → ℝ) :=
        compactLaplaceValue β (p-w) (p+w) (fun z => G z ω)+log σ/β
      whiteNoiseLaw {ω | 2*(S/β*(B*L/A))+K+2*ε/β < |H ω-F ω|} ≤
        ENNReal.ofReal (C*exp (-c*L*A)) + whiteNoiseLaw {ω | K < |M ω|} +
        ENNReal.ofReal (D*exp (-d*(w^2/((t-r)*(t-s)^(1/3:ℝ))))/ε) := by
  obtain ⟨C,c,B,L₀,hC,hc,hB,hL₀,hOsc⟩ :=
    exists_landscapeSHE_terminalSpatialWindow_modulus_exp_bound_of_crossoverLaw Z mZ hLaw
  obtain ⟨D,d,hD,hd,hRet⟩ := exists_landscapeSHECutMassRatio_lt_one_sub_exp_bound_of_crossoverLaw Z mZ hLaw
  refine ⟨C,c,B,L₀,D,d,hC,hc,hB,hL₀,hD,hd,?_⟩
  intro T hT x y s r t R A L K ε hsr hrt σ β S p w hκ hA hL hRL hR hy hε hε₁ H F G M
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hS : 0 < S := rpow_pos_of_pos (mul_pos hT (sub_pos.mpr hsr)) _
  have hA₀ : 0 < A := by linarith
  have hw : 0 < w := by unfold w; positivity
  have hpw : p-w < p+w := by linarith
  have hκ' : 4 ≤ (T*(t-s)/2)^(1/3:ℝ) :=
    hκ.trans (rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hT.le) (by norm_num))
      (by norm_num))
  let J := S/β*(B*L/A)
  let V (z : ℝ) := landscapeSHEHeight Z hT ⟨((x,s),(z,r)),mem_univ _,mem_univ _,hsr⟩
  have hWidth : p-w+S^2/(σ*A^4) = p+w := by unfold w; ring
  have hSmall := hOsc hT x s r (p-w) R A L hsr hκ hR hA hL hRL
  dsimp only at hSmall
  rw [hWidth] at hSmall
  have hy' : y ∈ Icc (p-w) (p+w) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    exact ⟨by linarith,by linarith⟩
  have hOsc' : whiteNoiseLaw {ω | ∃ z ∈ Icc (p-w) (p+w), 2*J < |V z ω-V y ω|} ≤
      ENNReal.ofReal (C*exp (-c*L*A)) := by
    refine (measure_mono (t := {ω | ∃ z ∈ Icc (p-w) (p+w), J < |V z ω-V (p-w) ω|}) ?_).trans hSmall
    rintro ω ⟨z,hz,hz'⟩
    by_contra hn
    have hZ : |V z ω-V (p-w) ω| ≤ J := le_of_not_gt fun h => hn ⟨z,hz,h⟩
    have hY : |V y ω-V (p-w) ω| ≤ J := le_of_not_gt fun h => hn ⟨y,hy',h⟩
    have ht := abs_sub_le (V z ω) (V (p-w) ω) (V y ω)
    rw [abs_sub_comm (V (p-w) ω) (V y ω)] at ht
    linarith
  have hRet' := hRet hT x y s r t w ε hsr hrt hκ' hw hε (hε₁.trans (by norm_num))
  have hProb := measure_landscapeSHE_terminalTime_increment_gt_le Z hT
    (x,s) (y,t) r (p-w) (p+w) (2*J) K ε hsr hrt hpw hε.le hε₁
  exact hProb.trans (add_le_add (add_le_add hOsc' le_rfl) hRet')

end HalfSpaceKPZ.Polymer
