import AggarwalHuang.CurvatureLocalExtension
import AggarwalHuang.CurvatureLocalProbability
import AggarwalHuang.InverseHeightAffineChange

/-!
# Extracting a local curvature approximant from the terminal profile
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def curvatureTerminalTrace (F : ℝ × ℝ → ℝ) (w : ℝ) (s : ℝ) : ℝ :=
  w*F (w⁻¹*s,0)

theorem secondDeriv_curvatureTerminalTrace {F : ℝ × ℝ → ℝ} {w s : ℝ}
    (hw : w ≠ 0) (hF : ContDiffAt ℝ 2 F (w⁻¹*s,0)) :
    deriv (deriv (curvatureTerminalTrace F w)) s =
      w⁻¹*inverseHeightSecondT F (w⁻¹*s,0) := by
  have hSlice : ContDiffAt ℝ 2 (fun t : ℝ => F (t,0)) (w⁻¹*s) :=
    hF.comp (w⁻¹*s) (show ContDiffAt ℝ 2 (fun t : ℝ => (t,(0:ℝ))) (w⁻¹*s) from
      contDiffAt_id.prodMk contDiffAt_const)
  have h := secondDeriv_affine_change w⁻¹ 0 w 0 0 s
    (by simpa only [add_zero] using hSlice)
  simp only [zero_mul,add_zero] at h
  unfold curvatureTerminalTrace inverseHeightSecondT
  rw [h]
  congr 1
  field_simp [hw]

theorem curvatureLocalApproximation_of_terminalTrace {Ω : Type*} {X : Ω → ℝ → ℝ}
    {A δ η w L θ s₀ : ℝ} {n : ℕ} (hη : 0 < η) (hw : 0 < w) (hwSmall : w ≤ 1/4)
    (hL : 0 < L) (hWidth : 3*η*L ≤ w) (hn : 0 < (n:ℝ))
    (hθ : θ ≤ 2*(n:ℝ)^(-(13/15:ℝ))) {ω : Ω} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F ((Ioo (-(1/(2*L))) (1/(2*L))) ×ˢ Ioo (-1/2:ℝ) (1/2)))
    (hPath : ∀ s ∈ Icc (-η) η,
      |F (w⁻¹*s,0)-w⁻¹*X ω (s+s₀)| ≤ θ)
    (hCurvature : ∀ t ∈ Icc (-(1/(3*L))) (1/(3*L)),
      |w⁻¹*inverseHeightSecondT F (t,0)+Real.sqrt 2| ≤
        δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ)))
    (hMesh : curvatureMeshScale n ≤ η) :
    ω ∈ curvatureLocalApproximationEvent X A δ n s₀ := by
  have hWidth' : η/w ≤ 1/(3*L) := by
    apply (div_le_div_iff₀ hw (by positivity : 0 < 3*L)).mpr
    nlinarith only [hWidth]
  have hIn {s : ℝ} (hs : s ∈ Ioo (-3*η/2) (3*η/2)) :
      (w⁻¹*s,0) ∈ (Ioo (-(1/(2*L))) (1/(2*L))) ×ˢ Ioo (-1/2:ℝ) (1/2) := by
    have hAbs : |s| < 3*η/2 := abs_lt.mpr ⟨by linarith only [hs.1],hs.2⟩
    have hBound : 2*L*|s| < w := by
      have h := mul_lt_mul_of_pos_left hAbs (by positivity : 0 < 2*L)
      nlinarith only [h,hWidth]
    have hScaled : |w⁻¹*s| < 1/(2*L) := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hw)]
      apply (lt_div_iff₀ (by positivity : 0 < 2*L)).mpr
      have h := mul_lt_mul_of_pos_left hBound (inv_pos.mpr hw)
      convert h using 1 <;> field_simp [hw.ne'] <;> ring
    exact ⟨abs_lt.mp hScaled,by norm_num⟩
  have hTrace : ContDiffOn ℝ 2 (curvatureTerminalTrace F w) (Ioo (-3*η/2) (3*η/2)) := by
    intro s hs
    have hAt := hF.contDiffAt (isOpen_Ioo.prod isOpen_Ioo |>.mem_nhds (hIn hs))
    exact (contDiffAt_const.mul (hAt.comp s
      ((contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_const))).contDiffWithinAt
  obtain ⟨G,hG,hAgree⟩ := exists_global_curvatureProfile_extension_of_three_halves hη hTrace
  let g := fun s : ℝ => G (s-s₀)
  have hg : ContDiff ℝ 2 g := hG.comp (by fun_prop)
  refine ⟨g,hg,?_⟩
  intro s _ hs
  have hsη : |s-s₀| ≤ η := hs.trans hMesh
  have hsMem : s-s₀ ∈ Icc (-η) η := abs_le.mp hsη
  obtain ⟨hValue,_,hSecond⟩ := hAgree (s-s₀) hsMem
  constructor
  · have hPath' := hPath (s-s₀) hsMem
    rw [sub_add_cancel] at hPath'
    have hMult := mul_le_mul_of_nonneg_left hPath' hw.le
    have hValue' : |g s-X ω s| ≤ w*θ := by
      dsimp only [g]
      rw [hValue]
      unfold curvatureTerminalTrace
      calc
        _ = |w*(F (w⁻¹*(s-s₀),0)-w⁻¹*X ω s)| := by
          congr 1
          rw [mul_sub w (F (w⁻¹*(s-s₀),0)) (w⁻¹*X ω s),mul_inv_cancel_left₀ hw.ne']
        _ = w*|F (w⁻¹*(s-s₀),0)-w⁻¹*X ω s| := by rw [abs_mul,abs_of_pos hw]
        _ ≤ _ := hMult
    have hBudget := mul_le_mul_of_nonneg_left hθ hw.le
    have hNoise := Real.rpow_pos_of_pos hn (-(13/15:ℝ))
    nlinarith only [hValue',hBudget,hwSmall,hNoise]
  · have hDer := secondDeriv_affine_change 1 (-s₀) 1 0 0 s
      (by simpa only [one_mul,sub_eq_add_neg] using hG.contDiffAt)
    have hDer' : deriv (deriv g) s = deriv (deriv G) (s-s₀) := by
      unfold g
      simpa only [one_mul,one_pow,zero_mul,add_zero,sub_eq_add_neg] using hDer
    rw [hDer',hSecond,secondDeriv_curvatureTerminalTrace hw.ne'
      (hF.contDiffAt (isOpen_Ioo.prod isOpen_Ioo |>.mem_nhds (hIn
        ⟨by linarith only [hsMem.1,hη],by linarith only [hsMem.2,hη]⟩)))]
    apply hCurvature
    apply abs_le.mp
    rw [abs_mul,abs_of_pos (inv_pos.mpr hw)]
    calc
      _ ≤ w⁻¹*η := mul_le_mul_of_nonneg_left hsη (inv_nonneg.mpr hw.le)
      _ = η/w := by ring
      _ ≤ _ := hWidth'

end

end AggarwalHuang
