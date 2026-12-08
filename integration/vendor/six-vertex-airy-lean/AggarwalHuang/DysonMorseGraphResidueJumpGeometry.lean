import AggarwalHuang.DysonGraphResidueLocalProjection
import AggarwalHuang.DysonMorseFourPoleGeometry

/-! # The three genuine local jump poles have a source-controlled infrared cutoff -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1500000

theorem dysonMorseRay_phase_sides {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v ρ p κ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ)
    (hκ : 0 ≤ κ) (hD : dysonSaddleHessian x u v*d^2= -(κ:ℂ)) :
    let E := dysonGraphEdge t x u v
    let C := finiteDysonPhase t E x (stieltjesSpectralPoint u v)
    ((finiteDysonPhase t E x (dysonMorseRay G d p)).im=C.im ∧
      (finiteDysonPhase t E x (dysonMorseRay G d p)).re ≤ C.re) ∧
    ((finiteDysonPhase t E x (dysonMorseRay G (I*d) p)).im=C.im ∧
      C.re ≤ (finiteDysonPhase t E x (dysonMorseRay G (I*d) p)).re) := by
  intro E C
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hd
  have hID : dysonSaddleHessian x u v*(I*d)^2=(κ:ℂ) := by
    rw [mul_pow,I_sq,show dysonSaddleHessian x u v*((-1)*d^2)= -(dysonSaddleHessian x u v*d^2) by ring,hD,neg_neg]
  have hW := dysonMorseRay_phase_eq x ht hv hMass G hG hSrc hTarget hd hρ hp
  have hZ := dysonMorseRay_phase_eq x ht hv hMass G hG hSrc hTarget hId hρ hp
  rw [hD] at hW
  rw [hID] at hZ
  have hW' : finiteDysonPhase t E x (dysonMorseRay G d p)-C=((-κ*p^2/2:ℝ):ℂ) := by
    simpa only [E,C,stieltjesSpectralPoint,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat] using hW
  have hZ' : finiteDysonPhase t E x (dysonMorseRay G (I*d) p)-C=((κ*p^2/2:ℝ):ℂ) := by
    simpa only [E,C,stieltjesSpectralPoint,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] using hZ
  have hWI := congrArg Complex.im hW'
  have hZI := congrArg Complex.im hZ'
  have hWR := congrArg Complex.re hW'
  have hZR := congrArg Complex.re hZ'
  simp only [Complex.sub_im,Complex.ofReal_im,sub_eq_zero] at hWI hZI
  simp only [Complex.sub_re,Complex.ofReal_re] at hWR hZR
  have hNon : 0 ≤ κ*p^2/2 := by positivity
  refine ⟨⟨hWI,?_⟩,⟨hZI,?_⟩⟩
  · linarith only [hWR,hNon]
  · linarith only [hZR,hNon]

theorem dysonMorse_graph_residue_jump_radius_lower {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hκ : 0 ≤ κ) (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (p : ℝ × (ℝ × ℝ)) (hp : p ∈ Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ))
    (hJump : verticalGraphCutValue GB (dysonMorseRay G₁ (I*d) p.2.1)-
      verticalGraphCutValue GB (dysonMorseRay G₂ (I*e) p.2.2) ≠ 0) :
    |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤
      14*max ‖dysonMorseRay G₂ e p.1-dysonMorseRay G₂ (I*e) p.2.2‖
        ‖dysonMorseRay G₁ (I*d) p.2.1-dysonMorseRay G₂ (I*e) p.2.2‖ := by
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hd
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hSmallB := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.1)
  have hSmallA := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.2.2)
  have hB : ‖dysonMorseRay G₁ (I*d) p.2.1-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/800 := by
    change ‖dysonMorseRay G₁ (I*d) p.2.1-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hSmallB
    linarith only [hSmallB,hρ₁,hv₁]
  have hA : ‖dysonMorseRay G₂ (I*e) p.2.2-stieltjesSpectralPoint u₂ v₂‖ ≤ v₂/800 := by
    change ‖dysonMorseRay G₂ (I*e) p.2.2-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hSmallA
    linarith only [hSmallA,hρ₂,hv₂]
  have hPhaseB := dysonMorseRay_phase_sides x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁ (abs_le.mpr hp.2.1) hκ hD
  have hPhaseA := dysonMorseRay_phase_sides x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ (abs_le.mpr hp.2.2) hκ hE
  have hPhaseW := dysonMorseRay_phase_sides x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ (abs_le.mpr hp.1) hκ hE
  exact (dyson_graph_residue_cut_jump_localizes x ht hv₂ hv₁ hMass₂ hMass₁ GB hGraph
    (im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.1))
    (im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.2.2))
    hB hA hPhaseB.2.1 hPhaseB.2.2 hPhaseA.2.1 hPhaseA.2.2 hPhaseW.1.1 hPhaseW.1.2 hJump).2.2.2.2

theorem abs_le_planar_sqrt_left (p q : ℝ) : |p| ≤ Real.sqrt (p^2+q^2) := by
  calc
    |p| = Real.sqrt (p^2) := (Real.sqrt_sq_eq_abs p).symm
    _ ≤ Real.sqrt (p^2+q^2) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg q])

theorem exists_dysonMorse_graph_residue_jump_pole_geometry {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hκ : 0 ≤ κ) (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re) :
    ∃ α β γ : ℝ,∀ p ∈ Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),
      verticalGraphCutValue GB (dysonMorseRay G₁ (I*d) p.2.1)-
        verticalGraphCutValue GB (dysonMorseRay G₂ (I*e) p.2.2) ≠ 0 →
      let D₁ := ‖dysonMorseRay G₂ e p.1-dysonMorseRay G₁ (I*d) p.2.1‖
      let D₂ := ‖dysonMorseRay G₂ e p.1-dysonMorseRay G₂ (I*e) p.2.2‖
      let D₃ := ‖dysonMorseRay G₁ (I*d) p.2.1-dysonMorseRay G₂ (I*e) p.2.2‖
      let R := max D₁ (max D₂ D₃)
      Real.sqrt ((p.1-α)^2+(p.2.1-β)^2) ≤ 15*D₁ ∧
      Real.sqrt (p.1^2+p.2.2^2) ≤ 15*D₂ ∧
      Real.sqrt (p.2.1^2+(p.2.2-γ)^2) ≤ 25*D₃ ∧
      |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|/14 ≤ R ∧ R ≤ 6*ρ ∧
      |p.1| ≤ 25*R ∧ |p.2.1| ≤ 25*R ∧ |p.2.2| ≤ 25*R := by
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  obtain ⟨a,b,c,f,-,-,hSame,hMixed⟩ := exists_dysonMorse_fourPole_planar_majorants x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hNorm : κ=‖dysonSaddleHessian x u₁ v₁‖ := by
    have h := congrArg norm hD
    simpa only [norm_mul,norm_pow,hd,one_pow,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hκ] using h.symm
  have hD' : dysonSaddleHessian x u₁ v₁*d^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ) := by rw [←hNorm];exact hD
  obtain ⟨γ,-,hAscent⟩ := exists_dyson_single_cut_ascent_planar_majorant x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hD' hρ hρ₁ hρ₂ hCenters GB hGraph
  refine ⟨c,f,γ,?_⟩
  intro p hp hJump D₁ D₂ D₃ R
  have hOne := hMixed p.1 hp.1 p.2.1 hp.2.1
  have hTwo := hSame p.1 hp.1 p.2.2 hp.2.2
  have hThree := hAscent p.2.1 hp.2.1 p.2.2 hp.2.2 hJump
  have hLow := dysonMorse_graph_residue_jump_radius_lower x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hdU he hρ₁ hρ₂ hκ hD hE GB hGraph p hp hJump
  have hR₁ : D₁ ≤ R := le_max_left _ _
  have hR₂ : D₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₃ : D₃ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR₁
  have hR23 : max D₂ D₃ ≤ R := le_max_right _ _
  have hLow' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|/14 ≤ R := by
    change |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ 14*max D₂ D₃ at hLow
    linarith only [hLow,hR23]
  have hW := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ (abs_le.mpr hp.1)
  have hZB := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.1)
  have hZA := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.2.2)
  change ‖dysonMorseRay G₂ e p.1-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hW
  change ‖dysonMorseRay G₁ (I*d) p.2.1-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hZB
  change ‖dysonMorseRay G₂ (I*e) p.2.2-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hZA
  have hUp₁ : D₁ ≤ 6*ρ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (dysonMorseRay G₂ e p.1) (stieltjesSpectralPoint u₂ v₂) (dysonMorseRay G₁ (I*d) p.2.1)
    have h' := norm_sub_le_norm_sub_add_norm_sub (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) (dysonMorseRay G₁ (I*d) p.2.1)
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (dysonMorseRay G₁ (I*d) p.2.1)] at h'
    dsimp only [D₁]
    linarith only [h,h',hW,hZB,hCenters,hρ]
  have hUp₂ : D₂ ≤ 6*ρ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (dysonMorseRay G₂ e p.1) (stieltjesSpectralPoint u₂ v₂) (dysonMorseRay G₂ (I*e) p.2.2)
    rw [norm_sub_rev (stieltjesSpectralPoint u₂ v₂) (dysonMorseRay G₂ (I*e) p.2.2)] at h
    dsimp only [D₂]
    linarith only [h,hW,hZA,hρ]
  have hUp₃ : D₃ ≤ 6*ρ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (dysonMorseRay G₁ (I*d) p.2.1) (stieltjesSpectralPoint u₁ v₁) (dysonMorseRay G₂ (I*e) p.2.2)
    have h' := norm_sub_le_norm_sub_add_norm_sub (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) (dysonMorseRay G₂ (I*e) p.2.2)
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂),norm_sub_rev (stieltjesSpectralPoint u₂ v₂) (dysonMorseRay G₂ (I*e) p.2.2)] at h'
    dsimp only [D₃]
    linarith only [h,h',hZB,hZA,hCenters,hρ]
  refine ⟨hOne,hTwo,hThree,hLow',max_le hUp₁ (max_le hUp₂ hUp₃),?_,?_,?_⟩
  · have h := (abs_le_planar_sqrt_left p.1 p.2.2).trans hTwo
    linarith only [h,hR₂,hR0]
  · have h := (abs_le_planar_sqrt_left p.2.1 (p.2.2-γ)).trans hThree
    linarith only [h,hR₃]
  · have h := (abs_le_planar_sqrt_left p.2.2 p.1).trans (by simpa only [add_comm] using hTwo)
    linarith only [h,hR₂,hR0]

end
end AggarwalHuang
