import AggarwalHuang.DysonLocalCoreSourceReflection
import AggarwalHuang.DysonSourceNativeGraphResidueEnlargedCoreBound
import AggarwalHuang.DysonDescentGraphSourceReflection

/-! # The genuine mirrored-source local GR estimate with original RG colors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_halfPhase_window_mirrored_native_graph_residue_enlarged_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cR : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (hUpperb : ∀ r,0 < (Sb r).im) (hUppera : ∀ r,0 < (Sa r).im)
    (hPhaseb : ∀ r,finiteDysonPhase t b x (Sb r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
      ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hPhasea : ∀ r,finiteDysonPhase t a x (Sa r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
      ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hLine : 3*P < cR) (f₁ f₂ : Bool) :
    let rb := 10*dysonResidueRadialCutoff x u₂ v₂ P
    let ra := 10*dysonResidueRadialCutoff x u₁ v₁ P
    let K := dysonNativeGraphResidueCoreKernel (fun i => -x i) DB.graph.negConj DA.graph.negConj
      t (-b) (-a) (-cR) (fun r => -conj (Sa r)) (fun r => -conj (Sb r)) f₂ f₁
    IntegrableOn K (Icc (-ra) ra ×ˢ Icc (-rb) rb) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ Icc (-rb) rb,‖K p‖ ∂volume.prod volume) ≤
        200000000000000000000000*(Real.log P)^3 := by
  intro rb ra K
  let xn := fun i => -x i
  let NSa := fun r : ℝ => -conj (Sa r)
  let NSb := fun r : ℝ => -conj (Sb r)
  let kn := (m+1)-(k+1)
  have hMassN : dysonHeightMass xn (-u) v=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass
  have hMassAN : dysonHeightMass xn (-u₁) v₁=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass₁
  have hMassBN : dysonHeightMass xn (-u₂) v₂=t⁻¹ := by rw [dysonHeightMass_neg_source];exact hMass₂
  have hGraphAN : dysonGraphEdge t xn (-u₁) v₁= -a := by rw [dysonGraphEdge_neg_source,hGraph₁]
  have hGraphBN : dysonGraphEdge t xn (-u₂) v₂= -b := by rw [dysonGraphEdge_neg_source,hGraph₂]
  have hHalfN := dyson_saddle_half_phase_neg_source x ht hv hMass hX k hHalf
  have hSourceN (i) : |xn i| ≤ A := by simpa only [xn,abs_neg] using hX i
  have haN : |-b-dysonGraphEdge t xn (-u) v| ≤ 1/(24*P^4) := by
    rw [dysonGraphEdge_neg_source,show -b- -dysonGraphEdge t x u v= -(b-dysonGraphEdge t x u v) by ring,abs_neg]
    exact hb
  have hbN : |-a-dysonGraphEdge t xn (-u) v| ≤ 1/(24*P^4) := by
    rw [dysonGraphEdge_neg_source,show -a- -dysonGraphEdge t x u v= -(a-dysonGraphEdge t x u v) by ring,abs_neg]
    exact ha
  have hShiftN : |-a- -b|=(10000*P^10)⁻¹ := by
    rw [show -a- -b=b-a by ring]
    exact hShift
  have hPoint (u v : ℝ) : stieltjesSpectralPoint (-u) v= -conj (stieltjesSpectralPoint u v) := by
    simp only [stieltjesSpectralPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hDiffN (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) : Differentiable ℝ (fun r => -conj (S r)) := by
    intro r
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDiff r).hasDerivAt).neg.differentiableAt
  have hUpperN (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im) : ∀ r,0 < (-conj (S r)).im := by
    intro r
    simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hUpper r
  have hPhaseNa (r : ℝ) : finiteDysonPhase t (-a) xn (NSa r)=
      finiteDysonPhase t (-a) xn (stieltjesSpectralPoint (-u₁) v₁)+
        ((‖dysonSaddleHessian xn (-u₁) v₁‖*r^2/2:ℝ):ℂ) := by
    dsimp only [NSa,xn]
    rw [hPoint,finiteDysonPhase_neg_conj_source x t a (hUppera r),
      finiteDysonPhase_neg_conj_source x t a (by simpa only [stieltjesSpectralPoint_im] using hv₁),
      hPhasea,dysonSaddleHessian_neg_source,Complex.norm_conj]
    simp only [map_add,Complex.conj_ofReal]
    ring
  have hPhaseNb (r : ℝ) : finiteDysonPhase t (-b) xn (NSb r)=
      finiteDysonPhase t (-b) xn (stieltjesSpectralPoint (-u₂) v₂)+
        ((‖dysonSaddleHessian xn (-u₂) v₂‖*r^2/2:ℝ):ℂ) := by
    dsimp only [NSb,xn]
    rw [hPoint,finiteDysonPhase_neg_conj_source x t b (hUpperb r),
      finiteDysonPhase_neg_conj_source x t b (by simpa only [stieltjesSpectralPoint_im] using hv₂),
      hPhaseb,dysonSaddleHessian_neg_source,Complex.norm_conj]
    simp only [map_add,Complex.conj_ofReal]
    ring
  have hGraphN (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t (-a) xn (DA.graph.negConj.path y)).im=
        (finiteDysonPhase t (-a) xn (stieltjesSpectralPoint (-u₁) v₁)).im ∧
      (finiteDysonPhase t (-a) xn (DA.graph.negConj.path y)).re ≤
        (finiteDysonPhase t (-a) xn (stieltjesSpectralPoint (-u₁) v₁)).re := by
    simpa only [DysonDescentGraphPhaseData.negConj_graph,dysonGraphEdge_neg_source,hGraph₁] using DA.negConj.phase y hy
  have hEvenN (y : ℝ) : (DA.graph.negConj.path (-y)).re=(DA.graph.negConj.path y).re := by
    have h := congrArg Complex.re (DA.negConj.reflection y)
    simpa only [DysonDescentGraphPhaseData.negConj_graph,Complex.conj_re] using h
  have h := dyson_halfPhase_window_native_graph_residue_enlarged_core_integrable_bound xn ht hv hMassN kn
    (by simpa only [kn,xn] using hHalfN) hv₂ hv₁ hMassBN hMassAN hGraphBN hGraphAN hP hN hT hInv
    hA hAP hSourceN haN hbN hShiftN DA.graph.negConj hGraphN hEvenN DB.negConj
    NSa NSb (hDiffN Sa hDiffa) (hDiffN Sb hDiffb) (hUpperN Sa hUppera) (hUpperN Sb hUpperb)
    hPhaseNa hPhaseNb (by simpa only [abs_neg] using hbCap) (by simpa only [abs_neg] using haCap)
    (by linarith only [hLine] : -cR < -(3*P)) f₂ f₁
  simpa only [xn,NSa,NSb,rb,ra,K,DysonDescentGraphPhaseData.negConj_graph,
    dysonResidueRadialCutoff,dysonSaddleHessian_neg_source,Complex.norm_conj] using h

end
end AggarwalHuang
