import AggarwalHuang.DysonStraightCrossCoreGeometry
import AggarwalHuang.DysonArcAeReversalTransport

/-! # Exact upper-source reflection and reversal for the actual straight connector -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem unit_reversal_integral (U V : DysonContourArc 0 1)
    (hPath : ∀ q,U.path q=V.path (1-q))
    (hVel : ∀ q,U.velocity q= -V.velocity (1-q)) (F : ℂ → ℂ) :
    U.integral F= -V.integral F := by
  unfold DysonContourArc.integral
  simp_rw [hPath,hVel,neg_mul]
  rw [intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun q => V.velocity q*F (V.path q)) 1
  simpa only [sub_zero,sub_self] using congrArg (fun z : ℂ => -z) h

theorem straightDysonContourArc_integrals_negConj_swapped (z₀ z₁ : ℂ) :
    let K := straightDysonContourArc z₀ z₁
    let Km := straightDysonContourArc (-conj z₁) (-conj z₀)
    (∀ F,Km.integral F= -K.negConj.integral F) ∧
    (∀ F,Km.conjugate.integral F= -K.negConj.conjugate.integral F) := by
  intro K Km
  have hPath (q : ℝ) : Km.path q=K.negConj.path (1-q) := by
    dsimp only [K,Km,straightDysonContourArc,DysonContourArc.negConj_path]
    simp only [map_add,map_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_one,map_one]
    ring
  have hVel (q : ℝ) : Km.velocity q= -K.negConj.velocity (1-q) := by
    dsimp only [K,Km,straightDysonContourArc,DysonContourArc.negConj_velocity]
    simp only [map_sub]
    ring
  constructor
  · exact fun F => unit_reversal_integral Km K.negConj hPath hVel F
  · intro F
    apply unit_reversal_integral Km.conjugate K.negConj.conjugate
      (fun q => congrArg conj (hPath q))
    intro q
    change conj (Km.velocity q)= -conj (K.negConj.velocity (1-q))
    rw [hVel,map_neg]

end
end AggarwalHuang
