import AggarwalHuang.SmallSupportDysonAscentCountBounds

/-!
# A uniform full descent-integral bound above the circular completion
-/

namespace AggarwalHuang

open Set Complex MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem norm_integral_smallSupport_graph_over_circle_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ)
    (hRe : z.re≤u-1/16+v/2)
    (hCircle : z.re^2+z.im^2=(u-1/16+v/2)^2+(1/8:ℝ)^2) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let f (a : ℝ) := γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))
    Integrable f ∧ ‖(F z)⁻¹*∫ a : ℝ, γ.velocity a*(deriv F (γ.path a)/(γ.path a-z))‖≤90603520 := by
  intro N t y F γ f
  have hGeo : dysonPairAscentPoint u v z := Or.inl ⟨hRe,hCircle⟩
  have hz := smallSupport_dysonPairAscentPoint_ne_node hx hu hv hv' hM z hGeo
  have hPos := norm_integral_smallSupport_graph_positive_tail_of_ascentPoint_le hx hu hv hv' hM z hGeo
  have hNeg := norm_integral_smallSupport_graph_negative_tail_of_ascentPoint_le hx hu hv hv' hM z hGeo
  dsimp only at hPos hNeg
  have hVelM : Measurable γ.velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hFM : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv _ _ _).measurable
  have hPathM := γ.continuous_path.measurable
  have hfM : Measurable f :=
    hVelM.mul ((measurable_const.mul (hFM.comp hPathM)).div (hPathM.sub_const z))
  have hMid (a : ℝ) (ha : a∈Ioc (-1/8:ℝ) (1/8)) : ‖f a‖≤31457280 := by
    have ha' : |a|≤(1/8:ℝ) := abs_le.mpr ⟨by linarith only [ha.1],ha.2⟩
    exact norm_smallSupport_graph_simplePole_circle_le hx hu hv hv' hM ha' z hz hRe hCircle
  have hMidI : IntegrableOn f (Ioc (-1/8:ℝ) (1/8)) := by
    apply (integrableOn_const (μ:=volume) (s:=Ioc (-1/8:ℝ) (1/8)) (C:=(31457280:ℝ)) (by simp)).mono'
      hfM.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioc).mono hMid
  have hMidNorm : ‖∫ a in Ioc (-1/8:ℝ) (1/8), f a‖≤7864320 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1/8:ℝ)) (b:=(1/8:ℝ))
      (C:=(31457280:ℝ)) (fun a ha => hMid a (by rwa [uIoc_of_le (by norm_num : (-1/8:ℝ)≤1/8)] at ha))
    rw [intervalIntegral.integral_of_le (by norm_num : (-1/8:ℝ)≤1/8)] at h
    norm_num at h
    simpa only [neg_div] using h
  have hLeftI : IntegrableOn f (Iic (1/8:ℝ)) := by
    have h := integrableOn_union.mpr ⟨hNeg.1,hMidI⟩
    rwa [Iic_union_Ioc_eq_Iic (by norm_num : (-1/8:ℝ)≤1/8)] at h
  have hI : Integrable f := by
    have h := integrableOn_union.mpr ⟨hLeftI,hPos.1⟩
    rw [Iic_union_Ioi] at h
    exact integrableOn_univ.mp h
  have hDisjoint : Disjoint (Iic (-1/8:ℝ)) (Ioc (-1/8:ℝ) (1/8)) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (show (-1/8:ℝ)<a from hb.1).not_ge (show a≤(-1/8:ℝ) from ha)
  have hSplitMid := setIntegral_union hDisjoint measurableSet_Ioc hNeg.1 hMidI
  rw [Iic_union_Ioc_eq_Iic (by norm_num : (-1/8:ℝ)≤1/8)] at hSplitMid
  have hSplit : (∫ a : ℝ, f a)=
      ((∫ a in Iic (-1/8:ℝ), f a)+(∫ a in Ioc (-1/8:ℝ) (1/8), f a))+
        (∫ a in Ioi (1/8:ℝ), f a) := by
    have h := integral_add_compl (s:=Iic (1/8:ℝ)) measurableSet_Iic hI
    rw [compl_Iic,hSplitMid] at h
    exact h.symm
  have hNorm : ‖∫ a : ℝ, f a‖≤90603520 := by
    rw [hSplit]
    refine ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith only [hNeg.2,hMidNorm,hPos.2]
  have hPull : (F z)⁻¹*(∫ a : ℝ, γ.velocity a*(deriv F (γ.path a)/(γ.path a-z)))=
      (∫ a : ℝ, f a) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by unfold f; ring
  exact ⟨hI,by rw [hPull]; exact hNorm⟩

end
end AggarwalHuang
