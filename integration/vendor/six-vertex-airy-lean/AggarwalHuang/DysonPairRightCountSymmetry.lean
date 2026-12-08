import AggarwalHuang.DysonPairRightPositiveCount
import AggarwalHuang.DysonCountConjugation

/-!
# Reflection of the negative-descent local count integral
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

theorem smallSupport_graph_negative_local_remainder_eq_neg_conj
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ))
    {u v t : ℝ} (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv' : v ≤ 1/8)
    (ht : 0 < t) (y : ℝ) (z : ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    (F z)⁻¹*(∫ a in (-1/8:ℝ)..0, γ.velocity a*(deriv F (γ.path a)/(γ.path a-z))) =
      -conj ((F (conj z))⁻¹*(∫ a in (0:ℝ)..(1/8:ℝ),
        γ.velocity a*(deriv F (γ.path a)/(γ.path a-conj z)))) := by
  intro F γ
  let K (z : ℂ) (a : ℝ) := γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))
  have hK (A : ℝ) (hA : A ∈ Ioo (0:ℝ) (1/8)) : K z (-A) = -conj (K (conj z) A) := by
    have hRe (i : Fin (m+1)) : 0 < (γ.path A-(x i:ℂ)).re := by
      rw [dysonPairDescentGraph_path_positive ⟨hA.1.le,hA.2.le⟩]
      simp only [dysonPairSaddleRay,Complex.sub_re,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
        sub_self,add_zero,one_mul]
      linarith only [hu.1,hA.1,hv',(abs_le.mp (hx i)).2]
    have hSlit (i : Fin (m+1)) : γ.path A-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hRe i))
    have hCSlit (i : Fin (m+1)) : conj (γ.path A)-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simpa only [Complex.sub_re,Complex.conj_re,Complex.ofReal_re] using hRe i))
    dsimp only [K]
    rw [dysonPairDescentGraph_path_neg,dysonPairDescentGraph_velocity_neg_of_pos hA,
      deriv_gaussianInverseHeatIntegrand_dyson_conj x ht y (γ.path A) hSlit hCSlit]
    dsimp only [F,γ]
    simp only [map_mul,map_div₀,map_inv₀,map_sub,Complex.conj_conj,
      gaussianInverseHeatIntegrand_dyson_conj]
    ring
  have hPull (z : ℂ) (a b : ℝ) :
      (F z)⁻¹*(∫ A in a..b, γ.velocity A*(deriv F (γ.path A)/(γ.path A-z))) =
        ∫ A in a..b, K z A := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro A _
    dsimp only [K]
    ring
  rw [hPull,hPull]
  have hChange := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (1/8:ℝ)) (K z)
  norm_num only [neg_zero,neg_div] at hChange
  rw [show (-1/8:ℝ) = -(1/8:ℝ) by ring]
  rw [← hChange]
  rw [intervalIntegral_eq_of_eqOn_Ioo (by norm_num : (0:ℝ) ≤ 1/8) hK,
    intervalIntegral.integral_neg,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/8),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/8),integral_conj]

theorem smallSupport_right_upper_negative_count_bound {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v a : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3)
    (Γ : DysonEnclosingContour a (u+v/2)) (has : a ≤ u-1/16+v/2)
    (hRight : ∀ q ∈ Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q = (q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : Γ.lower.path = fun q => conj (Γ.upper.path q)) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let g (q : ℝ) := Γ.upper.velocity q*((F (Γ.upper.path q))⁻¹*
      ∫ A in (-1/8:ℝ)..0, γ.velocity A*(deriv F (γ.path A)/(γ.path A-Γ.upper.path q)))
    IntegrableOn g (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), g q‖ ≤ 307200*Real.pi := by
  intro N t y F γ g
  let G (q : ℝ) := Γ.lower.velocity q*((F (Γ.lower.path q))⁻¹*
      ∫ A in (0:ℝ)..(1/8:ℝ), γ.velocity A*(deriv F (γ.path A)/(γ.path A-Γ.lower.path q)))
  obtain ⟨hI,hB⟩ := smallSupport_right_lower_positive_count_bound hx hu hv hv' hM hNv Γ has hRight hConj
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  have hEq (q : ℝ) (hq : q ∈ Ioo (u-1/16+v/2) (u+v/2)) : g q = -conj (G q) := by
    dsimp only [g,G]
    rw [smallSupport_graph_negative_local_remainder_eq_neg_conj hx hu hv' ht y,
      congrFun hConj q,Γ.upper_velocity_eq_of_tilted_segment has hRight hq,
      Γ.lower_velocity_eq_of_tilted_segment has hRight hConj hq,map_mul]
    dsimp only [F,γ]
    simp only [map_add,map_mul,map_one,Complex.conj_ofNat,Complex.conj_I]
    ring
  have hAE := ae_eq_restrict_Ioc_of_eqOn_Ioo hEq
  refine ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp hI).neg.congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE,integral_neg,integral_conj,norm_neg,Complex.norm_conj]
  exact hB

theorem smallSupport_right_lower_negative_count_bound {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v a : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3)
    (Γ : DysonEnclosingContour a (u+v/2)) (has : a ≤ u-1/16+v/2)
    (hRight : ∀ q ∈ Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q = (q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : Γ.lower.path = fun q => conj (Γ.upper.path q)) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let g (q : ℝ) := Γ.lower.velocity q*((F (Γ.lower.path q))⁻¹*
      ∫ A in (-1/8:ℝ)..0, γ.velocity A*(deriv F (γ.path A)/(γ.path A-Γ.lower.path q)))
    IntegrableOn g (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), g q‖ ≤ 134400*Real.pi := by
  intro N t y F γ g
  let G (q : ℝ) := Γ.upper.velocity q*((F (Γ.upper.path q))⁻¹*
      ∫ A in (0:ℝ)..(1/8:ℝ), γ.velocity A*(deriv F (γ.path A)/(γ.path A-Γ.upper.path q)))
  obtain ⟨hI,hB⟩ := smallSupport_right_upper_positive_count_bound hx hu hv hv' hM hNv Γ has hRight
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  have hEq (q : ℝ) (hq : q ∈ Ioo (u-1/16+v/2) (u+v/2)) : g q = -conj (G q) := by
    dsimp only [g,G]
    rw [smallSupport_graph_negative_local_remainder_eq_neg_conj hx hu hv' ht y,
      congrFun hConj q,Γ.upper_velocity_eq_of_tilted_segment has hRight hq,
      Γ.lower_velocity_eq_of_tilted_segment has hRight hConj hq,map_mul]
    dsimp only [F,γ]
    simp only [Complex.conj_conj,map_sub,map_mul,map_one,Complex.conj_ofNat,Complex.conj_I]
    ring
  have hAE := ae_eq_restrict_Ioc_of_eqOn_Ioo hEq
  refine ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp hI).neg.congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE,integral_neg,integral_conj,norm_neg,Complex.norm_conj]
  exact hB

end
end AggarwalHuang
