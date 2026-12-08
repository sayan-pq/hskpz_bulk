import AggarwalHuang.DysonPairLocalAffineIntegrability
import AggarwalHuang.DysonPairLocalContourVelocity
import AggarwalHuang.DysonCountPhaseFactor

/-!
# The actual positive-descent local count integral on both right ascent segments
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

theorem ae_eq_restrict_Ioc_of_eqOn_Ioo {a b : ℝ} {f g : ℝ → ℂ}
    (h : ∀ q ∈ Ioo a b, f q = g q) : f =ᵐ[volume.restrict (Ioc a b)] g := by
  apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
  exact (ae_restrict_mem measurableSet_Ioo).mono h

theorem intervalIntegral_eq_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (h : ∀ q ∈ Ioo a b, f q = g q) : (∫ q in a..b, f q) = ∫ q in a..b, g q := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact integral_congr_ae (ae_eq_restrict_Ioc_of_eqOn_Ioo h)

private theorem positive_remainder_eq_of_simplePole
    {u v : ℝ} (F : ℂ → ℂ) (V z : ℂ) (K : ℝ → ℂ)
    (hK : ∀ a ∈ Ioo (0:ℝ) (1/8),
      (F z)⁻¹*deriv F ((dysonPairDescentGraph u v).path a)/
        ((dysonPairDescentGraph u v).path a-z) = K a) :
    V*((F z)⁻¹*∫ a in (0:ℝ)..(1/8:ℝ), (dysonPairDescentGraph u v).velocity a*
      (deriv F ((dysonPairDescentGraph u v).path a)/((dysonPairDescentGraph u v).path a-z))) =
      (V*((1/2:ℂ)+I))*(∫ a in (0:ℝ)..(1/8:ℝ), K a) := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral_eq_of_eqOn_Ioo (by norm_num)
  intro a ha
  rw [dysonPairDescentGraph_velocity_positive ha]
  rw [show V*((F z)⁻¹*(((1/2:ℂ)+I)*(deriv F ((dysonPairDescentGraph u v).path a)/
      ((dysonPairDescentGraph u v).path a-z)))) =
      (V*((1/2:ℂ)+I))*((F z)⁻¹*deriv F ((dysonPairDescentGraph u v).path a)/
        ((dysonPairDescentGraph u v).path a-z)) by ring,hK a ha]

private theorem right_positive_transfer {u v : ℝ} (K : ℝ × ℝ → ℂ) (C : ℂ) (g : ℝ → ℂ)
    (hI : Integrable (((Icc (-v) (1/8-v)) ×ˢ (Icc (-v) (1/8-v))).indicator K)
      ((volume : Measure ℝ).prod volume))
    (hEq : ∀ q ∈ Ioo (u-1/16+v/2) (u+v/2),
      g q = C*(∫ a in (0:ℝ)..(1/8:ℝ), K (a-v,2*(u-q)))) :
    IntegrableOn g (Ioc (u-1/16+v/2) (u+v/2)) ∧
      (∫ q in Ioc (u-1/16+v/2) (u+v/2), g q) =
        ∫ q in (u-1/16+v/2)..(u+v/2), ∫ a in (0:ℝ)..(1/8:ℝ), C*K (a-v,2*(u-q)) := by
  have hRaw := (intervalIntegrable_dysonPairLocal_affine (u := u) (v := v)
    (by norm_num : (0:ℝ) ≤ 1/8) K hI).const_mul C
  norm_num only [show (1/8:ℝ)/2 = 1/16 by norm_num] at hRaw
  have hab : u-1/16+v/2 ≤ u+v/2 := by linarith
  have hRawI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hRaw
  refine ⟨hRawI.congr (ae_eq_restrict_Ioc_of_eqOn_Ioo hEq).symm,?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral_eq_of_eqOn_Ioo hab hEq]
  simp_rw [intervalIntegral.integral_const_mul]

theorem smallSupport_right_upper_positive_count_bound {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v a : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3)
    (Γ : DysonEnclosingContour a (u+v/2)) (has : a ≤ u-1/16+v/2)
    (hRight : ∀ q ∈ Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q = (q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let g (q : ℝ) := Γ.upper.velocity q*((F (Γ.upper.path q))⁻¹*
      ∫ a in (0:ℝ)..(1/8:ℝ), γ.velocity a*(deriv F (γ.path a)/(γ.path a-Γ.upper.path q)))
    IntegrableOn g (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), g q‖ ≤ 134400*Real.pi := by
  intro N t y F γ g
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  obtain ⟨hI,-⟩ := norm_integral_smallSupport_dysonPairLocalCount_le hx hu hv hv' hM hNv
  have hEq (q : ℝ) (hq : q ∈ Ioo (u-1/16+v/2) (u+v/2)) :
      g q = (((1:ℂ)-2*I)*((1/2:ℂ)+I))*∫ a in (0:ℝ)..(1/8:ℝ),
        dysonPairLocalCountIntegrand t u v x (a-v,2*(u-q)) := by
    dsimp only [g]
    rw [Γ.upper_velocity_eq_of_tilted_segment has hRight hq]
    apply positive_remainder_eq_of_simplePole
    intro A hA
    have hSlit (i : Fin (m+1)) : γ.path A-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,γ.im_path] using hA.1.ne'))
    have hz (i : Fin (m+1)) : Γ.upper.path q ≠ (x i:ℂ) := by
      intro he
      have h := Γ.upper_im_pos q ⟨has.trans_lt hq.1,hq.2⟩
      rw [he,Complex.ofReal_im] at h
      exact (lt_irrefl _ h)
    have hFac := gaussianInverseHeat_simplePole_eq_phaseDerivative x ht y (γ.path A) (Γ.upper.path q) hSlit hz
    have hZ : Γ.upper.path q = dysonPairSaddleRay (-1) u v (2*(u-q)) := by
      rw [hRight q ⟨hq.1.le,hq.2.le⟩]
      unfold dysonPairSaddleRay
      push_cast
      ring
    rw [dysonPairDescentGraph_path_positive ⟨hA.1.le,hA.2.le⟩,hZ] at hFac ⊢
    exact hFac
  obtain ⟨hGI,hInt⟩ := right_positive_transfer
    (dysonPairLocalCountIntegrand t u v x) (((1:ℂ)-2*I)*((1/2:ℂ)+I)) g hI hEq
  exact ⟨hGI,by rw [hInt]; exact norm_integral_smallSupport_dysonPairLocalCount_velocity_affine_le hx hu hv hv' hM hNv⟩

theorem smallSupport_right_lower_positive_count_bound {m : ℕ} {x : Fin (m+1) → ℝ}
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
      ∫ a in (0:ℝ)..(1/8:ℝ), γ.velocity a*(deriv F (γ.path a)/(γ.path a-Γ.lower.path q)))
    IntegrableOn g (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), g q‖ ≤ 307200*Real.pi := by
  intro N t y F γ g
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  obtain ⟨hI,-⟩ := norm_integral_smallSupport_dysonPairCrossLocalCount_le hx hu hv hv' hM hNv
  have hEq (q : ℝ) (hq : q ∈ Ioo (u-1/16+v/2) (u+v/2)) :
      g q = (((1:ℂ)+2*I)*((1/2:ℂ)+I))*∫ a in (0:ℝ)..(1/8:ℝ),
        dysonPairCrossLocalCountIntegrand t u v x (a-v,2*(u-q)) := by
    dsimp only [g]
    rw [Γ.lower_velocity_eq_of_tilted_segment has hRight hConj hq]
    apply positive_remainder_eq_of_simplePole
    intro A hA
    have hSlit (i : Fin (m+1)) : γ.path A-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,γ.im_path] using hA.1.ne'))
    have hz (i : Fin (m+1)) : Γ.lower.path q ≠ (x i:ℂ) := by
      intro he
      have h := Γ.lower_im_neg q ⟨has.trans_lt hq.1,hq.2⟩
      rw [he,Complex.ofReal_im] at h
      exact (lt_irrefl _ h)
    have hFac := gaussianInverseHeat_simplePole_eq_phaseDerivative x ht y (γ.path A) (Γ.lower.path q) hSlit hz
    have hZ : Γ.lower.path q = conj (dysonPairSaddleRay (-1) u v (2*(u-q))) := by
      rw [congrFun hConj q,hRight q ⟨hq.1.le,hq.2.le⟩]
      congr 1
      unfold dysonPairSaddleRay
      push_cast
      ring
    rw [dysonPairDescentGraph_path_positive ⟨hA.1.le,hA.2.le⟩,hZ] at hFac ⊢
    exact hFac
  obtain ⟨hGI,hInt⟩ := right_positive_transfer
    (dysonPairCrossLocalCountIntegrand t u v x) (((1:ℂ)+2*I)*((1/2:ℂ)+I)) g hI hEq
  exact ⟨hGI,by rw [hInt]; exact norm_integral_smallSupport_dysonPairCrossLocalCount_velocity_affine_le hx hu hv hv' hM hNv⟩

end
end AggarwalHuang
