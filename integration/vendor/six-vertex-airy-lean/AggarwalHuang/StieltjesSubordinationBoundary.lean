import AggarwalHuang.StieltjesSubordination
import AggarwalHuang.StieltjesClosedHeight

/-!
# Continuity of the holomorphic Stieltjes inverse up to the real axis
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology NNReal

noncomputable section

def stieltjesClosedPoint (μ : Measure ℝ) (τ E η : ℝ) : ℂ :=
  stieltjesSpectralPoint E (stieltjesClosedHeight μ τ E η)

def stieltjesClosedCoordinate (μ : Measure ℝ) (τ E η : ℝ) : ℝ :=
  (stieltjesCharacteristic μ τ (stieltjesClosedPoint μ τ E η)).re

theorem continuous_stieltjesClosedPoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun q : ℝ × ℝ => stieltjesClosedPoint μ τ q.1 q.2) := by
  have hC := continuous_stieltjesClosedHeight μ hμ hτ
  have hR : Continuous (fun y : ℝ => (y:ℂ)) := Complex.continuous_ofReal
  exact (hR.comp continuous_fst).add ((hR.comp hC).mul continuous_const)

theorem admissible_stieltjesClosedPoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E η : ℝ) :
    let w := stieltjesClosedPoint μ τ E η
    (∀ᵐ x : ℝ ∂μ, (x:ℂ)-w ≠ 0) ∧
    Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ ∧
    (∫ x, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ) ≤ τ⁻¹ := by
  intro w
  by_cases hp : 0 < η
  · have he : w = stieltjesInteriorPoint μ τ E η := by simp only [w,stieltjesClosedPoint,stieltjesInteriorPoint,stieltjesClosedHeight,if_pos hp]
    rw [he]
    obtain ⟨-,hA,hI,hJ⟩ := admissible_stieltjesInteriorPoint μ hμ hτ E hp
    exact ⟨hA,hI,hJ.le⟩
  · have he : w = stieltjesBoundaryPoint μ τ E := by simp only [w,stieltjesClosedPoint,stieltjesBoundaryPoint,stieltjesClosedHeight,if_neg hp]
    rw [he]
    exact admissible_stieltjesBoundaryPoint μ hμ hτ E

theorem lipschitzOnWith_stieltjesTransform_closedPoints
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    LipschitzOnWith (τ⁻¹).toNNReal (stieltjesTransform μ)
      (range (fun q : ℝ × ℝ => stieltjesClosedPoint μ τ q.1 q.2)) := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  rintro _ ⟨⟨E,η⟩,rfl⟩ _ ⟨⟨F,ζ⟩,rfl⟩
  obtain ⟨hE,hEI,hEJ⟩ := admissible_stieltjesClosedPoint μ hμ hτ E η
  obtain ⟨hF,hFI,hFJ⟩ := admissible_stieltjesClosedPoint μ hμ hτ F ζ
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hτ.le)]
  exact norm_stieltjesTransform_sub_le_of_square_bounds μ hF hE hFI hEI hFJ hEJ

theorem continuous_stieltjesClosedCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun q : ℝ × ℝ => stieltjesClosedCoordinate μ τ q.1 q.2) := by
  have hP := continuous_stieltjesClosedPoint μ hμ hτ
  have hL := lipschitzOnWith_stieltjesTransform_closedPoints μ hμ hτ
  have hm : Continuous (fun q : ℝ × ℝ => stieltjesTransform μ (stieltjesClosedPoint μ τ q.1 q.2)) :=
    continuousOn_univ.mp (hL.continuousOn.comp hP.continuousOn (fun q _ => mem_range_self q))
  exact Complex.continuous_re.comp (hP.sub (continuous_const.mul hm))

theorem strictMono_stieltjesClosedCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (η : ℝ) :
    StrictMono (fun E => stieltjesClosedCoordinate μ τ E η) := by
  by_cases hp : 0 < η
  · simpa only [stieltjesClosedCoordinate,stieltjesClosedPoint,stieltjesClosedHeight,if_pos hp,
      stieltjesInteriorCoordinate,stieltjesInteriorPoint] using
      strictMono_stieltjesInteriorCoordinate μ hμ hτ hp
  · simpa only [stieltjesClosedCoordinate,stieltjesClosedPoint,stieltjesClosedHeight,if_neg hp,
      stieltjesBoundaryCoordinate,stieltjesBoundaryPoint] using!
      strictMono_stieltjesBoundaryCoordinate μ hμ hτ

theorem stieltjesClosedCoordinate_subordinationReal_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    stieltjesClosedCoordinate μ τ (stieltjesSubordinationReal μ hμ hτ z) z.im = z.re := by
  by_cases hp : 0 < z.im
  · simpa only [stieltjesClosedCoordinate,stieltjesClosedPoint,stieltjesClosedHeight,if_pos hp,
      stieltjesInteriorCoordinate,stieltjesInteriorPoint] using
      stieltjesInteriorCoordinate_subordinationReal_eq μ hμ hτ hp
  · unfold stieltjesSubordinationReal
    rw [dif_neg hp]
    simpa only [stieltjesClosedCoordinate,stieltjesClosedPoint,stieltjesClosedHeight,if_neg hp,
      stieltjesBoundaryCoordinate,stieltjesBoundaryPoint] using!
      (stieltjesBoundaryOrderIso μ hμ hτ).apply_symm_apply z.re

private theorem continuous_of_strictMono_coordinate_equation
    (Y : ℝ → ℝ → ℝ) (X : ℂ → ℝ)
    (hCont : ∀ E, Continuous (fun z : ℂ => Y E z.im))
    (hMono : ∀ η, StrictMono (fun E => Y E η))
    (hEq : ∀ z, Y (X z) z.im = z.re) : Continuous X := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := X z - ε
  let b := X z + ε
  have hA : Y a z.im < z.re := (hMono z.im (sub_lt_self (X z) hε)).trans_eq (hEq z)
  have hB : z.re < Y b z.im := (hEq z).symm.trans_lt (hMono z.im (lt_add_of_pos_right (X z) hε))
  have hNA : ∀ᶠ ζ in 𝓝 z, Y a ζ.im < ζ.re :=
    (hCont a).continuousAt.eventually_lt Complex.continuous_re.continuousAt hA
  have hNB : ∀ᶠ ζ in 𝓝 z, ζ.re < Y b ζ.im :=
    Complex.continuous_re.continuousAt.eventually_lt (hCont b).continuousAt hB
  filter_upwards [hNA, hNB] with ζ hZA hZB
  have hLa : a < X ζ := (hMono ζ.im).lt_iff_lt.mp (hZA.trans_eq (hEq ζ).symm)
  have hLb : X ζ < b := (hMono ζ.im).lt_iff_lt.mp ((hEq ζ).trans_lt hZB)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp only [a] at hLa; linarith only [hLa],
    by dsimp only [b] at hLb; linarith only [hLb]⟩

theorem continuous_stieltjesSubordinationReal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (stieltjesSubordinationReal μ hμ hτ) := by
  refine continuous_of_strictMono_coordinate_equation (stieltjesClosedCoordinate μ τ)
    (stieltjesSubordinationReal μ hμ hτ) ?_ (strictMono_stieltjesClosedCoordinate μ hμ hτ)
    (stieltjesClosedCoordinate_subordinationReal_eq μ hμ hτ)
  intro E
  have hArg : Continuous (fun ζ : ℂ => (E, ζ.im)) :=
    continuous_const.prodMk Complex.continuous_im
  let Q (p : ℝ × ℝ) := stieltjesClosedCoordinate μ τ p.1 p.2
  have hQ : Continuous Q := continuous_stieltjesClosedCoordinate μ hμ hτ
  change Continuous (Q ∘ (fun ζ : ℂ => (E, ζ.im)))
  exact hQ.comp hArg

theorem stieltjesSubordination_eq_closedPoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    stieltjesSubordination μ hμ hτ z = stieltjesClosedPoint μ τ
      (stieltjesSubordinationReal μ hμ hτ z) z.im := by
  by_cases hp : 0 < z.im <;>
    simp only [stieltjesSubordination,stieltjesClosedPoint,stieltjesInteriorPoint,stieltjesBoundaryPoint,
      stieltjesClosedHeight,hp,if_true,if_false]

theorem continuous_stieltjesSubordination
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (stieltjesSubordination μ hμ hτ) := by
  rw [show stieltjesSubordination μ hμ hτ =
      (fun z => stieltjesClosedPoint μ τ (stieltjesSubordinationReal μ hμ hτ z) z.im) from
    funext (stieltjesSubordination_eq_closedPoint μ hμ hτ)]
  exact (continuous_stieltjesClosedPoint μ hμ hτ).comp
    ((continuous_stieltjesSubordinationReal μ hμ hτ).prodMk Complex.continuous_im)

end

end AggarwalHuang
