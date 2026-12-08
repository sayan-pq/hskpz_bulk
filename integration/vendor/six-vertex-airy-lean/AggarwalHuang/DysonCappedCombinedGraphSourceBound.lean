import AggarwalHuang.DysonActualRadialGraphPhysicalIntegrability
import AggarwalHuang.DysonCappedPhysicalKernelTransfer
import AggarwalHuang.DysonPhysicalRemainderLimit
import AggarwalHuang.DysonCappedCombinedCovarianceFormula

/-! # The source whole-radial graph bound controls the same actual capped contours -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem eventually_dyson_capped_combined_covariance_graph_bound_of_uniform_radial_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb A P : ℝ}
    (ht : 0 < t) (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (hGraph : dysonUniformRadialGraphProductData x DA.graph DB.graph t ua va ub vb P)
    (hObs : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb)
    (hSource : ∀ i,|x i| ≤ A)
    (S_b S_a : ℝ → ℂ) (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
    (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a))
    (hZb : S_b 0=stieltjesSpectralPoint ub vb) (hZa : S_a 0=stieltjesSpectralPoint ua va)
    (hUb : ∀ r,0 < (S_b r).im) (hUa : ∀ r,0 < (S_a r).im)
    (hPb : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hPa : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ)) :
    let a := dysonGraphEdge t x ua va
    let b := dysonGraphEdge t x ub vb
    let K := dysonGraphTwoPoleOuterKernel x t a b DA.graph DB.graph
    let B := (1024*(10:ℝ)^36)*(Real.log P)^8+1
    ∀ᶠ T in atTop,∀ cL cR : ℝ,
      ∀ C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b cR cL T S_b S_a hDb hDCb hDa hDCa,
      (∀ e f : Bool,Integrable
        (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
          (if f then C.second.upper.conjugate else C.second.upper) K)
        ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
          (volume.restrict (Ioc (S_a (-T)).re (S_a T).re)))) ∧
      (∀ e f : Bool,‖(if e then C.first.upper.conjugate else C.first.upper).integral (fun z =>
        (if f then C.second.upper.conjugate else C.second.upper).integral (K z))‖ ≤ B) ∧
      ‖C.first.integral (fun z => C.second.integral (K z))‖ ≤ 4*B := by
  classical
  intro a b K B
  choose Zb qb hZbU hZbP hqb hEndb using fun i : Fin 2 =>
    dyson_radial_remote_endpoint_ascent_reparametrization x hvb S_b hDb.continuous hUb hPb (i=0)
  choose Za qa hZaU hZaP hqa hEnda using fun i : Fin 2 =>
    dyson_radial_remote_endpoint_ascent_reparametrization x hva S_a hDa.continuous hUa hPa (i=0)
  have hFixed (e f : Bool) : ∀ᶠ T in atTop,∀ cL cR : ℝ,
      ∀ C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t a b cR cL T S_b S_a hDb hDCb hDa hDCa,
      Integrable (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
        (if f then C.second.upper.conjugate else C.second.upper) K)
        ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
          (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) ∧
      ‖(if e then C.first.upper.conjugate else C.first.upper).integral (fun z =>
        (if f then C.second.upper.conjugate else C.second.upper).integral (K z))‖ ≤ B := by
    let M := fun (i : Fin 3×Fin 3) (T : ℝ) => dysonPhysicalContourProductTerm S_b S_a hDb hDCb hDa hDCa
      (-|T|) |T| (-|T|) |T| (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f K i.1 i.2
    have hFull := hGraph S_a S_b hDa hDb hUa hUb hZa hZb hPa hPb e f
    have hCore (T : ℝ) : ‖M (1,1) T‖ ≤ (1024*(10:ℝ)^36)*(Real.log P)^8 :=
      (norm_dysonPhysicalContourProductTerm_core_le S_b S_a hDb hDCb hDa hDCa
        (by linarith only [abs_nonneg T]) (by linarith only [abs_nonneg T])
        (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f K hFull.1).trans hFull.2
    have hNoncore (i : Fin 3×Fin 3) (hi : i ≠ (1,1)) : Tendsto (M i) atTop (𝓝 0) := by
      have hLim := tendsto_canonical_dyson_noncore_physical_piece_zero x ht hva hvb hMassa hMassb
        DA DB hObs A hSource Zb Za hZbU hZaU hZbP hZaP S_b S_a hDb hDCb hDa hDCa hUb hUa hPb hPa e f
        atTop qb qa hqb hqa (fun T => -|T|) (fun T => |T|) (fun T => -|T|) (fun T => |T|)
        (fun T => by linarith only [abs_nonneg T]) (fun T => by linarith only [abs_nonneg T]) i.1 i.2 hi
      apply hLim.congr'
      filter_upwards [hEndb 0,hEndb 1,hEnda 0,hEnda 1] with T hB0 hB1 hA0 hA1
      have hB0' : Zb 0 (qb 0 T)=S_b (-T) := by simpa using hB0
      have hB1' : Zb 1 (qb 1 T)=S_b T := by simpa using hB1
      have hA0' : Za 0 (qa 0 T)=S_a (-T) := by simpa using hA0
      have hA1' : Za 1 (qa 1 T)=S_a T := by simpa using hA1
      dsimp only [M]
      rw [hB0',hB1',hA0',hA1']
    have hBound := eventually_norm_finite_sum_le_core_add M (1,1) zero_lt_one hNoncore hCore
    have hPhys := eventually_dyson_actual_radial_graph_physical_products_integrable x ht hva hvb hMassa hMassb
      DA DB hObs hSource S_b S_a hDb hDCb hDa hDCa hUb hUa hPb hPa e f hFull.1
    filter_upwards [hBound,hPhys,eventually_gt_atTop (0:ℝ)] with T hB hI hTpos cL cR C
    have h := C.physical_product_integrable_integral_nine hTpos hUb hUa K e f hI
    refine ⟨h.1,?_⟩
    rw [h.2]
    simpa only [M,abs_of_pos hTpos,B] using hB
  have hAll := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun f : Bool => hFixed e f
  filter_upwards [hAll] with T hAll cL cR C
  have hI := fun e f => (hAll e f cL cR C).1
  have hB := fun e f => (hAll e f cL cR C).2
  refine ⟨hI,hB,?_⟩
  have hFirst := (C.first_splits.1.trans (C.first_splits.2.1.trans C.first_splits.2.2)).le
  have hSecond := (C.second_splits.1.trans (C.second_splits.2.1.trans C.second_splits.2.2)).le
  rw [C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst hSecond
    C.first_reflection C.second_reflection K hI]
  unfold nativeFourReflectedDoubleIntegral
  have h00 := hB false false
  have h01 := hB false true
  have h10 := hB true false
  have h11 := hB true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h00 h01)) h10)) h11).trans
      (by ring_nf;exact le_rfl))

end
end AggarwalHuang
