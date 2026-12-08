import AggarwalHuang.GaussianPairPencilMoments
import SixVertexJams.DysonBridgeMarginal

/-!
# The strict bridge marginal as a Gaussian pairing ensemble
-/

namespace AggarwalHuang

open Matrix Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem dysonBridgeMarginalMeasure_eq_heatPairDensity
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩ =
      (volume.restrict (strictChamber n)).withDensity (fun z => ENNReal.ofReal
        ((heatMatrix t x z).det*(heatMatrix u z y).det/(heatMatrix (t+u) x y).det)) := by
  change (volume.restrict (strictChamber n)).withDensity (fun z => ENNReal.ofReal
    ((normalizedHeatKernel t x z*normalizedHeatKernel u z y*(Matrix.vandermonde z).det^2)/
      normalizedHeatKernel (t+u) x y))=_
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
  congr 1
  rw [det_heatMatrix_eq_vandermonde ht.ne',det_heatMatrix_eq_vandermonde hu.ne',
    det_heatMatrix_eq_vandermonde (add_pos ht hu).ne']
  have hX := (det_vandermonde_pos hx).ne'
  have hY := (det_vandermonde_pos hy).ne'
  have hZ := (det_vandermonde_pos (show StrictMono z from hz)).ne'
  have hK := (normalizedHeatKernel_pos_of_strictMono (add_pos ht hu) x y hx hy).ne'
  field_simp

end
end AggarwalHuang
