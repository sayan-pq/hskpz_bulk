import AggarwalHuang.CurveExponentialDoublePole

/-! # Reflected pole differences stay in the slit plane even at real cap endpoints -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem sub_conj_mem_slitPlane_of_nonnegative_graph_straddling
    (G : VerticalGraph) {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im)
    (hRight : (G.path w.im).re < w.re) (hLeft : z.re ≤ (G.path z.im).re) :
    w-conj z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hSum : w.im+z.im=0
  · left
    have hw0 : w.im=0 := by linarith only [hw,hz,hSum]
    have hz0 : z.im=0 := by linarith only [hw,hz,hSum]
    rw [hw0] at hRight
    rw [hz0] at hLeft
    simp only [Complex.sub_re,Complex.conj_re]
    linarith only [hRight,hLeft]
  · right
    simpa only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] using hSum

theorem conj_sub_mem_slitPlane_of_nonnegative_graph_straddling
    (G : VerticalGraph) {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im)
    (hRight : (G.path w.im).re < w.re) (hLeft : z.re ≤ (G.path z.im).re) :
    conj w-z ∈ Complex.slitPlane := by
  have h := sub_conj_mem_slitPlane_of_nonnegative_graph_straddling G hw hz hRight hLeft
  have hConj : ∀ v : ℂ,v ∈ Complex.slitPlane → conj v ∈ Complex.slitPlane := by
    intro v hv
    rcases Complex.mem_slitPlane_iff.mp hv with hr|hi
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [Complex.conj_re] using hr))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.conj_im,neg_ne_zero] using hi))
  simpa only [map_sub,Complex.conj_conj] using hConj _ h

end
end AggarwalHuang
