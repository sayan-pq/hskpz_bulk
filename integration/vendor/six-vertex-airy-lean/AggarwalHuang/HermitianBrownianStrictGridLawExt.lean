import AggarwalHuang.HermitianBrownianPathLawExt

/-!
# Strict time grids starting at zero determine the path law

An arbitrary finite observation family is recovered from the increasing
enumeration of its distinct times after inserting zero. Thus positive
increment transition laws suffice to identify a continuous path law.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian

noncomputable section

theorem hermitianBrownianEigenPath_measure_ext_strict_zero_mesh {n : ℕ}
    {μ ν : Measure (HermitianBrownianEigenPath n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hEval : ∀ (k : ℕ) (u : Fin (k+1) → UnitTime),StrictMono u → u 0=unitTimeZero →
      μ.map (fun p => fun i => p (u i)) = ν.map (fun p => fun i => p (u i))) : μ=ν := by
  apply hermitianBrownianEigenPath_measure_ext
  intro k u
  classical
  let J := insert unitTimeZero (Finset.univ.image u)
  have hZero : unitTimeZero ∈ J := Finset.mem_insert_self _ _
  have hCard : 0 < J.card := Finset.card_pos.mpr ⟨unitTimeZero,hZero⟩
  let l := J.card-1
  have hCardEq : J.card=l+1 := by dsimp only [l]; omega
  let e := J.orderIsoOfFin hCardEq
  let v := J.orderEmbOfFin hCardEq
  let idx := fun i : Fin k => e.symm ⟨u i,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)⟩
  have hRep (i : Fin k) : v (idx i)=u i := by
    change ((e (e.symm ⟨u i,_⟩) : J) : UnitTime)=u i
    rw [e.apply_symm_apply]
  have hStart : v 0=unitTimeZero := by
    let j := e.symm ⟨unitTimeZero,hZero⟩
    have hj : v j=unitTimeZero := by
      change ((e (e.symm ⟨unitTimeZero,hZero⟩) : J) : UnitTime)=unitTimeZero
      rw [e.apply_symm_apply]
    apply le_antisymm
    · exact (v.monotone (Fin.zero_le j)).trans_eq hj
    · change (0:ℝ) ≤ (v 0:ℝ)
      exact (v 0).property.1
  let R := fun z : Fin (l+1) → Fin n → ℝ => fun i : Fin k => z (idx i)
  have hR : Measurable R := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hV : Measurable (fun p : HermitianBrownianEigenPath n => fun i => p (v i)) :=
    measurable_pi_lambda _ (fun i => (continuous_eval_const (v i)).measurable)
  have h := congrArg (fun ρ => Measure.map R ρ) (hEval l v v.strictMono hStart)
  change (μ.map (fun p => fun i => p (v i))).map R=(ν.map (fun p => fun i => p (v i))).map R at h
  rw [Measure.map_map hR hV,Measure.map_map hR hV] at h
  simpa only [Function.comp_def,R,hRep] using h

end
end AggarwalHuang
