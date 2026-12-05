module

public import HalfSpaceKPZ.Polymer.RankThreeDysonChronologicalTest
public import HalfSpaceKPZ.Polymer.TropicalRankThreePathMarkedReadout

/-! # Bounded continuous cylinders testing visible rows and one hidden mark -/

noncomputable section
public section

open Finset Filter MeasureTheory Real Set
open scoped Classical NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite product test of visible rows and the final hidden row. -/
@[expose] def rankThreeMarkedGridTest (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hF : ∀ z, F z ∈ Icc (0:ℝ) 1) (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) :
    BoundedContinuousFunction (Fin (grid.length+1) → (Fin 3 → ℝ) × RankThreeHidden) ℝ := by
  let φ (p : Fin (grid.length+1) → (Fin 3 → ℝ) × RankThreeHidden) :=
    (∏ i : Fin grid.length, (grid.get i).2 (p i.succ).1) * F (p (Fin.last grid.length)).2
  have hφ (p) : φ p ∈ Icc (0:ℝ) 1 := by
    have hP₁ : 0 ≤ ∏ i : Fin grid.length, (grid.get i).2 (p i.succ).1 :=
      Finset.prod_nonneg (fun i _ ↦ (hG _ (List.get_mem _ _) _).1)
    have hP₂ : (∏ i : Fin grid.length, (grid.get i).2 (p i.succ).1) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hG _ (List.get_mem _ _) _).1) (fun i _ ↦ (hG _ (List.get_mem _ _) _).2)
    exact ⟨mul_nonneg hP₁ (hF _).1,(mul_le_of_le_one_right hP₁ (hF _).2).trans hP₂⟩
  have hC : Continuous φ := by
    apply Continuous.mul
    · exact continuous_finsetProd _ fun i _ ↦ (grid.get i).2.continuous.comp (continuous_fst.comp (continuous_apply i.succ))
    · exact F.continuous.comp (continuous_snd.comp (continuous_apply _))
  exact BoundedContinuousFunction.mkOfBound ⟨φ,hC⟩ 1 (fun p q ↦ by
    change |φ p-φ q|≤1
    rw [abs_le]
    exact ⟨by linarith only [(hφ p).1,(hφ q).2],by linarith only [(hφ p).2,(hφ q).1]⟩)

theorem rankThreeMarkedGridTest_apply (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hF : ∀ z, F z ∈ Icc (0:ℝ) 1) (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (p : Fin (grid.length+1) → (Fin 3 → ℝ) × RankThreeHidden) :
    rankThreeMarkedGridTest F grid hF hG p =
      (∏ i : Fin grid.length, (grid.get i).2 (p i.succ).1)*F (p (Fin.last grid.length)).2 := rfl

/-- The chronological grid value is the single continuous product test
evaluated at the exact integer prefix array readouts. -/
theorem rankThreeChronologicalGridValue_eq_markedGridTest (N : ℕ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (q : RankThreeIntegralArray) (ω : ℕ → RankThreeWord)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) :
    rankThreeChronologicalGridValue N F q ω grid s =
      rankThreeMarkedGridTest F grid hF hG (fun i ↦
        let t := rankThreeGridTimes grid s i
        let p := rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N t))
        (rankThreeCenteredParticleReadout N (t:ℝ) p,
          rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*(t:ℝ))*rankThreeMesh N) p)) := by
  induction grid generalizing s with
  | nil => simp [rankThreeMarkedGridTest_apply,rankThreeChronologicalGridValue,rankThreeGridTimes]
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    let eval (v : ℝ≥0) : (Fin 3 → ℝ) × RankThreeHidden :=
      let p := rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N v))
      (rankThreeCenteredParticleReadout N (v:ℝ) p,
        rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*(v:ℝ))*rankThreeMesh N) p)
    have hTail (i : Fin (rest.length+1)) : rankThreeGridTimes ((t,G)::rest) s i.succ =
        rankThreeGridTimes rest t i :=
      Fin.cases rfl (fun j ↦ rfl) i
    have hLast : Fin.last (((t,G)::rest).length) = (Fin.last rest.length).succ := rfl
    simp only [rankThreeChronologicalGridValue,ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t,
      rankThreeMarkedGridTest_apply,List.length_cons,Fin.prod_univ_succ,List.get_cons_zero]
    change (G (eval t).1) * ((∏ i : Fin rest.length, (rest.get i).2
        (eval (rankThreeGridTimes rest t i.succ)).1)*F (eval (rankThreeGridTimes rest t (Fin.last rest.length))).2) =
      (G (eval t).1 * ∏ i : Fin rest.length, (rest.get i).2
        (eval (rankThreeGridTimes ((t,G)::rest) s i.succ.succ)).1)*
          F (eval (rankThreeGridTimes ((t,G)::rest) s (Fin.last (((t,G)::rest).length)))).2
    rw [hLast]
    simp_rw [hTail,mul_assoc]

end HalfSpaceKPZ.Polymer
