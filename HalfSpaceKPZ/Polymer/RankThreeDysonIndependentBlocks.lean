module

public import HalfSpaceKPZ.Polymer.RankThreeDysonGridWord
public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordBlocks
import Mathlib.MeasureTheory.Integral.Pi

/-! # Independent block words realize the backward finite-grid test -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Classical NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Read the words in order, testing the visible row after each block
and the hidden row at the end. -/
@[expose] def rankThreeGridWordProduct (N : ℕ) (F : BoundedContinuousFunction RankThreeHidden ℝ) :
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ)) → ℝ≥0 →
      RankThreeIntegralArray → (Fin grid.length → RankThreeWord) → ℝ
  | [],s,q,_ => F (rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*(s:ℝ))*rankThreeMesh N) q)
  | (t,G)::rest,s,q,w =>
    let p := rankThreeInsertWord q (List.ofFn (w 0).letters)
    if s<t then
      G (rankThreeCenteredParticleReadout N (t:ℝ) p)*rankThreeGridWordProduct N F rest t p (Fin.tail w)
    else 0

/-- Lengths of the consecutive floor-clock blocks for a visible schedule. -/
@[expose] def rankThreeGridBlockLengths (N : ℕ) :
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ)) → ℝ≥0 → Fin grid.length → ℕ
  | [],_ => Fin.elim0
  | (t,_)::rest,s => Fin.cons (poissonDriverVertex N t-poissonDriverVertex N s)
      (rankThreeGridBlockLengths N rest t)

private theorem rankThreeGridWordProduct_mem_Icc (N : ℕ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (q : RankThreeIntegralArray)
    (w : Fin grid.length → RankThreeWord) : rankThreeGridWordProduct N F grid s q w ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing s q with
  | nil => exact hF _
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    rw [rankThreeGridWordProduct]
    split
    · have h := hG (t,G) List.mem_cons_self (rankThreeCenteredParticleReadout N (t:ℝ)
        (rankThreeInsertWord q (List.ofFn (w 0).letters)))
      have h' := ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t
        (rankThreeInsertWord q (List.ofFn (w 0).letters)) (Fin.tail w)
      exact ⟨mul_nonneg h.1 h'.1,(mul_le_of_le_one_right h.1 h'.2).trans h.2⟩
    · exact ⟨le_rfl,zero_le_one⟩

private theorem rankThreeGridWordProduct_measurable (N : ℕ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (s : ℝ≥0) (q : RankThreeIntegralArray) :
    Measurable (rankThreeGridWordProduct N F grid s q) := by
  exact Measurable.of_discrete

/-- The backward word operator is expectation over independent block
words with the exact grouped Poisson means. -/
theorem rankThreePoissonGridWordTest_eq_integral (N : ℕ)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (q : RankThreeIntegralArray) :
    rankThreePoissonGridWordTest N F grid s q =
      ∫ w, rankThreeGridWordProduct N F grid s q w
        ∂Measure.pi (fun j ↦ rankThreePoissonWordLaw (3*(rankThreeGridBlockLengths N grid s j:ℝ≥0))) := by
  induction grid generalizing s q with
  | nil => simp only [rankThreePoissonGridWordTest,rankThreeGridWordProduct,integral_const,probReal_univ,one_smul]
  | cons p rest ih =>
    obtain ⟨t,G⟩ := p
    by_cases hst : s<t
    · let τ (i : Fin ((t,G)::rest).length) :=
        rankThreePoissonWordLaw (3*(rankThreeGridBlockLengths N ((t,G)::rest) s i:ℝ≥0))
      let H := rankThreeGridWordProduct N F ((t,G)::rest) s q
      have hU (p : RankThreeIntegralArray) : G (rankThreeCenteredParticleReadout N (t:ℝ) p)*
          rankThreePoissonGridWordTest N F rest t p ∈ Icc (0:ℝ) 1 := by
        have h := hG (t,G) List.mem_cons_self (rankThreeCenteredParticleReadout N (t:ℝ) p)
        have h' := rankThreePoissonGridWordTest_mem_Icc N F hF rest (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) t p
        exact ⟨mul_nonneg h.1 h'.1,(mul_le_of_le_one_right h.1 h'.2).trans h.2⟩
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rest.length+1) ↦ RankThreeWord) 0
      have he := (measurePreserving_piFinSuccAbove τ 0).symm e
      have hI : Integrable H (Measure.pi τ) :=
        (integrable_const (1:ℝ)).mono' (rankThreeGridWordProduct_measurable N F ((t,G)::rest) s q).aestronglyMeasurable
          (ae_of_all _ fun w ↦ by
            have hw := rankThreeGridWordProduct_mem_Icc N F hF ((t,G)::rest) hG s q w
            rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
            exact hw.2)
      change _ = ∫ w : Fin (rest.length+1) → RankThreeWord, H w ∂Measure.pi τ
      rw [← he.integral_comp' H]
      change _ = ∫ w, (H ∘ e.symm) w ∂((τ 0).prod (Measure.pi fun j ↦ τ ((0:Fin (rest.length+1)).succAbove j)))
      rw [integral_prod _ (he.integrable_comp_of_integrable hI)]
      simp only [rankThreePoissonGridWordTest,ite_eq_left hst]
      rw [rankThreePoissonWordStep_eq_integral _ _ hU]
      apply integral_congr_ae
      exact ae_of_all _ fun w ↦ by
        have hTail (v : Fin rest.length → RankThreeWord) : Fin.tail (e.symm (w,v))=v := by
          funext i
          simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.tail]
        have hHead (v : Fin rest.length → RankThreeWord) : e.symm (w,v) 0=w := by
          simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
        have hHeadList (v : Fin rest.length → RankThreeWord) :
            List.ofFn (e.symm (w,v) 0).letters = List.ofFn w.letters :=
          congrArg (fun u : RankThreeWord ↦ List.ofFn u.letters) (hHead v)
        have hTau (j : Fin rest.length) : τ ((0:Fin (rest.length+1)).succAbove j) =
             rankThreePoissonWordLaw (3*(rankThreeGridBlockLengths N rest t j:ℝ≥0)) := by
          simp only [τ,Fin.zero_succAbove,rankThreeGridBlockLengths,Fin.cons_succ]
        simp only [H,Function.comp_apply,rankThreeGridWordProduct,ite_eq_left hst,hHeadList,hTail,hTau]
        rw [integral_const_mul,← ih (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp))]
    · simp [rankThreePoissonGridWordTest,rankThreeGridWordProduct,hst]

end HalfSpaceKPZ.Polymer
