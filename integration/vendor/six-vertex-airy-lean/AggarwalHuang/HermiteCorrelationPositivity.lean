import AggarwalHuang.HermiteFiniteTimeCorrelation

/-!
# Positivity of the finite correlation densities

A configuration with at most the available number of ranks at each
time can be completed by new labels. Integrating the nonnegative
full determinant proves positivity of the retained determinant.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Airy SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem hermiteSiteDet_nonneg_of_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t) (τ : ι → Fin (m+1))
    (hCount : ∀ i, siteCount (t ∘ τ) (t i) ≤ n) (x : ι → ℝ) :
    0 ≤ hermiteSiteDet n (t ∘ τ) x := by
  have hp : 0 < Fintype.card (HermiteSelections n τ) := by
    rw [card_hermiteSelections]
    apply Finset.prod_pos
    intro i _
    rw [card_fiber_eq_siteCount ht τ]
    exact Nat.descFactorial_pos.mpr (hCount i)
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨q,e,he⟩ := exists_labelledEquiv_of_embedding p.val
  have hτ : (fun i : ι => (e (Sum.inl i)).1) = τ :=
    funext fun i => (congrArg Prod.fst (he i)).trans (p.property i)
  let η := fun j : Fin q => (e (Sum.inr j)).1
  have hN (i : Fin (m+1)) : siteCount (t ∘ τ) (t i) + siteCount (t ∘ η) (t i) = n := by
    have h := labelled_siteCount ht e i
    change siteCount (t ∘ (fun i : ι => (e (Sum.inl i)).1)) (t i) +
      siteCount (t ∘ η) (t i) = n at h
    rw [hτ] at h
    exact h
  have hFull (y : Fin q → ℝ) : 0 ≤ hermiteSiteDet n (t ∘ Sum.elim τ η) (Sum.elim x y) := by
    apply hermiteSiteDet_nonneg_of_full ht
    intro i
    have he : t ∘ Sum.elim τ η = Sum.elim (t ∘ τ) (t ∘ η) := by
      funext j
      cases j <;> rfl
    rw [he,siteCount_sum,hN]
  have hNN := integral_nonneg (μ := Measure.pi fun _ : Fin q => gaussianReal 0 1)
    (f := fun y => hermiteSiteDet n (t ∘ Sum.elim τ η) (Sum.elim x y)) hFull
  have h := (hermiteSiteDet_full_marginal_factorial ht τ η hN x).2
  rw [h] at hNN
  exact nonneg_of_mul_nonneg_right hNN (Finset.prod_pos (fun _ _ => by positivity))

theorem finiteHermiteCorrelationDensity_nonneg {T : Finset ℝ} {m n k : ℕ}
    (hn : 0 < n) (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    (z : Fin k → T × ℝ) :
    0 ≤ finiteHermiteCorrelationDensity T n k z := by
  classical
  unfold finiteHermiteCorrelationDensity
  split_ifs with h
  · let τ := fun i => e.symm (z i).1
    let t := fun i : Fin (m+1) => (e i).val*hermiteEdgeStep n
    have hT : StrictMono t := fun _ _ hij =>
      mul_lt_mul_of_pos_right (ht hij) (hermiteEdgeStep_pos hn)
    have hE (i : Fin k) : e (τ i) = (z i).1 := e.apply_symm_apply (z i).1
    have hC (j : Fin (m+1)) : siteCount (t ∘ τ) (t j) ≤ n := by
      have hSite : siteCount (t ∘ τ) (t j) =
          (Finset.univ.filter fun i => (z i).1 = e j).card := by
        unfold siteCount
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,t,
          mul_left_inj' (hermiteEdgeStep_pos hn).ne',Subtype.coe_inj,hE]
      rw [hSite]
      exact h (e j)
    change 0 ≤ rescaledHermiteSiteDet n (fun i => (z i).1.val) (fun i => (z i).2)
    rw [rescaledHermiteSiteDet_eq_jacobian]
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => by unfold heatDensity; positivity)
    have hS : (fun i => (z i).1.val*hermiteEdgeStep n) = t ∘ τ :=
      funext fun i => congrArg (fun s : T => s.val*hermiteEdgeStep n) (hE i).symm
    rw [hS]
    exact hermiteSiteDet_nonneg_of_counts hT τ hC _
  · exact le_rfl

theorem extendedAiryCorrelationDensity_nonneg {T : Finset ℝ} {m k : ℕ}
    (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val)) (z : Fin k → T × ℝ) :
    0 ≤ correlationDensity T k z := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_rescaledHermiteCorrelationDensity T k z)
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop k] with n hn hk
  rw [← finiteHermiteCorrelationDensity_eq_of_le T hk z]
  exact finiteHermiteCorrelationDensity_nonneg hn e ht z

end

end AggarwalHuang
