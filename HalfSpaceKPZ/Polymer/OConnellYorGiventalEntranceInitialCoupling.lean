module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceCenteredKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep

/-! # Same-noise comparison of actual and separately branched entrance triangles -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

theorem oyEntranceTriangleOffsets_apply (n : ℕ) (t : ℝ) (p : OYEntranceTriangle n) :
    oyEntranceTriangleOffsets n t p = p-oyEntranceTriangleBaseline n t := by
  change -oyEntranceTriangleBaseline n t+p = _
  abel

private def rowOffset (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (t : ℝ) (i : Fin (n+1)) : ℝ :=
  oyRankedLogPartition n 1 f i t-oyEntranceCenteredRow n t 0 i

private theorem rowOffset_read (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (t : ℝ) :
    oyEntranceCenteredRow n t (rowOffset n f t) = fun i ↦ oyRankedLogPartition n 1 f i t := by
  funext i
  simp only [oyEntranceCenteredRow,rowOffset,Pi.zero_apply,add_zero]
  ring

private theorem tendsto_rowOffset (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0) :
    Tendsto (rowOffset n f) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (tendsto_oyRankedLogPartition_sub_log_factorial_entrance n i f h₀).sub
    (tendsto_const_nhds (x := log ((i.val.factorial : ℝ)/((n-i.val).factorial : ℝ))))
  have hEq (t : ℝ) : rowOffset n f t i =
      (oyRankedLogPartition n 1 f i t-((n:ℝ)-2*i.val)*log t)-
        log ((i.val.factorial : ℝ)/((n-i.val).factorial : ℝ)) := by
    simp only [rowOffset,oyEntranceCenteredRow,Pi.zero_apply,add_zero]
    ring
  simp only [sub_self] at h
  simpa only [hEq,Pi.zero_apply] using h

/-- For actual continuous drivers beginning at zero, the full
Whittaker link below the actual row concentrates at the entrance centers. -/
theorem tendsto_oyGiventalTriangleKernel_actual_offsets_tail (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ ((oyGiventalTriangleKernel n (fun i ↦ oyRankedLogPartition n 1 f i t)).map
      (oyEntranceTriangleOffsets n t)).real {p | ε ≤ ‖p‖}) (𝓝[>] 0) (𝓝 0) := by
  simpa only [rowOffset_read] using
    tendsto_oyGiventalTriangleKernel_offsets_tail n (tendsto_rowOffset n f h₀) hε

/-- The two full hidden triangles below a shared upper row. The first
uses the actual middle row with an independent lower Whittaker sample. -/
@[expose] def oyEntranceTrianglePairKernel (n : ℕ) : Kernel (OYGiventalRows n) (OYEntranceTriangle n × OYEntranceTriangle (n+1)) :=
  ((oyGiventalTriangleKernel n).comap Prod.snd measurable_snd).prod
    ((oyGiventalTriangleKernel (n+1)).comap Prod.fst measurable_fst)

instance isMarkovKernel_oyEntranceTrianglePairKernel (n : ℕ) : IsMarkovKernel (oyEntranceTrianglePairKernel n) := by
  unfold oyEntranceTrianglePairKernel
  infer_instance

theorem oyEntranceTrianglePairKernel_apply (n : ℕ) (p : OYGiventalRows n) :
    oyEntranceTrianglePairKernel n p = (oyGiventalTriangleKernel n p.2).prod (oyGiventalTriangleKernel (n+1) p.1) := by
  rw [oyEntranceTrianglePairKernel,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]

/-- Sup norm of the input discrepancy seen by the two restarts. -/
@[expose] def oyEntranceTrianglePairError (n : ℕ) (p : OYGiventalRows n ×
    (OYEntranceTriangle n × OYEntranceTriangle (n+1))) : ℝ :=
  ‖(oyEntranceTriangleSplit n).symm (p.1.2,p.2.1)-p.2.2‖

theorem measurable_oyEntranceTrianglePairError (n : ℕ) : Measurable (oyEntranceTrianglePairError n) :=
  (((oyEntranceTriangleSplit n).symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd.fst)).sub
    measurable_snd.snd).norm

private theorem norm_oyEntranceTriangleSplit_symm_le {n : ℕ} (y : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :
    ‖(oyEntranceTriangleSplit n).symm (y,p)‖ ≤ ‖y‖+‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro j
  refine Fin.lastCases ?_ (fun l ↦ ?_) j
  · change ‖Fin.lastCases (motive := fun i ↦ Fin (i.val+1) → ℝ) y p (Fin.last n)‖ ≤ _
    rw [Fin.lastCases_last]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · change ‖Fin.lastCases (motive := fun i ↦ Fin (i.val+1) → ℝ) y p l.castSucc‖ ≤ _
    rw [Fin.lastCases_castSucc]
    exact (norm_le_pi_norm p l).trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem oyEntranceTrianglePairError_le (n : ℕ) (t : ℝ) (x : OYGiventalRows n)
    (p : OYEntranceTriangle n) (q : OYEntranceTriangle (n+1)) :
    oyEntranceTrianglePairError n (x,p,q) ≤
      ‖x.2-oyEntranceCenteredRow n t 0‖+‖oyEntranceTriangleOffsets n t p‖+
        ‖oyEntranceTriangleOffsets (n+1) t q‖ := by
  let E := oyEntranceTriangleSplit n
  let b := oyEntranceTriangleBaseline (n+1) t
  let B := oyEntranceTriangleBaseline n t
  let y := oyEntranceCenteredRow n t 0
  have hLast : oyEntranceTriangleLast b = y := rfl
  have hPrefix : oyEntranceTrianglePrefix b = B := rfl
  have hSub : E.symm (x.2,p)-b = E.symm (x.2-y,p-B) := by
    apply E.injective
    have hL (z : OYEntranceTriangle (n+1)) : (E z).1 = oyEntranceTriangleLast z := rfl
    have hP (z : OYEntranceTriangle (n+1)) : (E z).2 = oyEntranceTrianglePrefix z := rfl
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · rw [hL]
      change oyEntranceTriangleLast (E.symm (x.2,p))-oyEntranceTriangleLast b = _
      rw [hLast,← hL,MeasurableEquiv.apply_symm_apply]
    · rw [hP]
      change oyEntranceTrianglePrefix (E.symm (x.2,p))-oyEntranceTrianglePrefix b = _
      rw [hPrefix,← hP,MeasurableEquiv.apply_symm_apply]
  change ‖E.symm (x.2,p)-q‖ ≤ _
  rw [oyEntranceTriangleOffsets_apply,oyEntranceTriangleOffsets_apply]
  have h := dist_triangle (E.symm (x.2,p)) b q
  rw [dist_comm b q] at h
  simp only [dist_eq_norm] at h
  rw [hSub] at h
  change _ ≤ ‖x.2-y‖+‖p-B‖+‖q-b‖
  exact h.trans (add_le_add (norm_oyEntranceTriangleSplit_symm_le (x.2-y) (p-B)) le_rfl)

/-- Conditional on any deterministic actual entrance trajectory,
the actual-plus-sampled and independently branched triangles are close
in probability for small positive restart times. -/
theorem tendsto_oyEntranceTrianglePairError (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let x (t : ℝ) : OYGiventalRows n := (fun i ↦ oyRankedLogPartition (n+1) 1 f i t,
      fun i ↦ oyRankedLogPartition n 1 (fun j ↦ f (j+1)) i t)
    Tendsto (fun t ↦ (oyEntranceTrianglePairKernel n (x t)).real
      {p | ε ≤ oyEntranceTrianglePairError n (x t,p)}) (𝓝[>] 0) (𝓝 0) := by
  let v (t : ℝ) : OYGiventalRows n := (fun i ↦ oyRankedLogPartition (n+1) 1 f i t,
    fun i ↦ oyRankedLogPartition n 1 (fun j ↦ f (j+1)) i t)
  let d := ε/4
  have hd : 0 < d := by dsimp [d]; positivity
  have hTail₁ := tendsto_oyGiventalTriangleKernel_actual_offsets_tail n (fun j ↦ f (j+1)) (fun j ↦ h₀ (j+1)) hd
  have hTail₂ := tendsto_oyGiventalTriangleKernel_actual_offsets_tail (n+1) f h₀ hd
  have hSmall : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖(v t).2-oyEntranceCenteredRow n t 0‖ < d := by
    have h := (tendsto_rowOffset n (fun j ↦ f (j+1)) (fun j ↦ h₀ (j+1))).norm
    rw [norm_zero] at h
    exact h.eventually_lt_const hd
  have hLim := hTail₁.add hTail₂
  rw [zero_add] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hSmall] with t ht
  let A : Set (OYEntranceTriangle n × OYEntranceTriangle (n+1)) :=
    {p | ε ≤ oyEntranceTrianglePairError n (v t,p)}
  let U : Set (OYEntranceTriangle n) := {p | d ≤ ‖p‖}
  let V : Set (OYEntranceTriangle (n+1)) := {p | d ≤ ‖p‖}
  let E₁ := oyEntranceTriangleOffsets n t
  let E₂ := oyEntranceTriangleOffsets (n+1) t
  let K₁ := oyGiventalTriangleKernel n (v t).2
  let K₂ := oyGiventalTriangleKernel (n+1) (v t).1
  let B := E₁ ⁻¹' U
  let C := E₂ ⁻¹' V
  have hSub : A ⊆ (B ×ˢ univ) ∪ (univ ×ˢ C) := by
    intro p hp
    by_contra H
    have h₁ : ‖E₁ p.1‖ < d := lt_of_not_ge (fun h ↦ H (Or.inl ⟨h,mem_univ _⟩))
    have h₂ : ‖E₂ p.2‖ < d := lt_of_not_ge (fun h ↦ H (Or.inr ⟨mem_univ _,h⟩))
    have h := oyEntranceTrianglePairError_le n t (v t) p.1 p.2
    change ε ≤ oyEntranceTrianglePairError n (v t,p) at hp
    dsimp only [d,E₁,E₂] at h₁ h₂ ht
    linarith
  have mU : MeasurableSet U := measurableSet_le measurable_const continuous_norm.measurable
  have mV : MeasurableSet V := measurableSet_le measurable_const continuous_norm.measurable
  change (oyEntranceTrianglePairKernel n (v t)).real A ≤ (K₁.map E₁).real U+(K₂.map E₂).real V
  rw [oyEntranceTrianglePairKernel_apply]
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
  simp only [measureReal_def,Measure.prod_prod,measure_univ,mul_one,one_mul,Measure.map_apply E₁.measurable mU,
    Measure.map_apply E₂.measurable mV,B,C]
  exact le_rfl

end HalfSpaceKPZ.Polymer
