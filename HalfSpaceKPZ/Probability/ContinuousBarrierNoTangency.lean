module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # No tangency to a continuous barrier under an independent scalar perturbation -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- Adding an independent atomless scalar times a strictly positive
interior profile makes a weakly avoiding path with strict endpoint gaps
strictly avoid the barrier almost surely. -/
theorem ae_prod_strictBarrier_iff_weak
    {T : ℝ≥0} (b w : C(ℝ≥0,ℝ))
    (hw : ∀ t, 0 < t → t < T → 0 < w t)
    (μ : Measure C(ℝ≥0,ℝ)) (ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] :
    ∀ᵐ p ∂μ.prod ν,
      b 0 < p.1 0+p.2*w 0 → b T < p.1 T+p.2*w T →
      ((∀ t ≤ T, b t ≤ p.1 t+p.2*w t) ↔ ∀ t ≤ T, b t < p.1 t+p.2*w t) := by
  let F (p : C(ℝ≥0,ℝ) × ℝ) := p.1+p.2 • w
  have hF : Continuous F := continuous_fst.add (continuous_snd.smul continuous_const)
  let E : Set (C(ℝ≥0,ℝ) × ℝ) := {p | b 0 < F p 0 ∧ b T < F p T ∧
    (∀ t ≤ T, b t ≤ F p t) ∧ ¬ (∀ t ≤ T, b t < F p t)}
  have hMeas : MeasurableSet E := by
    have hCompact : IsCompact (Iic T) := by
      simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := T))
    have hOpen : IsOpen {p | ∀ t ≤ T, b t < F p t} := by
      let V := {q : C(ℝ≥0,ℝ) | MapsTo q (Iic T) (Ioi (0:ℝ))}
      have hV : IsOpen V := ContinuousMap.isOpen_setOfPred_mapsTo hCompact isOpen_Ioi
      convert hV.preimage (hF.sub (continuous_const (y := b))) using 1
      ext p
      simp [V,MapsTo,sub_pos]
    have hClosed : IsClosed {p | ∀ t ≤ T, b t ≤ F p t} := by
      rw [show {p | ∀ t ≤ T, b t ≤ F p t} = ⋂ t : Iic T, {p | b t.val ≤ F p t.val} by ext p; simp]
      exact isClosed_iInter fun t : Iic T ↦ isClosed_le continuous_const (hF.eval_const t.val)
    exact (isOpen_lt continuous_const (hF.eval_const 0)).measurableSet.inter
      ((isOpen_lt continuous_const (hF.eval_const T)).measurableSet.inter
        (hClosed.measurableSet.inter hOpen.measurableSet.compl))
  have hNon (p : C(ℝ≥0,ℝ)) (y z : ℝ) (hyz : y < z) (hy : (p,y) ∈ E) (hz : (p,z) ∈ E) : False := by
    obtain ⟨t,ht,heq⟩ : ∃ t ≤ T, F (p,z) t ≤ b t := by
      simpa only [not_forall,exists_prop,not_lt] using hz.2.2.2
    have h₀ : 0 < t := by
      by_contra! hs
      have ht₀ : t = 0 := le_antisymm hs bot_le
      subst t
      exact (not_lt_of_ge heq) hz.1
    have hT : t < T := by
      by_contra! hs
      have ht₀ := le_antisymm ht hs
      subst t
      exact (not_lt_of_ge heq) hz.2.1
    have hM : F (p,y) t < F (p,z) t := by
      change p t+y*w t < p t+z*w t
      exact add_lt_add_right (mul_lt_mul_of_pos_right hyz (hw t h₀ hT)) (p t)
    exact (not_lt_of_ge (hy.2.2.1 t ht)) (hM.trans_le heq)
  have hNull (p : C(ℝ≥0,ℝ)) : ν (Prod.mk p ⁻¹' E) = 0 := by
    by_cases he : (Prod.mk p ⁻¹' E).Nonempty
    · obtain ⟨g,hg⟩ := he
      apply measure_mono_null (t := {g}) ?_ (measure_singleton _)
      intro h hh
      change h = g
      exact le_antisymm (le_of_not_gt (fun he ↦ hNon p g h he hg hh))
        (le_of_not_gt (fun he ↦ hNon p h g he hh hg))
    · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
  have hE₀ : (μ.prod ν) E = 0 := by rw [Measure.prod_apply hMeas]; simp only [hNull,lintegral_zero]
  have hAvoid : ∀ᵐ p ∂μ.prod ν, p ∉ E := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hE₀
  filter_upwards [hAvoid] with p hp h₀ hT
  change (∀ t ≤ T, b t ≤ F p t) ↔ ∀ t ≤ T, b t < F p t
  exact ⟨fun hWeak ↦ by_contra fun hStrict ↦ hp ⟨h₀,hT,hWeak,hStrict⟩,fun h t ht ↦ (h t ht).le⟩

end HalfSpaceKPZ
