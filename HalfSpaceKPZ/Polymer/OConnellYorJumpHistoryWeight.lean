module

public import HalfSpaceKPZ.Polymer.OConnellYorJumpHistory

/-! # Continuous-line weight and time-simplex formula for legal histories -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

/-- Fubini over the last coordinate of the ordered time simplex, with
integrability of the resulting one-dimensional integrand. -/
theorem integrate_oyJumpSimplex_last {k : ℕ} (s t : ℝ)
    (G : (Fin (k+1) → ℝ) → ℝ) (hG : IntegrableOn G (oyJumpSimplex (k+1) s t)) :
    IntegrableOn (fun q ↦ ∫ u in oyJumpSimplex k s q, G (Fin.snoc (α := fun _ ↦ ℝ) u q)) (Ioo s t) ∧
      (∫ u in oyJumpSimplex (k+1) s t, G u) =
        ∫ q in Ioo s t, ∫ u in oyJumpSimplex k s q, G (Fin.snoc (α := fun _ ↦ ℝ) u q) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) (Fin.last k)
  have he : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) (Fin.last k)).symm e
  let G' := (oyJumpSimplex (k+1) s t).indicator G
  have hE (p : ℝ × (Fin k → ℝ)) : e.symm p = Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_last']
  have hI : Integrable G' := hG.integrable_indicator (isOpen_oyJumpSimplex _ _ _).measurableSet
  let H (q : ℝ) := ∫ u in oyJumpSimplex k s q, G (Fin.snoc (α := fun _ ↦ ℝ) u q)
  have hPoint : (fun q ↦ ∫ u : Fin k → ℝ, G' (e.symm (q,u))) = (Ioo s t).indicator H := by
    funext q
    unfold H
    by_cases hq : q ∈ Ioo s t
    · rw [indicator_of_mem hq,← integral_indicator (isOpen_oyJumpSimplex k s q).measurableSet]
      apply integral_congr_ae
      apply ae_of_all
      intro u
      dsimp only
      rw [hE]
      simp only [G']
      by_cases hu : u ∈ oyJumpSimplex k s q
      · rw [indicator_of_mem ((oyJumpSimplex_snoc s t q u).2 ⟨hq,hu⟩),indicator_of_mem hu]
      · rw [indicator_of_notMem (fun h ↦ hu ((oyJumpSimplex_snoc s t q u).1 h).2),indicator_of_notMem hu]
    · rw [indicator_of_notMem hq]
      have hzero : ∀ u, G' (e.symm (q,u)) = 0 := fun u ↦ by
        rw [hE]
        simp only [G']
        rw [indicator_of_notMem (fun h ↦ hq ((oyJumpSimplex_snoc s t q u).1 h).1)]
      simp only [hzero,integral_zero]
  have hProd := he.integrable_comp_of_integrable hI
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp (hPoint ▸ hProd.integral_prod_left),?_⟩
  rw [← integral_indicator (isOpen_oyJumpSimplex (k+1) s t).measurableSet]
  change (∫ u, G' u) = _
  rw [← he.integral_comp' G']
  change (∫ p, (G' ∘ e.symm) p ∂volume.prod volume) = _
  rw [integral_prod _ hProd]
  change (∫ q, ∫ u : Fin k → ℝ, G' (e.symm (q,u))) = ∫ q in Ioo s t, H q
  rw [hPoint,integral_indicator measurableSet_Ioo]

variable {m : ℕ} {a b : OYParticleConfiguration m}

/-- The total continuous-line increment on a fixed legal history. All
particles are held at their current configuration between jump times. -/
@[expose] def oyJumpHistoryEnergy (f : ℕ → C(ℝ,ℝ)) (L : ℕ) (p : OYJumpHistory a b)
    (s t : ℝ) (u : Fin p.length → ℝ) : ℝ :=
  ∑ j : Fin (p.length+1), ∑ i : Fin m,
    (f (L-(p.states j).level i) (oyPathTimes s t u j.succ) -
      f (L-(p.states j).level i) (oyPathTimes s t u j.castSucc))

/-- The Brownian polymer weight when the input is a Brownian line sample,
and the deterministic continuous-line weight for general inputs. -/
@[expose] def oyJumpHistoryWeight (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ) (p : OYJumpHistory a b)
    (s t : ℝ) (u : Fin p.length → ℝ) : ℝ :=
  exp (β*oyJumpHistoryEnergy f L p s t u)

theorem continuous_oyJumpHistoryWeight (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (p : OYJumpHistory a b) (s t : ℝ) : Continuous (oyJumpHistoryWeight β f L p s t) := by
  apply continuous_exp.comp
  apply Continuous.const_mul
  unfold oyJumpHistoryEnergy
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  exact ((f _).continuous.comp ((continuous_apply j.succ).comp (continuous_oyPathTimes s t))).sub
    ((f _).continuous.comp ((continuous_apply j.castSucc).comp (continuous_oyPathTimes s t)))

theorem integrableOn_oyJumpHistoryWeight (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (p : OYJumpHistory a b) (s t : ℝ) :
    IntegrableOn (oyJumpHistoryWeight β f L p s t) (oyJumpSimplex p.length s t) := by
  apply ((continuous_oyJumpHistoryWeight β f L p s t).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin p.length ↦ isCompact_Icc (a := s) (b := t))).mono_set
  intro u hu
  exact fun i _ ↦ Ioo_subset_Icc_self (hu.2 i)

/-- The exact continuum integral over the jump times of one legal history. -/
@[expose] def oyJumpHistoryPartition (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ) (p : OYJumpHistory a b)
    (s t : ℝ) : ℝ :=
  ∫ u in oyJumpSimplex p.length s t, oyJumpHistoryWeight β f L p s t u

private def oyConfigurationValue (f : ℕ → C(ℝ,ℝ)) (L : ℕ) (b : OYParticleConfiguration m) (q : ℝ) : ℝ :=
  ∑ i, f (L-b.level i) q

private theorem oyJumpHistoryEnergy_empty (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (a : OYParticleConfiguration m) (s t : ℝ) (u : Fin 0 → ℝ) :
    oyJumpHistoryEnergy f L (OYJumpHistory.empty (a := a)) s t u =
      oyConfigurationValue f L a t - oyConfigurationValue f L a s := by
  change (∑ j : Fin 1, ∑ i : Fin m,
    (f (L-a.level i) (oyPathTimes s t u j.succ)-f (L-a.level i) (oyPathTimes s t u j.castSucc))) = _
  rw [Fin.sum_univ_one,sum_sub_distrib]
  rfl

private theorem oyJumpHistoryEnergy_snoc (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (s t q : ℝ) (j : Fin m) (h : oyAllowedPredecessor b j)
    (p : OYJumpHistory a (oyPredecessor b j h)) (u : Fin p.length → ℝ) :
    oyJumpHistoryEnergy f L (OYJumpHistory.snoc j h p) s t (Fin.snoc (α := fun _ ↦ ℝ) u q) =
      oyJumpHistoryEnergy f L p s q u + (oyConfigurationValue f L b t - oyConfigurationValue f L b q) := by
  unfold oyJumpHistoryEnergy
  let W := oyPathTimes s t (Fin.snoc (α := fun _ ↦ ℝ) u q)
  let S := Fin.snoc (α := fun _ ↦ OYParticleConfiguration m) p.states b
  change (∑ l : Fin (p.length+2), ∑ i : Fin m,
    (f (L-(S l).level i) (W l.succ)-f (L-(S l).level i) (W l.castSucc))) = _
  simp only [W,oyPathTimes_snoc]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  congr 1
  · apply sum_congr rfl
    intro l _
    simp only [S,Fin.snoc_castSucc,Fin.succ_castSucc]
  · simp only [S,Fin.snoc_last,Fin.succ_last,Fin.snoc_castSucc]
    rw [sum_sub_distrib]
    simp only [oyConfigurationValue,oyPathTimes,Fin.cons_snoc_eq_snoc_cons,Fin.snoc_last]

private theorem oyJumpHistoryPartition_empty (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (a : OYParticleConfiguration m) (s t : ℝ) :
    oyJumpHistoryPartition β f L (OYJumpHistory.empty (a := a)) s t =
      exp (β*(oyConfigurationValue f L a t-oyConfigurationValue f L a s)) := by
  have hSet : oyJumpSimplex 0 s t = Set.univ := by
    ext u
    simp only [oyJumpSimplex,mem_ofPred_eq,mem_univ,iff_true]
    exact ⟨fun {i} ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  have hvol : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
    ⟨Measure.pi_empty_univ (fun _ : Fin 0 ↦ volume)⟩
  change (∫ u in oyJumpSimplex 0 s t, oyJumpHistoryWeight β f L (OYJumpHistory.empty (a := a)) s t u) = _
  rw [hSet,Measure.restrict_univ]
  simp only [oyJumpHistoryWeight,oyJumpHistoryEnergy_empty,integral_const,probReal_univ,one_smul]

private theorem oyJumpHistoryPartition_snoc (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (s t : ℝ) (j : Fin m) (h : oyAllowedPredecessor b j)
    (p : OYJumpHistory a (oyPredecessor b j h)) :
    oyJumpHistoryPartition β f L (.snoc j h p) s t =
      ∫ q in Ioo s t, oyJumpHistoryPartition β f L p s q *
        exp (β*(oyConfigurationValue f L b t-oyConfigurationValue f L b q)) := by
  unfold oyJumpHistoryPartition
  change (∫ u in oyJumpSimplex (p.length+1) s t, oyJumpHistoryWeight β f L (.snoc j h p) s t u) = _
  rw [(integrate_oyJumpSimplex_last s t _ (integrableOn_oyJumpHistoryWeight β f L (.snoc j h p) s t)).2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro q _
  simp only [oyJumpHistoryWeight,oyJumpHistoryEnergy_snoc,mul_add,exp_add,integral_mul_const]

private theorem oyConfigurationValue_predecessor_sub (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (q : ℝ) (j : Fin m) (h : oyAllowedPredecessor b j) :
    oyConfigurationValue f L (oyPredecessor b j h) q-oyConfigurationValue f L b q =
      f (L-(b.level j-1)) q-f (L-b.level j) q := by
  simp only [oyConfigurationValue,← sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp [oyPredecessor,oyPredecessorLevels]
  · intro i _ hi
    simp [oyPredecessor,oyPredecessorLevels,Function.update_of_ne hi]
  · simp

private theorem oyJumpHistoryPartition_eq_weightedIntegral (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (p : OYJumpHistory a b) {s t : ℝ} (hst : s ≤ t) :
    oyJumpHistoryPartition β f L p s t =
      exp (β*(oyConfigurationValue f L b t-oyConfigurationValue f L a s))*
        p.weightedIntegral (oyLineJumpWeight β f L) s t := by
  induction p generalizing t with
  | empty => rw [oyJumpHistoryPartition_empty,OYJumpHistory.weightedIntegral,mul_one]
  | @snoc b j h p ih =>
    rw [oyJumpHistoryPartition_snoc,OYJumpHistory.weightedIntegral,intervalIntegral.integral_of_le hst,
      ← integral_const_mul,← restrict_Ioo_eq_restrict_Ioc]
    apply setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo s t))
    intro q hq
    dsimp only
    rw [ih hq.1.le]
    have hL : b.level j-1+1 = b.level j := by have := h.1; omega
    have hE := oyConfigurationValue_predecessor_sub f L q j h
    simp only [oyLineJumpWeight,ContinuousMap.coe_mk,hL]
    rw [mul_right_comm,← exp_add,← mul_assoc,← exp_add]
    congr 2
    linarith only [congrArg (β*·) hE]

/-- The continuous-line multipath partition is the sum of the original
Brownian or deterministic path weights over all legal histories and
their ordered time-simplexes. -/
theorem oyNonintersectingLinePartition_eq_sum_history (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (a b : OYParticleConfiguration m) {s t : ℝ} (hst : s ≤ t) :
    oyNonintersectingLinePartition β f L a b s t =
      ∑ p : OYJumpHistory a b, oyJumpHistoryPartition β f L p s t := by
  simp_rw [oyJumpHistoryPartition_eq_weightedIntegral β f L _ hst]
  rw [← mul_sum,OYJumpHistory.sum_weightedIntegral,oyNonintersectingLinePartition]
  unfold oyConfigurationValue
  rw [← Real.exp_sum,← Real.exp_sum]
  rw [show (∑ i, -β*f (L-a.level i) s) = -β*∑ i, f (L-a.level i) s by rw [mul_sum],
    show (∑ j, β*f (L-b.level j) t) = β*∑ j, f (L-b.level j) t by rw [mul_sum]]
  rw [mul_right_comm,← exp_add]
  congr 2
  ring

end HalfSpaceKPZ.Polymer
