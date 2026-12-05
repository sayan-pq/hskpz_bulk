module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Fin.InsertNth
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Finite O'Connell–Yor partitions for continuous line inputs -/

noncomputable section

public section

open MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A path descending through `k+1` lines has `k` strictly ordered
internal jump times between its two endpoints. -/
@[expose] def oyJumpSimplex (k : ℕ) (s t : ℝ) : Set (Fin k → ℝ) :=
  {u | StrictMono u ∧ ∀ i, u i ∈ Ioo s t}

/-- Insert the two prescribed endpoints into the vector of internal jump times. -/
@[expose] def oyPathTimes {k : ℕ} (s t : ℝ) (u : Fin k → ℝ) : Fin (k+2) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) s (Fin.snoc (α := fun _ ↦ ℝ) u t)

theorem isOpen_oyJumpSimplex (k : ℕ) (s t : ℝ) : IsOpen (oyJumpSimplex k s t) := by
  let O (i j : Fin k) : Set (Fin k → ℝ) := if i < j then {u | u i < u j} else univ
  have e : oyJumpSimplex k s t = (⋂ i, ⋂ j, O i j) ∩ (⋂ i, (fun u : Fin k → ℝ ↦ u i) ⁻¹' Ioo s t) := by
    ext u
    simp only [oyJumpSimplex,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage]
    refine and_congr_left fun _ ↦ ⟨?_,?_⟩
    · intro h i j
      by_cases hij : i < j
      · simpa only [O,ite_eq_left hij,mem_ofPred_eq] using h hij
      · simp [O,hij]
    · intro h i j hij
      simpa only [O,ite_eq_left hij,mem_ofPred_eq] using h i j
  rw [e]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i < j
    · simpa only [O,ite_eq_left hij] using isOpen_lt (continuous_apply i) (continuous_apply j)
    · simp only [O,ite_eq_right hij,isOpen_univ]
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)

private theorem oyJumpSimplex_cons {k : ℕ} (s t v : ℝ) (u : Fin k → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) v u ∈ oyJumpSimplex (k+1) s t ↔
      v ∈ Ioo s t ∧ u ∈ oyJumpSimplex k v t := by
  simp only [oyJumpSimplex,mem_ofPred_eq,Fin.strictMono_cons,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro ⟨⟨hv,hm⟩,hvt,hu⟩
    exact ⟨hvt,hm,fun i ↦ ⟨hv i,(hu i).2⟩⟩
  · rintro ⟨hvt,hm,hu⟩
    exact ⟨⟨fun i ↦ (hu i).1,hm⟩,hvt,fun i ↦ ⟨hvt.1.trans (hu i).1,(hu i).2⟩⟩

private theorem oyPathTimes_cons {k : ℕ} (s t v : ℝ) (u : Fin k → ℝ) :
    oyPathTimes s t (Fin.cons (α := fun _ ↦ ℝ) v u) =
      Fin.cons (α := fun _ ↦ ℝ) s (oyPathTimes v t u) := by
  simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons v u t]

/-- The positive-temperature partition function in the common line-ensemble
coordinates. `β` multiplies every line increment in the path exponent. -/
@[expose] def oyPartition (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) : ℝ :=
  ∫ u in oyJumpSimplex k s t, exp (β*lineEnsemblePathWeight f base k (oyPathTimes s t u))

theorem continuous_oyPathTimes {k : ℕ} (s t : ℝ) :
    Continuous (oyPathTimes (k := k) s t) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact continuous_const
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_last]
      exact continuous_const
    · simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc]
      exact continuous_apply j

theorem integrableOn_oyPartition (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) :
    IntegrableOn (fun u ↦ exp (β*lineEnsemblePathWeight f base k (oyPathTimes s t u)))
      (oyJumpSimplex k s t) := by
  have hc : Continuous (fun u ↦ exp (β*lineEnsemblePathWeight f base k (oyPathTimes s t u))) :=
    continuous_exp.comp (Continuous.const_mul
      ((continuous_lineEnsemblePathWeight base k).comp (continuous_const.prodMk (continuous_oyPathTimes s t))) β)
  apply (hc.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := s) (b := t))).mono_set
  intro u hu
  exact fun i _ ↦ Ioo_subset_Icc_self (hu.2 i)

theorem oyPartition_zero (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (s t : ℝ) :
    oyPartition β f base 0 s t = exp (β*(f base t-f base s)) := by
  have hs : oyJumpSimplex 0 s t = univ := by
    ext u
    simp only [oyJumpSimplex,mem_ofPred_eq,mem_univ,iff_true]
    exact ⟨fun {i} ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  have hvol : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
    ⟨Measure.pi_empty_univ (fun _ : Fin 0 ↦ volume)⟩
  unfold oyPartition
  rw [hs,Measure.restrict_univ]
  have hW (u : Fin 0 → ℝ) : lineEnsemblePathWeight f base 0 (oyPathTimes s t u) =
      f base t-f base s := by
    unfold lineEnsemblePathWeight
    rw [Finset.sum_eq_single (0:Fin 1)]
    · rfl
    · intro j _ hj
      exact False.elim (hj (Subsingleton.elim _ _))
    · simp
  simp_rw [hW,integral_const,probReal_univ,one_smul]

/-- Integrating over the first jump and then over the remaining path
gives the exact partition recursion. -/
theorem oyPartition_succ (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) :
    oyPartition β f base (k+1) s t =
      ∫ v in Ioo s t, exp (β*(f (base+(k+1)) v-f (base+(k+1)) s))*oyPartition β f base k v t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0
  have he : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0).symm e
  let J (j : ℕ) (v : ℝ) := (oyJumpSimplex j v t).indicator
    (fun u ↦ exp (β*lineEnsemblePathWeight f base j (oyPathTimes v t u)))
  have hE (p : ℝ × (Fin k → ℝ)) : e.symm p = Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_zero,cast_eq]
  let A (v : ℝ) := exp (β*(f (base+(k+1)) v-f (base+(k+1)) s))
  have hFactor (v : ℝ) (u : Fin k → ℝ) :
      J (k+1) s (e.symm (v,u)) = (Ioo s t).indicator (fun w ↦ A w*J k w u) v := by
    rw [hE]
    by_cases h : v ∈ Ioo s t ∧ u ∈ oyJumpSimplex k v t
    · have hu := (oyJumpSimplex_cons s t v u).2 h
      unfold J A
      rw [indicator_of_mem hu,indicator_of_mem h.1,indicator_of_mem h.2,oyPathTimes_cons,lineEnsemblePathWeight_succ]
      simp only [Fin.cons_succ,Fin.cons_zero,Fin.tail_cons,mul_add,exp_add]
      rfl
    · have hu : Fin.cons (α := fun _ ↦ ℝ) v u ∉ oyJumpSimplex (k+1) s t :=
        fun hh ↦ h ((oyJumpSimplex_cons s t v u).1 hh)
      simp only [J,indicator_of_notMem hu]
      by_cases hv : v ∈ Ioo s t
      · simp only [indicator_of_mem hv,indicator_of_notMem (fun hh ↦ h ⟨hv,hh⟩),mul_zero]
      · exact (indicator_of_notMem hv _).symm
  have hI : Integrable (J (k+1) s) :=
    (integrableOn_oyPartition β f base (k+1) s t).integrable_indicator (isOpen_oyJumpSimplex _ _ _).measurableSet
  unfold oyPartition
  rw [← integral_indicator (isOpen_oyJumpSimplex (k+1) s t).measurableSet]
  change (∫ u, J (k+1) s u) = _
  rw [← he.integral_comp' (J (k+1) s)]
  change (∫ p, (J (k+1) s ∘ e.symm) p ∂volume.prod volume) = _
  rw [integral_prod _ (he.integrable_comp_of_integrable hI),← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  change (∫ u : Fin k → ℝ, J (k+1) s (e.symm (v,u))) =
    (Ioo s t).indicator (fun w ↦ A w*oyPartition β f base k w t) v
  by_cases hv : v ∈ Ioo s t
  · simp only [hFactor,indicator_of_mem hv,integral_const_mul,J,oyPartition,
      integral_indicator (isOpen_oyJumpSimplex k v t).measurableSet]
  · simp only [hFactor,indicator_of_notMem hv,integral_zero]

theorem oyPartition_nonneg (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) :
    0 ≤ oyPartition β f base k s t :=
  integral_nonneg fun _ ↦ exp_nonneg _

theorem oyPartition_eq_zero_of_le (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : t ≤ s) : oyPartition β f base (k+1) s t = 0 := by
  rw [oyPartition_succ,Ioo_eq_empty (not_lt.mpr hst)]
  simp

/-- At inverse temperature zero the partition equals the time-simplex volume. -/
theorem oyPartition_zero_temperature (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    oyPartition 0 f base k s t = (t-s)^k/(k.factorial:ℝ) := by
  induction k generalizing s t with
  | zero => simp [oyPartition_zero]
  | succ k ih =>
      rw [oyPartition_succ]
      simp only [zero_mul,exp_zero,one_mul]
      calc
        _ = ∫ v in Ioo s t, (t-v)^k/(k.factorial:ℝ) :=
          setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ih hv.2.le
        _ = (t-s)^(k+1)/((k+1).factorial:ℝ) := by
          rw [integral_div,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hst,
            intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x^k) t,sub_self,integral_pow]
          rw [zero_pow (Nat.add_one_ne_zero k),sub_zero,div_div,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

theorem volumeReal_oyJumpSimplex (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    volume.real (oyJumpSimplex k s t) = (t-s)^k/(k.factorial:ℝ) := by
  have h := oyPartition_zero_temperature (fun _ ↦ 0) 0 k hst
  simpa only [oyPartition,zero_mul,exp_zero,integral_const,smul_eq_mul,mul_one,
    measureReal_restrict_apply_univ] using h

theorem oyPartition_pos (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s < t) :
    0 < oyPartition β f base k s t := by
  unfold oyPartition
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun _ ↦ exp_nonneg _))
    (integrableOn_oyPartition β f base k s t)).2
  have hS : Function.support (fun u ↦ exp (β*lineEnsemblePathWeight f base k (oyPathTimes s t u))) = univ := by
    ext u
    simp [Function.mem_support,exp_ne_zero]
  rw [hS,univ_inter]
  by_contra! hz
  have hZero : volume (oyJumpSimplex k s t) = 0 := le_antisymm hz bot_le
  have hV := volumeReal_oyJumpSimplex k hst.le
  rw [measureReal_def,hZero,ENNReal.toReal_zero] at hV
  exact (div_pos (pow_pos (sub_pos.mpr hst) k) (by exact_mod_cast Nat.factorial_pos k)).ne' hV.symm

theorem oyPathTimes_mem_lineEnsembleJumpTimes {k : ℕ} {s t : ℝ} (hst : s < t)
    {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k s t) :
    oyPathTimes s t u ∈ lineEnsembleJumpTimes k s t := by
  let v := Fin.cons (α := fun _ ↦ ℝ) s u
  have hv : StrictMono v := Fin.strictMono_cons.mpr ⟨fun i ↦ (hu.2 i).1,hu.1⟩
  have hvt : v (Fin.last k) < t := by
    let h (i : Fin (k+1)) : v i < t := Fin.cases hst (fun i ↦ (hu.2 i).2) i
    exact h _
  have hpath : StrictMono (oyPathTimes s t u) := by
    unfold oyPathTimes
    rw [Fin.cons_snoc_eq_snoc_cons,← Fin.insertNth_last']
    exact Fin.strictMono_insertNth_last hv t hvt
  refine ⟨hpath.monotone,rfl,?_⟩
  simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons,Fin.snoc_last]

/-- At positive temperature, the partition is bounded by the volume of
the simplex times the exponentiated last-passage maximum. -/
theorem oyPartition_le_lastPassage {β : ℝ} (hβ : 0 ≤ β) (f : ℕ → C(ℝ,ℝ))
    (base k : ℕ) {s t : ℝ} (hst : s < t) :
    oyPartition β f base k s t ≤
      ((t-s)^k/(k.factorial:ℝ))*exp (β*lineEnsembleLastPassage f base k s t) := by
  let C := exp (β*lineEnsembleLastPassage f base k s t)
  have hIc : IntegrableOn (fun _ : Fin k → ℝ ↦ C) (oyJumpSimplex k s t) := by
    apply (continuous_const.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := s) (b := t))).mono_set
    intro u hu i _
    exact Ioo_subset_Icc_self (hu.2 i)
  calc
    _ ≤ ∫ _ in oyJumpSimplex k s t, C := by
      apply setIntegral_mono_on (integrableOn_oyPartition β f base k s t) hIc
        (isOpen_oyJumpSimplex k s t).measurableSet
      exact fun u hu ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (lineEnsemblePathWeight_le_lastPassage f base k (oyPathTimes_mem_lineEnsembleJumpTimes hst hu)) hβ)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,volumeReal_oyJumpSimplex k hst.le]

/-- The partition is jointly continuous in temperature, line inputs,
and both time endpoints. -/
theorem continuous_oyPartition (base k : ℕ) :
    Continuous (fun p : ℝ × (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ) ↦
      oyPartition p.1 p.2.1 base k p.2.2.1 p.2.2.2) := by
  induction k with
  | zero =>
      simp_rw [oyPartition_zero]
      have hf : Continuous (fun p : ℝ × (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ) ↦ p.2.1 base) :=
        (continuous_apply base).comp (continuous_fst.comp continuous_snd)
      exact continuous_exp.comp (continuous_fst.mul
        ((hf.eval (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub
          (hf.eval (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
  | succ k ih =>
      let S := ℝ × (ℕ → C(ℝ,ℝ)) × (ℝ × ℝ)
      let F (p : S) (v : ℝ) :=
        exp (p.1*(p.2.1 (base+(k+1)) v-p.2.1 (base+(k+1)) p.2.2.1)) *
          oyPartition p.1 p.2.1 base k v p.2.2.2
      let K (p : S) (w : ℝ) := F p ((p.2.2.2-p.2.2.1)*w+p.2.2.1)
      have mF : Continuous (Function.uncurry F) := by
        unfold Function.uncurry F
        have hf : Continuous (fun p : S × ℝ ↦ p.1.2.1 (base+(k+1))) :=
          (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
        let P (p : S × ℝ) : S := (p.1.1,p.1.2.1,(p.2,p.1.2.2.2))
        have mP : Continuous P := by unfold P S; fun_prop
        have hV : Continuous (fun p : S × ℝ ↦ oyPartition p.1.1 p.1.2.1 base k p.2 p.1.2.2.2) :=
          ih.comp mP
        refine (continuous_exp.comp ((continuous_fst.comp continuous_fst).mul
          ((hf.eval continuous_snd).sub (hf.eval ?_)))).mul hV
        exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
      have mK : Continuous (Function.uncurry K) := by
        have hK : Continuous (fun p : S × ℝ ↦ (p.1,(p.1.2.2.2-p.1.2.2.1)*p.2+p.1.2.2.1)) := by
          unfold S
          fun_prop
        exact mF.comp hK
      have he (p : S) :
          oyPartition p.1 p.2.1 base (k+1) p.2.2.1 p.2.2.2 =
            max 0 (p.2.2.2-p.2.2.1)*(∫ w in (0:ℝ)..1, K p w) := by
        by_cases h : p.2.2.1 ≤ p.2.2.2
        · rw [oyPartition_succ]
          change (∫ v in Ioo p.2.2.1 p.2.2.2, F p v) = _
          rw [max_eq_right (sub_nonneg.mpr h),restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le h]
          unfold K
          rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add,mul_zero,zero_add,mul_one,sub_add_cancel]
        · rw [oyPartition_eq_zero_of_le _ _ _ _ (le_of_not_ge h),max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),zero_mul]
      simp_rw [he]
      have hM : Continuous (fun p : S ↦ max 0 (p.2.2.2-p.2.2.1)) := by
        unfold S
        fun_prop
      exact hM.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' mK 0 1)

end HalfSpaceKPZ.Polymer
