module

public import HalfSpaceKPZ.Polymer.OConnellYorBridgeMultiCut
public import HalfSpaceKPZ.Polymer.OConnellYorReplicaMoment
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Prod

/-! # Ordered time integrals of O'Connell–Yor replica overlaps -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem ae_injective_oyTimes (m : ℕ) : ∀ᵐ τ : Fin m → ℝ ∂volume, Function.Injective τ := by
  cases m with
  | zero => exact ae_of_all _ fun _ ↦ Function.injective_of_subsingleton _
  | succ m =>
    have h (i j : Fin (m+1)) : ∀ᵐ τ : Fin (m+1) → ℝ ∂volume, i ≠ j → τ i ≠ τ j := by
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h ↦ (h hij).elim
      · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) i
        have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
          volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) i
        have hM : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 ≠ p.2 l} := by
          change MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 l}ᶜ
          have hL : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ p.2 l) :=
            (measurable_pi_apply l).comp measurable_snd
          exact (measurableSet_eq_fun measurable_fst hL).compl
        have hP : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × (Fin m → ℝ))), p.1 ≠ p.2 l := by
          apply (Measure.ae_prod_iff_ae_ae hM).mpr
          refine ae_of_all _ fun w ↦ ?_
          have hn : ∀ᵐ t : ℝ ∂volume, w ≠ t := by simp [ae_iff,measure_singleton]
          exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ (volume : Measure ℝ)) l).ae hn
        filter_upwards [he.quasiMeasurePreserving.ae hP] with τ hτ _
        change τ i ≠ τ (i.succAbove l) at hτ
        rwa [hl] at hτ
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (h i)] with τ hτ i j he
    exact not_not.mp fun hij ↦ hτ i j hij he

private theorem ordered_oyTimePerm_unique {m : ℕ} {τ : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : StrictMono (τ ∘ σ)) : σ = Tuple.sort τ := by
  have hi : Function.Injective τ := by
    intro i j hij
    obtain ⟨u,rfl⟩ := σ.surjective i
    obtain ⟨v,rfl⟩ := σ.surjective j
    exact congrArg σ (hσ.injective hij)
  have hEq := Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ.monotone
  exact Equiv.ext fun i ↦ hi (congrFun hEq i)

/-- Symmetric products on the ordered time simplex have exactly one
factorial share of their mass on the full time cube. -/
theorem integral_oyJumpSimplex_prod (m : ℕ) (s t : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hI : IntegrableOn f (Ioo s t)) :
    (∫ u in oyJumpSimplex m s t, ∏ i, f (u i)) =
      (∫ q in Ioo s t, f q)^m/(m.factorial:ℝ) := by
  classical
  let g := (Ioo s t).indicator f
  let P (u : Fin m → ℝ) := ∏ i, g (u i)
  let permute (σ : Equiv.Perm (Fin m)) := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
  let A (σ : Equiv.Perm (Fin m)) := permute σ ⁻¹' oyJumpSimplex m s t
  let B : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioo s t
  have hπ (σ : Equiv.Perm (Fin m)) : MeasurePreserving (permute σ) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
  have hπeval (σ : Equiv.Perm (Fin m)) (u : Fin m → ℝ) : permute σ u = u ∘ σ := by
    funext i
    simp [permute,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft]
  have hP : Integrable P volume :=
    Integrable.fintype_prod fun _ : Fin m ↦ hI.integrable_indicator measurableSet_Ioo
  have mP : Measurable P := Finset.univ.measurable_fun_prod fun i _ ↦
    (hf.indicator measurableSet_Ioo).comp (measurable_pi_apply i)
  have hA (σ : Equiv.Perm (Fin m)) : MeasurableSet (A σ) :=
    (isOpen_oyJumpSimplex m s t).measurableSet.preimage (permute σ).measurable
  have hd : Pairwise (fun σ ρ ↦ Disjoint (A σ) (A ρ)) := by
    intro σ ρ hne
    apply Set.disjoint_left.mpr
    intro u huσ huρ
    have hσ : StrictMono (u ∘ σ) := hπeval σ u ▸ huσ.1
    have hρ : StrictMono (u ∘ ρ) := hπeval ρ u ▸ huρ.1
    exact hne ((ordered_oyTimePerm_unique hσ).trans (ordered_oyTimePerm_unique hρ).symm)
  have hCover : (⋃ σ, A σ) =ᵐ[volume] B := by
    filter_upwards [ae_injective_oyTimes m] with u hu
    constructor
    · intro h
      obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp h
      simp only [B,Set.mem_pi,Set.mem_univ,true_implies]
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      have hj := hσ.2 j
      rwa [hπeval] at hj
    · intro h
      refine Set.mem_iUnion.mpr ⟨Tuple.sort u, ?_⟩
      change permute (Tuple.sort u) u ∈ oyJumpSimplex m s t
      rw [hπeval]
      exact ⟨fun i j hij ↦ lt_of_le_of_ne (Tuple.monotone_sort u hij.le)
        ((hu.comp (Tuple.sort u).injective).ne hij.ne),fun i ↦ h _ (Set.mem_univ _)⟩
  have hInv (σ : Equiv.Perm (Fin m)) :
      (∫ u in A σ, P u) = ∫ u in oyJumpSimplex m s t, P u := by
    let Q := (oyJumpSimplex m s t).indicator P
    have hSym (u : Fin m → ℝ) : P (permute σ u) = P u := by
      rw [hπeval]
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    have hQ : (A σ).indicator P = Q ∘ permute σ := by
      funext u
      by_cases hu : u ∈ A σ
      · rw [indicator_of_mem hu]
        exact ((indicator_of_mem (show permute σ u ∈ oyJumpSimplex m s t from hu) _).trans (hSym u)).symm
      · rw [indicator_of_notMem hu]
        exact (indicator_of_notMem (show permute σ u ∉ oyJumpSimplex m s t from hu) _).symm
    rw [← integral_indicator (hA σ),← integral_indicator (isOpen_oyJumpSimplex m s t).measurableSet,hQ]
    have h := integral_map (μ := (volume : Measure (Fin m → ℝ))) (hπ σ).measurable.aemeasurable
      (mP.indicator (isOpen_oyJumpSimplex m s t).measurableSet).aestronglyMeasurable
    rw [(hπ σ).map_eq] at h
    exact h.symm
  have mB : MeasurableSet B := MeasurableSet.pi (Set.countable_univ) (fun _ _ ↦ measurableSet_Ioo)
  have hB : B.indicator P = P := by
    funext u
    by_cases hu : u ∈ B
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu]
      simp only [B,Set.mem_pi,Set.mem_univ,true_implies,not_forall] at hu
      obtain ⟨i,hi⟩ := hu
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  have hFact : (∫ u, P u) = (m.factorial:ℝ)*(∫ u in oyJumpSimplex m s t, P u) := by
    calc
      _ = ∫ u in B, P u := by rw [← integral_indicator mB,hB]
      _ = _ := by
        rw [← setIntegral_congr_set hCover,integral_iUnion hA hd hP.integrableOn]
        simp_rw [hInv]
        simp [tsum_fintype,Fintype.card_perm,nsmul_eq_mul]
  have hTot : (∫ u, P u) = (∫ q in Ioo s t, f q)^m := by
    change (∫ u : Fin m → ℝ, ∏ i, g (u i)) = _
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin m ↦ g)]
    simp only [g,integral_indicator measurableSet_Ioo,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hEq : (∫ u in oyJumpSimplex m s t, ∏ i, f (u i)) = ∫ u in oyJumpSimplex m s t, P u := by
    apply setIntegral_congr_fun (isOpen_oyJumpSimplex m s t).measurableSet
    intro u hu
    exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hu.2 i) _).symm
  rw [hEq,← hTot,hFact,mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- Whether two ordered paths occupy the same line at time q. Open line
intervals exclude jump times, which do not contribute to the overlap. -/
@[expose] def oyReplicaSameLine {k : ℕ} (u v : Fin (k+2) → ℝ) (q : ℝ) : Prop :=
  ∃ i : Fin (k+1), q ∈ Ioo (u i.castSucc) (u i.succ) ∩ Ioo (v i.castSucc) (v i.succ)

/-- The bounded real indicator of simultaneous occupation of a line. -/
@[expose] def oyReplicaOccupation {k : ℕ} (u v : Fin (k+2) → ℝ) (q : ℝ) : ℝ :=
  {q | oyReplicaSameLine u v q}.indicator (fun _ ↦ 1) q

theorem measurable_oyReplicaOccupation (k : ℕ) :
    Measurable (fun p : ((Fin (k+2) → ℝ) × (Fin (k+2) → ℝ)) × ℝ ↦
      oyReplicaOccupation p.1.1 p.1.2 p.2) := by
  let S (j : Fin (k+1)) :=
    {p : ((Fin (k+2) → ℝ) × (Fin (k+2) → ℝ)) × ℝ |
      p.2 ∈ Ioo (p.1.1 j.castSucc) (p.1.1 j.succ) ∩ Ioo (p.1.2 j.castSucc) (p.1.2 j.succ)}
  have hS (j : Fin (k+1)) : MeasurableSet (S j) :=
    ((measurableSet_lt ((measurable_pi_apply j.castSucc).comp measurable_fst.fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_pi_apply j.succ).comp measurable_fst.fst))).inter
      ((measurableSet_lt ((measurable_pi_apply j.castSucc).comp measurable_fst.snd) measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_pi_apply j.succ).comp measurable_fst.snd)))
  have he : (fun p : ((Fin (k+2) → ℝ) × (Fin (k+2) → ℝ)) × ℝ ↦
      oyReplicaOccupation p.1.1 p.1.2 p.2) = (⋃ j, S j).indicator (fun _ ↦ 1) := by
    funext p
    have h : p ∈ ⋃ j, S j ↔ oyReplicaSameLine p.1.1 p.1.2 p.2 := by
      simp only [Set.mem_iUnion,S,Set.mem_ofPred_eq,oyReplicaSameLine]
    by_cases hp : oyReplicaSameLine p.1.1 p.1.2 p.2
    · rw [oyReplicaOccupation,indicator_of_mem (show p.2 ∈ {q | oyReplicaSameLine p.1.1 p.1.2 q} from hp),
        indicator_of_mem (h.mpr hp)]
    · rw [oyReplicaOccupation,indicator_of_notMem (show p.2 ∉ {q | oyReplicaSameLine p.1.1 p.1.2 q} from hp),
        indicator_of_notMem (fun he ↦ hp (h.mp he))]
  rw [he]
  exact measurable_const.indicator (MeasurableSet.iUnion hS)

theorem oyReplicaOccupation_nonneg_le_one {k : ℕ} (u v : Fin (k+2) → ℝ) (q : ℝ) :
    0 ≤ oyReplicaOccupation u v q ∧ oyReplicaOccupation u v q ≤ 1 := by
  by_cases h : q ∈ {q | oyReplicaSameLine u v q}
  · rw [oyReplicaOccupation,indicator_of_mem h]
    norm_num
  · rw [oyReplicaOccupation,indicator_of_notMem h]
    norm_num

private theorem oyReplicaSameLine_index_unique {k : ℕ} {u v : Fin (k+2) → ℝ} (hu : Monotone u)
    {q : ℝ} {i j : Fin (k+1)}
    (hi : q ∈ Ioo (u i.castSucc) (u i.succ) ∩ Ioo (v i.castSucc) (v i.succ))
    (hj : q ∈ Ioo (u j.castSucc) (u j.succ) ∩ Ioo (v j.castSucc) (v j.succ)) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · have hle : i.succ ≤ j.castSucc := hlt
    exact (lt_asymm hi.1.2 ((hu hle).trans_lt hj.1.1)).elim
  · exact he
  · have hle : j.succ ≤ i.castSucc := hgt
    exact (lt_asymm hj.1.2 ((hu hle).trans_lt hi.1.1)).elim

/-- The replica occupation integrated in time is precisely the sum of
their overlap lengths on each shared line. -/
theorem integral_oyReplicaOccupation_eq_overlap {k : ℕ} {u v : Fin (k+2) → ℝ}
    (hu : Monotone u) :
    (∫ q, oyReplicaOccupation u v q) = oyReplicaOverlap u v := by
  let S (j : Fin (k+1)) := Ioo (u j.castSucc) (u j.succ) ∩ Ioo (v j.castSucc) (v j.succ)
  let f (j : Fin (k+1)) := (S j).indicator (fun _ ↦ (1:ℝ))
  have hEq (q : ℝ) : oyReplicaOccupation u v q = ∑ j, f j q := by
    by_cases h : oyReplicaSameLine u v q
    · obtain ⟨j,hj⟩ := h
      have he : oyReplicaOccupation u v q = 1 :=
        indicator_of_mem (show q ∈ {q | oyReplicaSameLine u v q} from ⟨j,hj⟩) _
      rw [he,Finset.sum_eq_single j,show f j q = 1 from indicator_of_mem hj _]
      · intro i _ hi
        exact indicator_of_notMem (fun h ↦ hi (oyReplicaSameLine_index_unique hu h hj)) _
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    · rw [show oyReplicaOccupation u v q = 0 from indicator_of_notMem h _]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ h ⟨j,hj⟩) _
  have hS (j : Fin (k+1)) : MeasurableSet (S j) := measurableSet_Ioo.inter measurableSet_Ioo
  have hf (j : Fin (k+1)) : Integrable (f j) := by
    refine (integrable_indicator_iff (hS j)).mpr ?_
    have : IsFiniteMeasure (volume.restrict (S j)) := by
      refine ⟨(Measure.restrict_apply_univ _).trans_lt ?_⟩
      apply (measure_mono Set.inter_subset_left).trans_lt
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact integrable_const 1
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun j _ ↦ hf j)]
  unfold oyReplicaOverlap
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [integral_indicator (hS j),integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  unfold S
  rw [Ioo_inter_Ioo,measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal',max_comm]
  rfl

@[expose] def oyLeftJumpCount {k : ℕ} (u : Fin k → ℝ) (q : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ u i < q)).card

theorem oyLeftJumpCount_of_line {k : ℕ} {s t q : ℝ} {u : Fin k → ℝ}
    (hst : s < t) (hu : u ∈ oyJumpSimplex k s t) {j : Fin (k+1)}
    (hq : q ∈ Ioo (oyPathTimes s t u j.castSucc) (oyPathTimes s t u j.succ)) :
    oyLeftJumpCount u q = j.val ∧ ∀ i, u i ≠ q := by
  let v := oyPathTimes s t u
  have hV : Monotone v := (oyPathTimes_strictMono_of_mem hst hu).monotone
  have he (i : Fin k) : v i.castSucc.succ = u i := by
    simp only [v,oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc]
  have hBefore (i : Fin k) (hi : i.val < j.val) : u i < q := by
    rw [← he i]
    exact (hV (show i.castSucc.succ ≤ j.castSucc from hi)).trans_lt hq.1
  have hAfter (i : Fin k) (hi : j.val ≤ i.val) : q < u i := by
    rw [← he i]
    exact hq.2.trans_le (hV (show j.succ ≤ i.castSucc.succ from Nat.succ_le_succ hi))
  refine ⟨?_,fun i ↦ ?_⟩
  · let e : Fin j.val ↪ Fin k := ⟨Fin.castLE (Nat.le_of_lt_succ j.isLt),fun _ _ h ↦
      Fin.ext (congrArg (fun i : Fin k ↦ i.val) h)⟩
    have hSet : (Finset.univ.filter (fun i ↦ u i < q)) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      constructor
      · intro h
        have hi : i.val < j.val := lt_of_not_ge (fun he ↦ (lt_asymm h (hAfter i he)).elim)
        exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
      · rintro ⟨l,rfl⟩
        exact hBefore _ l.isLt
    rw [oyLeftJumpCount,hSet,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  · rcases lt_or_ge i.val j.val with hi | hi
    · exact (hBefore i hi).ne
    · exact (hAfter i hi).ne'

theorem gapCount_eq_sub_oyLeftJumpCount {k : ℕ} (u : Fin k → ℝ) {q r : ℝ}
    (hqr : q ≤ r) (hNo : ∀ i, u i ≠ q) :
    (Finset.univ.filter (fun i ↦ u i ∈ Ioo q r)).card = oyLeftJumpCount u r-oyLeftJumpCount u q := by
  have hSub : (Finset.univ.filter (fun i ↦ u i < q)) ⊆ (Finset.univ.filter (fun i ↦ u i < r)) := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi.trans_le hqr
  unfold oyLeftJumpCount
  rw [← Finset.card_sdiff_of_subset hSub]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Set.mem_Ioo,not_lt]
  exact ⟨fun h ↦ ⟨h.2,h.1.le⟩,fun h ↦ ⟨lt_of_le_of_ne h.2 (hNo i).symm,h.1⟩⟩

private theorem oyLeftJumpCount_at_start {k : ℕ} {s t : ℝ} {u : Fin k → ℝ}
    (hu : u ∈ oyJumpSimplex k s t) : oyLeftJumpCount u s = 0 := by
  have he : (Finset.univ.filter (fun i ↦ u i < s)) = ∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact not_lt_of_ge (hu.2 i).1.le
  rw [oyLeftJumpCount,he,Finset.card_empty]

private theorem oyLeftJumpCount_at_end {k : ℕ} {s t : ℝ} {u : Fin k → ℝ}
    (hu : u ∈ oyJumpSimplex k s t) : oyLeftJumpCount u t = k := by
  have he : (Finset.univ.filter (fun i ↦ u i < t)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (hu.2 i).2
  rw [oyLeftJumpCount,he,Finset.card_univ,Fintype.card_fin]

/-- If the replicas occupy the same line at every interior cut, their
counts in every consecutive open gap agree. -/
theorem oyReplicaSameLine_at_every_cut_implies_gapAgreement {m k : ℕ} {s t : ℝ} (hst : s < t)
    {u v : Fin k → ℝ} {c : Fin m → ℝ} (hu : u ∈ oyJumpSimplex k s t) (hv : v ∈ oyJumpSimplex k s t)
    (hc : c ∈ oyJumpSimplex m s t)
    (hSame : ∀ i, oyReplicaSameLine (oyPathTimes s t u) (oyPathTimes s t v) (c i)) :
    (u,v) ∈ oyBridgeGapCountAgreement m k (oyPathTimes s t c) := by
  let τ := oyPathTimes s t c
  let P (q : ℝ) := oyLeftJumpCount u q = oyLeftJumpCount v q ∧ (∀ j, u j ≠ q) ∧ (∀ j, v j ≠ q)
  have hP0 : P s := ⟨(oyLeftJumpCount_at_start hu).trans (oyLeftJumpCount_at_start hv).symm,
    fun j ↦ (hu.2 j).1.ne',fun j ↦ (hv.2 j).1.ne'⟩
  have hPt : P t := ⟨(oyLeftJumpCount_at_end hu).trans (oyLeftJumpCount_at_end hv).symm,
    fun j ↦ (hu.2 j).2.ne,fun j ↦ (hv.2 j).2.ne⟩
  have hPi (i : Fin m) : P (c i) := by
    obtain ⟨j,hj,hj'⟩ := hSame i
    obtain ⟨h₁,h₂⟩ := oyLeftJumpCount_of_line hst hu hj
    obtain ⟨h₃,h₄⟩ := oyLeftJumpCount_of_line hst hv hj'
    exact ⟨h₁.trans h₃.symm,h₂,h₄⟩
  have hP (i : Fin (m+2)) : P (τ i) := by
    refine Fin.cases hP0 (fun j ↦ ?_) i
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have ht : τ (Fin.last m).succ = t := by simp [τ,oyPathTimes]
      rw [ht]
      exact hPt
    · have hi : τ i.castSucc.succ = c i := by simp only [τ,oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc]
      rw [hi]
      exact hPi i
  intro i
  have hlt : τ i.castSucc ≤ τ i.succ := (oyPathTimes_strictMono_of_mem hst hc).monotone i.castSucc_le_succ
  change _ = _
  rw [gapCount_eq_sub_oyLeftJumpCount u hlt (hP i.castSucc).2.1,
    gapCount_eq_sub_oyLeftJumpCount v hlt (hP i.castSucc).2.2,
    (hP i.castSucc).1,(hP i.succ).1]

end HalfSpaceKPZ.Polymer
