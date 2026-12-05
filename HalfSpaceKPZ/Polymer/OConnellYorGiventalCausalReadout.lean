module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceRates
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalGridStep
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A measurable upper-row readout from the two input pasts -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

/-- The entering path and the previously constructed positive-time row. -/
abbrev OYGiventalPastInputs (n : ℕ) := C(ℝ,ℝ) × (Fin (n+1) → C(Ioi (0:ℝ),ℝ))

private def causalPositiveTime (s : ℝ) : Ioi (0:ℝ) :=
  ⟨if 0 < s then s else 1,by
    change 0 < (if 0 < s then s else 1)
    split
    · assumption
    · exact zero_lt_one⟩

private theorem measurable_causalPositiveTime : Measurable causalPositiveTime := by
  exact (measurable_id.piecewise measurableSet_Ioi measurable_const).subtype_mk

private theorem causalPositiveTime_val (s : ℝ) (hs : 0 < s) : (causalPositiveTime s).val = s := ite_eq_left hs

private def causalLower (n : ℕ) (d : OYGiventalPastInputs n) (j : ℕ) (s : ℝ) : ℝ :=
  if h : j < n+1 then d.2 ⟨j,h⟩ (causalPositiveTime s) else 0

private theorem measurable_causalLower (n j : ℕ) :
    Measurable (fun p : OYGiventalPastInputs n × ℝ ↦ causalLower n p.1 j p.2) := by
  by_cases h : j < n+1
  · simp only [causalLower,dite_eq_left h]
    have m : Measurable (fun p : OYGiventalPastInputs n × ℝ ↦
        (p.1.2 ⟨j,h⟩,causalPositiveTime p.2)) :=
      ((measurable_pi_apply (⟨j,h⟩ : Fin (n+1))).comp measurable_fst.snd).prodMk
        (measurable_causalPositiveTime.comp measurable_snd)
    have c : Continuous (fun p : C(Ioi (0:ℝ),ℝ) × Ioi (0:ℝ) ↦ p.1 p.2) := continuous_eval
    exact c.measurable.comp m
  · simp only [causalLower,dite_eq_right h]
    exact measurable_const

private theorem measurable_causalFresh (n : ℕ) :
    Measurable (fun p : OYGiventalPastInputs n × ℝ ↦ p.1.1 p.2) := by
  have c : Continuous (fun p : C(ℝ,ℝ) × ℝ ↦ p.1 p.2) := continuous_eval
  exact c.measurable.comp (measurable_fst.fst.prodMk measurable_snd)

private theorem measurable_causalLIntegral {D : Type*} [MeasurableSpace D] {g : D × ℝ → ℝ≥0∞}
    (mg : Measurable g) : Measurable (fun p : D × ℝ ↦ ∫⁻ s in Ioc 0 p.2, g (p.1,s)) := by
  let S : Set ((D × ℝ) × ℝ) := {p | p.2 ∈ Ioc 0 p.1.2}
  have mS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have mF : Measurable (fun p : (D × ℝ) × ℝ ↦ g (p.1.1,p.2)) :=
    mg.comp (measurable_fst.fst.prodMk measurable_snd)
  have h (p : D × ℝ) : (∫⁻ s in Ioc 0 p.2, g (p.1,s)) =
      ∫⁻ s, (S.indicator (fun x : (D × ℝ) × ℝ ↦ g (x.1.1,x.2))) (p,s) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioc 0 p.2
    · rw [indicator_of_mem hs,indicator_of_mem (show (p,s) ∈ S from hs)]
    · rw [indicator_of_notMem hs,indicator_of_notMem (show (p,s) ∉ S from hs)]
  simp_rw [h]
  exact (mF.indicator mS).lintegral_prod_right'

/-- The kth insertion primitive constructed from the two observed
input paths. Extended integrals permit arbitrary measurable inputs. -/
def oyGiventalCausalPrimitive (n : ℕ) : ℕ → OYGiventalPastInputs n → ℝ → ℝ≥0∞
  | 0, d, t => ∫⁻ s in Ioc 0 t, ENNReal.ofReal (exp (causalLower n d 0 s-d.1 s))
  | j+1, d, t => ∫⁻ s in Ioc 0 t,
      ENNReal.ofReal (exp (causalLower n d (j+1) s-causalLower n d j s))*oyGiventalCausalPrimitive n j d s

/-- The causal primitive is a Borel function of both input paths and
its observation time. -/
theorem measurable_oyGiventalCausalPrimitive (n j : ℕ) :
    Measurable (fun p : OYGiventalPastInputs n × ℝ ↦ oyGiventalCausalPrimitive n j p.1 p.2) := by
  induction j with
  | zero =>
    simp only [oyGiventalCausalPrimitive]
    exact measurable_causalLIntegral ((((measurable_causalLower n 0).sub (measurable_causalFresh n)).exp).ennreal_ofReal)
  | succ j ih =>
    simp only [oyGiventalCausalPrimitive]
    exact measurable_causalLIntegral (((((measurable_causalLower n (j+1)).sub
      (measurable_causalLower n j)).exp).ennreal_ofReal).mul ih)

/-- Stop both input paths at the last time available to the observer. -/
@[expose] def oyGiventalStoppedInputs (n : ℕ) {a : ℝ} (ha : 0 < a) (f : ℕ → C(ℝ,ℝ)) :
    OYGiventalPastInputs n :=
  ((f 0).comp ⟨fun s ↦ min a s,continuous_const.min continuous_id⟩,
    fun j ↦ (oyRankedPath n 1 (fun k ↦ f (k+1)) j).comp ⟨fun s ↦
      ⟨min a s.val,lt_min ha s.property⟩,(continuous_const.min continuous_subtypeVal).subtype_mk _⟩)

private theorem causalLower_stopped (n : ℕ) {a : ℝ} (ha : 0 < a) (f : ℕ → C(ℝ,ℝ))
    (j : Fin (n+1)) {s : ℝ} (hs : s ∈ Ioc 0 a) :
    causalLower n (oyGiventalStoppedInputs n ha f) j.val s =
      oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j s := by
  simp only [causalLower,dite_eq_left j.isLt,oyGiventalStoppedInputs,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  change oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j (min a (causalPositiveTime s).val) = _
  rw [causalPositiveTime_val s hs.1,min_eq_right hs.2]

private theorem causalFresh_stopped (n : ℕ) {a : ℝ} (ha : 0 < a) (f : ℕ → C(ℝ,ℝ))
    {s : ℝ} (hs : s ≤ a) : (oyGiventalStoppedInputs n ha f).1 s = f 0 s := by
  change f 0 (min a s) = _
  rw [min_eq_right hs]

/-- For the actual stopped inputs the extended causal primitive is
exactly the finite, positive narrow-wedge insertion primitive. -/
theorem oyGiventalCausalPrimitive_eq_of_stopped (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    {a : ℝ} (ha : 0 < a) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Ioc 0 a) :
    oyGiventalCausalPrimitive n i.val (oyGiventalStoppedInputs n ha f) t =
      ENNReal.ofReal (oyRankedGiventalPrimitive n f i t) := by
  let d := oyGiventalStoppedInputs n ha f
  have h (j : ℕ) (hj : j < n+1) (t : ℝ) (ht : t ∈ Ioc 0 a) :
      oyGiventalCausalPrimitive n j d t = ENNReal.ofReal (oyRankedGiventalPrimitive n f ⟨j,hj⟩ t) := by
    induction j generalizing t with
    | zero =>
      rw [oyGiventalCausalPrimitive,oyRankedGiventalPrimitive_lintegral n f h₀ _ ht.1]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro s hs
      change ENNReal.ofReal (exp (causalLower n (oyGiventalStoppedInputs n ha f) 0 s-d.1 s)) = _
      have he := causalLower_stopped n ha f (0 : Fin (n+1)) ⟨hs.1,hs.2.trans ht.2⟩
      change causalLower n (oyGiventalStoppedInputs n ha f) 0 s = _ at he
      rw [he,
        causalFresh_stopped n ha f (hs.2.trans ht.2)]
      change _ = ENNReal.ofReal (_*1)
      rw [mul_one]
      rfl
    | succ j ih =>
      have hj' : j < n+1 := (Nat.lt_succ_self j).trans hj
      let i : Fin (n+1) := ⟨j+1,hj⟩
      let k : Fin (n+1) := ⟨j,hj'⟩
      rw [oyGiventalCausalPrimitive,oyRankedGiventalPrimitive_lintegral n f h₀ _ ht.1]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hs' : s ∈ Ioc 0 a := ⟨hs.1,hs.2.trans ht.2⟩
      change ENNReal.ofReal (exp (causalLower n (oyGiventalStoppedInputs n ha f) (j+1) s-
        causalLower n (oyGiventalStoppedInputs n ha f) j s))*oyGiventalCausalPrimitive n j d s = _
      have he₁ := causalLower_stopped n ha f i hs'
      have he₂ := causalLower_stopped n ha f k hs'
      change causalLower n (oyGiventalStoppedInputs n ha f) (j+1) s = _ at he₁
      change causalLower n (oyGiventalStoppedInputs n ha f) j s = _ at he₂
      rw [he₁,he₂,ih hj' s hs',← ENNReal.ofReal_mul (exp_pos _).le]
      rfl
  exact h i.val i.isLt t ht

/-- The upper row reconstructed from the stopped lower row and fresh
input by the two adjacent logarithmic corrections. -/
def oyGiventalCausalUpper (n : ℕ) (p : OYGiventalPastInputs n) (t : ℝ) (i : Fin (n+2)) : ℝ :=
  let y (j : Fin (n+1)) := causalLower n p j.val t
  let c (j : Fin (n+1)) := log (oyGiventalCausalPrimitive n j.val p t).toReal
  Fin.cons (α := fun _ ↦ ℝ) (p.1 t) y i +
    Fin.snoc (α := fun _ ↦ ℝ) c 0 i - Fin.cons (α := fun _ ↦ ℝ) 0 c i

theorem measurable_oyGiventalCausalUpper (n : ℕ) (t : ℝ) :
    Measurable (fun p : OYGiventalPastInputs n ↦ oyGiventalCausalUpper n p t) := by
  have mC (j : Fin (n+1)) : Measurable (fun p : OYGiventalPastInputs n ↦
      log (oyGiventalCausalPrimitive n j.val p t).toReal) :=
    measurable_log.comp (((measurable_oyGiventalCausalPrimitive n j.val).comp measurable_prodMk_right).ennreal_toReal)
  apply Measurable.of_eval
  intro i
  unfold oyGiventalCausalUpper
  apply Measurable.sub (Measurable.add ?_ ?_) ?_
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (ContinuousMap.measurable_eval t).comp measurable_fst
    · exact (measurable_causalLower n j.val).comp measurable_prodMk_right
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using (measurable_const (a := (0:ℝ)))
    · simpa only [Fin.snoc_castSucc] using mC j
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact mC j

/-- Negative times and later values of the fresh input do not enter a
positive-time upper-row observation. -/
theorem oyGiventalCausalUpper_eq_of_input_congr (n : ℕ) {p q : OYGiventalPastInputs n}
    {a t : ℝ} (ht : t ∈ Icc 0 a) (hY : p.2 = q.2) (hw : Set.EqOn p.1 q.1 (Icc 0 a)) :
    oyGiventalCausalUpper n p t = oyGiventalCausalUpper n q t := by
  have hL (j : ℕ) (s : ℝ) : causalLower n p j s = causalLower n q j s := by
    simp only [causalLower,hY]
  have hC (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 a) :
      oyGiventalCausalPrimitive n j p s = oyGiventalCausalPrimitive n j q s := by
    induction j generalizing s with
    | zero =>
      rw [oyGiventalCausalPrimitive,oyGiventalCausalPrimitive]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      change ENNReal.ofReal (exp (causalLower n p 0 z-p.1 z)) =
        ENNReal.ofReal (exp (causalLower n q 0 z-q.1 z))
      rw [hL,hw ⟨hz.1.le,hz.2.trans hs.2⟩]
    | succ j ih =>
      rw [oyGiventalCausalPrimitive,oyGiventalCausalPrimitive]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      change ENNReal.ofReal (exp (causalLower n p (j+1) z-causalLower n p j z))*oyGiventalCausalPrimitive n j p z =
        ENNReal.ofReal (exp (causalLower n q (j+1) z-causalLower n q j z))*oyGiventalCausalPrimitive n j q z
      rw [hL,hL,ih z ⟨hz.1.le,hz.2.trans hs.2⟩]
  funext i
  unfold oyGiventalCausalUpper
  simp_rw [hL,hw ht,hC _ t ht]

/-- The actual upper observation is a measurable function of the two
input histories stopped at any later time. -/
theorem oyRankedLogPartition_eq_causalUpper (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Ioc 0 a) (i : Fin (n+2)) :
    oyRankedLogPartition (n+1) 1 f i t = oyGiventalCausalUpper n (oyGiventalStoppedInputs n ha f) t i := by
  have hY (j : Fin (n+1)) := causalLower_stopped n ha f j ht
  have hw := causalFresh_stopped n ha f ht.2
  have hc (j : Fin (n+1)) : log (oyGiventalCausalPrimitive n j.val (oyGiventalStoppedInputs n ha f) t).toReal =
      log (oyRankedGiventalPrimitive n f j t) := by
    rw [oyGiventalCausalPrimitive_eq_of_stopped n f h₀ ha j ht,
      ENNReal.toReal_ofReal (oyRankedGiventalPrimitive_pos n f h₀ j ht.1).le]
  unfold oyGiventalCausalUpper
  simp_rw [hY,hw,hc]
  exact oyRankedLogPartition_eq_giventalInsertion n f h₀ ht.1 i

end HalfSpaceKPZ.Polymer
