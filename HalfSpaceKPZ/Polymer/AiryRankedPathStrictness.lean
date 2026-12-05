module

public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Polymer.AiryRankedPathHolder
public import HalfSpaceKPZ.Polymer.AiryTimeCollisionCover
public import HalfSpaceKPZ.Polymer.AiryTwoParticleProbability
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Strict ordering of the continuous Airy paths from gap repulsion -/

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem exists_airyRankedPathLaw_short_window (L : ℝ) (i j : ℕ) (hij : i ≠ j) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (t a b : ℝ), L ≤ a → a < b → b-a ≤ δ →
      airyRankedContinuousPathLaw.real {f | f i t ∈ Ioo a b ∧ f j t ∈ Ioo a b} ≤ C*(b-a)^4 := by
  obtain ⟨C,δ,hC,hδ,hBound⟩ := exists_airyRankedFiniteLaw_two_in_short_interval_le L
  refine ⟨C,δ,hC,hδ,fun t a b ha hab hd ↦ ?_⟩
  let r (u : Fin 2) := if u=0 then i else j
  let s : Fin 2 → Fin (0+1) := fun _ ↦ 0
  let T : Fin (0+1) → ℝ := fun _ ↦ t
  have hT : StrictMono T := by
    intro x y h
    exfalso
    have hx := x.isLt
    have hy := y.isLt
    change x.val < y.val at h
    omega
  let F (p : ℕ × ℝ → ℝ) (u : Fin 2) := p (r u,t)
  let G (f : ℕ → C(ℝ,ℝ)) (u : Fin 2) := f (r u) t
  have mF : Measurable F := Measurable.of_eval fun u ↦ measurable_pi_apply (r u,t)
  have hMap : airyRankedContinuousPathLaw.map G = (airyRankedFiniteLaw T hT s r).toMeasure := by
    change airyRankedContinuousPathLaw.map (F ∘ airyRankedPathEvaluation) = _
    rw [← Measure.map_map mF measurable_airyRankedPathEvaluation,airyRankedContinuousPathLaw_map_eval]
    exact airyRankedProcessLaw_map_eval T hT s r
  let A : Set (Fin 2 → ℝ) := {x | ∀ u, x u ∈ Ioo a b}
  have mA : MeasurableSet A := by
    rw [show A = ⋂ u : Fin 2, (fun p : Fin 2 → ℝ ↦ p u) ⁻¹' Ioo a b by ext p; simp [A]]
    exact MeasurableSet.iInter fun u ↦ measurableSet_Ioo.preimage (measurable_pi_apply u)
  have mG : Measurable G := mF.comp measurable_airyRankedPathEvaluation
  have hEq : G ⁻¹' A = {f | f i t ∈ Ioo a b ∧ f j t ∈ Ioo a b} := by
    ext f
    constructor
    · intro hf
      exact ⟨by simpa [G,r] using hf 0,by simpa [G,r] using hf 1⟩
    · intro hf u
      fin_cases u
      · simpa [G,r] using hf.1
      · simpa [G,r] using hf.2
  rw [← hEq,← map_measureReal_apply mG mA,hMap]
  exact hBound T hT 0 r (by simpa [r] using hij) a b ha hab.le hd

private theorem measurableSet_rank_collision (i j : ℕ) (a : ℝ) :
    MeasurableSet {f : ℕ → C(ℝ,ℝ) | ∃ t ∈ Icc a (a+1), f i t = f j t} := by
  let h (f : ℕ → C(ℝ,ℝ)) (t : ℝ) := |f i t - f j t|
  let K := Icc a (a+1)
  have hK : IsCompact K := isCompact_Icc
  have hKN : K.Nonempty := ⟨a,le_rfl,by linarith⟩
  have hC : Continuous (Function.uncurry h) :=
    ((((continuous_apply i).comp continuous_fst).eval continuous_snd).sub
      (((continuous_apply j).comp continuous_fst).eval continuous_snd)).abs
  have hMin : Continuous (fun f ↦ sInf (h f '' K)) := hK.continuous_sInf hC
  have hE : {f : ℕ → C(ℝ,ℝ) | ∃ t ∈ K, f i t = f j t} = {f | sInf (h f '' K) = 0} := by
    ext f
    have hf : Continuous (h f) := hC.comp (continuous_const.prodMk continuous_id)
    obtain ⟨u,hu,hU,hMinU⟩ := hK.exists_sInf_image_eq_and_le hKN hf.continuousOn
    constructor
    · rintro ⟨t,ht,heq⟩
      change sInf (h f '' K) = 0
      rw [hU]
      exact le_antisymm ((hMinU t ht).trans_eq (by simp [h,heq])) (abs_nonneg _)
    · intro he
      refine ⟨u,hu,sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
      exact hU.symm.trans he
  rw [show {f : ℕ → C(ℝ,ℝ) | ∃ t ∈ Icc a (a+1), f i t = f j t} = _ from hE]
  exact (isClosed_eq hMin continuous_const).measurableSet

/-- Uniform cubic repulsion and any almost-sure compact Hölder exponent
above one third make the parabolic ranked Airy law strictly ordered. -/
theorem ae_parabolicAiryRankedPathLaw_strict_order_of_holder {α : ℝ} (hα : 1/3 < α)
    (hHolder : ∀ (i : ℕ) (a : ℝ), ∀ᵐ f ∂airyRankedContinuousPathLaw, ∃ K : ℝ, 0 ≤ K ∧
      ∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1), |f i s-f i t| ≤ K*Real.rpow |s-t| α) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ t : ℝ, StrictAnti (fun i ↦ f i t) := by
  have hNe (i j : ℕ) (hij : i < j) (a : ℝ) :
      ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ t ∈ Icc a (a+1), f i t ≠ f j t := by
    have hRange : ∀ᵐ f ∂airyRankedContinuousPathLaw, ∃ M : ℕ, ∀ t ∈ Icc a (a+1),
        f i t ∈ Icc (-(M:ℝ)) M ∧ f j t ∈ Icc (-(M:ℝ)) M := by
      apply ae_of_all
      intro f
      obtain ⟨Bi,hBi⟩ := (isCompact_Icc.image ((f i).continuous.abs)).bddAbove
      obtain ⟨Bj,hBj⟩ := (isCompact_Icc.image ((f j).continuous.abs)).bddAbove
      obtain ⟨M,hM⟩ := exists_nat_ge (max Bi Bj)
      refine ⟨M,fun t ht ↦ ⟨abs_le.mp ?_,abs_le.mp ?_⟩⟩
      · exact (hBi (mem_image_of_mem _ ht)).trans ((le_max_left _ _).trans hM)
      · exact (hBj (mem_image_of_mem _ ht)).trans ((le_max_right _ _).trans hM)
    have hNo := ae_ne_on_unitInterval_of_holder_repulsion airyRankedContinuousPathLaw
      (fun f t ↦ f i t) (fun f t ↦ f j t) a hα hRange ?_ ?_
    · let E := {f : ℕ → C(ℝ,ℝ) | ∃ t ∈ Icc a (a+1), f i t = f j t}
      have hNull : airyRankedContinuousPathLaw E = 0 := by
        simpa only [ae_iff,E,not_forall,not_not,exists_prop] using hNo
      have hMap : parabolicAiryRankedPathLaw E = 0 := by
        rw [parabolicAiryRankedPathLaw_eq_map,Measure.map_apply measurable_parabolicAiryRankedPathShift
          (measurableSet_rank_collision i j a)]
        have hE : parabolicAiryRankedPathShift ⁻¹' E = E := by
          ext f
          change (∃ t ∈ Icc a (a+1), parabolicAiryRankedPathShift f i t = parabolicAiryRankedPathShift f j t) ↔
            ∃ t ∈ Icc a (a+1), f i t = f j t
          simp only [parabolicAiryRankedPathShift_apply,sub_left_inj]
        rw [hE,hNull]
      simpa only [ae_iff,E,not_forall,not_not,exists_prop] using hMap
    · filter_upwards [hHolder i a,hHolder j a] with f hᵢ hⱼ
      obtain ⟨Kᵢ,_,hᵢ⟩ := hᵢ
      obtain ⟨Kⱼ,_,hⱼ⟩ := hⱼ
      obtain ⟨K,hK⟩ := exists_nat_ge (max Kᵢ Kⱼ)
      refine ⟨K,fun s hs t ht ↦ ⟨(hᵢ s hs t ht).trans ?_,(hⱼ s hs t ht).trans ?_⟩⟩
      · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK) (rpow_nonneg (abs_nonneg _) _)
      · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK) (rpow_nonneg (abs_nonneg _) _)
    · intro M
      obtain ⟨C,δ,hC,hδ,hWin⟩ := exists_airyRankedPathLaw_short_window (-(M:ℝ)-1) i j hij.ne
      have hM : 0 ≤ (M:ℝ)-(-(M:ℝ)) := sub_nonneg.mpr (neg_le_self (Nat.cast_nonneg M))
      refine ⟨81*C*((M:ℝ)-(-(M:ℝ))+1),min 1 δ,by positivity,lt_min one_pos hδ,?_⟩
      intro t _ r hr hrδ
      exact real_measure_close_pair_le_of_short_window airyRankedContinuousPathLaw
        (fun f ↦ f i t) (fun f ↦ f j t) (neg_le_self (Nat.cast_nonneg M)) hC (hWin t) hr
        (hrδ.trans (min_le_left _ _)) (hrδ.trans (min_le_right _ _))
  have hAll (i j : ℕ) (z : ℤ) : ∀ᵐ f ∂parabolicAiryRankedPathLaw,
      i < j → ∀ t ∈ Icc (z:ℝ) ((z:ℝ)+1), f i t ≠ f j t := by
    by_cases hij : i < j
    · exact (hNe i j hij z).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ hf ↦ (hij hf).elim
  filter_upwards [ae_parabolicAiryRankedPathLaw_rank_order,
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦ ae_all_iff.mpr (hAll i j)))] with f hO hAll'
  intro t i j hij
  exact lt_of_le_of_ne (hO t hij.le) (hAll' i j ⌊t⌋ hij t ⟨Int.floor_le t,(Int.lt_floor_add_one t).le⟩).symm

/-- The continuous parabolic Airy ensemble is strictly ordered at every
real time on a single event of probability one. -/
theorem ae_parabolicAiryRankedPathLaw_strict_order :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ t : ℝ, StrictAnti (fun i ↦ f i t) :=
  ae_parabolicAiryRankedPathLaw_strict_order_of_holder (show (1/3:ℝ) < 17/48 by norm_num)
    ae_airyRankedContinuousPathLaw_holder_unitInterval

end HalfSpaceKPZ.Polymer
