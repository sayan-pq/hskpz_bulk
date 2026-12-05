module

public import HalfSpaceKPZ.Polymer.AiryEntranceDirectionalGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Exact translation of the directional centering problem to the origin -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem sum_consecutive_clock_differences (k : ℕ) (u : Fin (k+2) → ℝ) :
    (∑ j : Fin (k+1), (u j.succ-u j.castSucc)) = u (Fin.last (k+1))-u 0 := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ j : Fin (k+1), u j.succ)+u 0 =
      (∑ j : Fin (k+1), u j.castSucc)+u (Fin.last (k+1)) := by
    calc
      _ = ∑ j : Fin (k+2), u j := (add_comm _ _).trans (Fin.sum_univ_succ u).symm
      _ = _ := Fin.sum_univ_castSucc u
  linarith only [h]

/-- The affine compensation adds the same endpoint increment to every
path with the same jump endpoints. -/
theorem lineEnsemblePathWeight_parabolic_translate (a : ℝ) (f : ℕ → C(ℝ,ℝ))
    (base k : ℕ) (u : Fin (k+2) → ℝ) :
    lineEnsemblePathWeight (parabolicAiryRankedPathTranslate a f) base k u =
      lineEnsemblePathWeight f base k (fun j ↦ a+u j)+2*a*(u (Fin.last (k+1))-u 0) := by
  rw [← sum_consecutive_clock_differences,Finset.mul_sum]
  simp only [lineEnsemblePathWeight,parabolicAiryRankedPathTranslate_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Translating a parabolic ensemble shifts the two endpoints. The added
affine function contributes the same endpoint increment to every path. -/
theorem lineEnsembleLastPassage_parabolic_translate (a : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage (parabolicAiryRankedPathTranslate a f) base k s t =
      lineEnsembleLastPassage f base k (a+s) (a+t)+2*a*(t-s) := by
  let g := parabolicAiryRankedPathTranslate a f
  obtain ⟨u,hu,hU,_⟩ := exists_lineEnsembleLastPassage_maximizer g base k hst
  have hu' : (fun j ↦ a+u j) ∈ lineEnsembleJumpTimes k (a+s) (a+t) :=
    ⟨fun _ _ hij ↦ by linarith only [hu.1 hij],
      congrArg (a+·) hu.2.1,congrArg (a+·) hu.2.2⟩
  have hLU := lineEnsemblePathWeight_le_lastPassage f base k hu'
  have hWU := lineEnsemblePathWeight_parabolic_translate a f base k u
  change lineEnsemblePathWeight g base k u = _ at hWU
  rw [hu.2.2,hu.2.1] at hWU
  obtain ⟨v,hv,hV,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k
    (show a+s ≤ a+t by linarith)
  let w (i : Fin (k+2)) := v i-a
  have hw : w ∈ lineEnsembleJumpTimes k s t := by
    refine ⟨fun i j hij ↦ by unfold w; linarith only [hv.1 hij],?_ ,?_⟩
    · unfold w
      rw [hv.2.1]
      ring
    · unfold w
      rw [hv.2.2]
      ring
  have hLW := lineEnsemblePathWeight_le_lastPassage g base k hw
  have hWW := lineEnsemblePathWeight_parabolic_translate a f base k w
  change lineEnsemblePathWeight g base k w = _ at hWW
  have he : (fun i ↦ a+w i) = v := funext fun i ↦ by unfold w; ring
  rw [he,hw.2.2,hw.2.1] at hWW
  exact le_antisymm (by linarith only [hU,hWU,hLU]) (by linarith only [hV,hWW,hLW])

/-- Recenter the origin height at length L by the candidate quadratic
center and its inverse-length correction. -/
@[expose] def airyRestoredOriginCost (f : ℕ → C(ℝ,ℝ)) (L : ℝ) (n : ℕ) : ℝ :=
  lineEnsembleLastPassage f 0 n (-L) 0-L^2+(n+1:ℕ)/L

/-- The positive length corresponding to the canonical directional source. -/
@[expose] def airyCanonicalStartLength (x : ℝ) (n : ℕ) : ℝ := -airySheetLastPassageStart x n

/-- The deterministic candidate centering of the directional restored height. -/
@[expose] def airyCanonicalDirectionalCenter (x : ℝ) (n : ℕ) : ℝ :=
  (airyCanonicalStartLength x n)^2-(n+1:ℕ)/airyCanonicalStartLength x n

private theorem airyCanonicalStartLength_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < airyCanonicalStartLength x n := by
  unfold airyCanonicalStartLength airySheetLastPassageStart
  exact neg_pos.mpr (neg_lt_zero.mpr (sqrt_pos.mpr (div_pos (by positivity) (by positivity))))

private theorem airyCanonicalStartLength_sq_mul {x : ℝ} (hx : 0 < x) (n : ℕ) :
    2*x*(airyCanonicalStartLength x n)^2 = (n+1:ℕ) := by
  unfold airyCanonicalStartLength airySheetLastPassageStart
  rw [neg_neg,sq_sqrt (div_nonneg (by positivity) (by positivity)),← mul_div_assoc,
    mul_comm (2*x),mul_div_cancel_right₀ _ (by positivity : 2*x ≠ 0)]

/-- After removing the deterministic slope, the height at an arbitrary
cut is the origin functional of the translated ensemble, up to an exact
nonpositive correction. -/
theorem airyEntranceRestoredHeight_center_eq_origin {x : ℝ} (hx : 0 < x) (a : ℝ) (n : ℕ)
    (hL : 0 < airyCanonicalStartLength x n+a) (f : ℕ → C(ℝ,ℝ)) :
    airyEntranceRestoredHeight f x a n-airyCanonicalDirectionalCenter x n-2*x*a =
      airyRestoredOriginCost (parabolicAiryRankedPathTranslate a f) (airyCanonicalStartLength x n+a) n
        -2*x*a^2/(airyCanonicalStartLength x n+a) := by
  let L := airyCanonicalStartLength x n
  have hL₀ : 0 < L := airyCanonicalStartLength_pos hx n
  have hSq : 2*x*L^2 = (n+1:ℕ) := airyCanonicalStartLength_sq_mul hx n
  have hShift := lineEnsembleLastPassage_parabolic_translate a f 0 n
    (s := -(L+a)) (t := 0) (by linarith)
  have hStart : a+-(L+a) = airySheetLastPassageStart x n := by
    unfold L airyCanonicalStartLength
    ring
  rw [hStart,add_zero] at hShift
  unfold airyEntranceRestoredHeight airyCanonicalDirectionalCenter airyRestoredOriginCost
  rw [hShift]
  change (lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) a+a^2) -
    (L^2-(n+1:ℕ)/L)-2*x*a =
      (lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) a+2*a*(0-(-(L+a))))-
        (L+a)^2+(n+1:ℕ)/(L+a)-2*x*a^2/(L+a)
  rw [← hSq]
  have hLa : L+a ≠ 0 := hL.ne'
  have haL : a+L ≠ 0 := by rwa [add_comm]
  field_simp [hL₀.ne',hLa,haL]
  ring

private theorem measurable_airyRestoredOriginCost (L : ℝ) (n : ℕ) :
    Measurable (fun f ↦ airyRestoredOriginCost f L n) := by
  let E (f : ℕ → C(ℝ,ℝ)) : (ℕ → C(ℝ,ℝ)) × ℝ × ℝ := (f,-L,0)
  have hE : Continuous E := continuous_id.prodMk continuous_const
  exact (((continuous_lineEnsembleLastPassage 0 n).comp hE).measurable.sub_const _).add_const _

/-- The exact origin identity also gives equality of the one-point
centered height laws, since the parabolic translation preserves the
complete Airy ensemble law. -/
theorem map_airyEntranceRestoredHeight_center_eq_origin {x : ℝ} (hx : 0 < x) (a : ℝ)
    (n : ℕ) (hL : 0 < airyCanonicalStartLength x n+a) :
    parabolicAiryRankedPathLaw.map
        (fun f ↦ airyEntranceRestoredHeight f x a n-airyCanonicalDirectionalCenter x n-2*x*a) =
      parabolicAiryRankedPathLaw.map (fun f ↦ airyRestoredOriginCost f (airyCanonicalStartLength x n+a) n
        -2*x*a^2/(airyCanonicalStartLength x n+a)) := by
  let F (f : ℕ → C(ℝ,ℝ)) := airyRestoredOriginCost f (airyCanonicalStartLength x n+a) n
    -2*x*a^2/(airyCanonicalStartLength x n+a)
  let T := parabolicAiryRankedPathTranslate a
  have mF : Measurable F := (measurable_airyRestoredOriginCost _ _).sub_const _
  have mT : Measurable T := (continuous_parabolicAiryRankedPathTranslate a).measurable
  have hE : (fun f ↦ airyEntranceRestoredHeight f x a n-airyCanonicalDirectionalCenter x n-2*x*a) =
      F ∘ T := funext (airyEntranceRestoredHeight_center_eq_origin hx a n hL)
  rw [hE,← Measure.map_map mF mT,map_parabolicAiryRankedPathLaw_translate]

end HalfSpaceKPZ.Polymer
