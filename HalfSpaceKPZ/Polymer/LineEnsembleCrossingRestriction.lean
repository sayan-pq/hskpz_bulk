module

public import HalfSpaceKPZ.Polymer.AiryEntranceMelonComparison
public import HalfSpaceKPZ.Polymer.LineEnsembleCrossingMaximizer
public import HalfSpaceKPZ.Polymer.LineEnsembleInfiniteGeodesic
import Mathlib.Algebra.BigOperators.Fin

/-! # Reading the maximizing cut from a geodesic's jump clock -/

noncomputable section
public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The chronological prefix and suffix of a maximizing clock solve the
two problems at its actual crossing time. -/
theorem lineEnsembleLastPassage_eq_lineCut_of_maximizingClock
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s y : ℝ} (hsy : s ≤ y)
    {p : Fin (k+1+l+2) → ℝ} (hp : p ∈ lineEnsembleGeodesicSet f base (k+1+l) s y) :
    let u := p ⟨l+1,by omega⟩
    u ∈ Icc s y ∧ lineEnsembleLastPassage f base (k+1+l) s y =
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u y := by
  intro u
  let v (i : Fin (l+2)) := p ⟨i.val,by omega⟩
  let w (j : Fin (k+2)) := p ⟨l+1+j.val,by omega⟩
  obtain ⟨hp,hpMax⟩ := hp
  have hv : v ∈ lineEnsembleJumpTimes l s u :=
    ⟨fun _ _ hij ↦ hp.1 hij,hp.2.1,rfl⟩
  have hw : w ∈ lineEnsembleJumpTimes k u y := by
    refine ⟨fun _ _ hij ↦ hp.1 (by change l+1+_ ≤ l+1+_; omega),?_,?_⟩
    · have he : (⟨l+1+(0:Fin (k+2)).val,by omega⟩ : Fin (k+1+l+2)) = ⟨l+1,by omega⟩ :=
        Fin.ext (by simp)
      exact congrArg p he
    · have he : (⟨l+1+(Fin.last (k+1)).val,by simp; omega⟩ : Fin (k+1+l+2)) = Fin.last (k+1+l+1) :=
        Fin.ext (by simp; omega)
      exact (congrArg p he).trans hp.2.2
  have hu : u ∈ Icc s y := ⟨hp.2.1 ▸ hp.1 (Fin.zero_le _),hp.2.2 ▸ hp.1 (Fin.le_last _)⟩
  refine ⟨hu,le_antisymm ?_ ((lineEnsembleLastPassage_lineCut f base k l hsy).2 u hu)⟩
  rw [hpMax]
  have hWeight : lineEnsemblePathWeight f base (k+1+l) p =
      lineEnsemblePathWeight f (base+k+1) l v + lineEnsemblePathWeight f base k w := by
    unfold lineEnsemblePathWeight
    let e : Fin (l+1) ⊕ Fin (k+1) ≃ Fin (k+1+l+1) := finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have he : (e (.inl j)).val = j.val := rfl
      have hIndex : base+(k+1+l-(e (.inl j)).val) = base+k+1+(l-j.val) := by rw [he]; omega
      rw [hIndex]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      have he : (e (.inr j)).val = (l+1)+j.val := rfl
      have hIndex : base+(k+1+l-(e (.inr j)).val) = base+(k-j.val) := by rw [he]; omega
      rw [hIndex]
      have h₁ : (e (.inr j)).succ = ⟨l+1+j.succ.val,by have := j.isLt; simp; omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ,he]; omega)
      have h₂ : (e (.inr j)).castSucc = ⟨l+1+j.castSucc.val,by have := j.isLt; simp; omega⟩ :=
        Fin.ext (by simp only [Fin.val_castSucc,he])
      rw [h₁,h₂]
  rw [hWeight]
  exact add_le_add (lineEnsemblePathWeight_le_lastPassage f _ _ hv)
    (lineEnsemblePathWeight_le_lastPassage f _ _ hw)

/-- The maximizing cut event exactly records an early rank `k` entrance
among the eligible optimizing clocks. -/
theorem lineEnsembleHasMaximizingCrossingBy_iff_reverseClock
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s c y : ℝ} (hcy : c ≤ y) (hsy : s ≤ y) :
    f ∈ lineEnsembleHasMaximizingCrossingBy base k l s c y ↔
      ∃ p ∈ lineEnsembleGeodesicSet f base (k+1+l) s y,
        lineEnsembleReverseJumpTimes (k+1+l) p (k+1) ≤ c := by
  have hClock (p : Fin (k+1+l+2) → ℝ) :
      lineEnsembleReverseJumpTimes (k+1+l) p (k+1) = p ⟨l+1,by omega⟩ := by
    unfold lineEnsembleReverseJumpTimes
    exact congrArg p (Fin.ext (by simp; omega))
  constructor
  · rintro ⟨u,hu,hU⟩
    obtain ⟨p,hp,hAt,hQ⟩ := exists_lineEnsembleLastPassage_maximizer_of_lineCut f base k l
      ⟨hu.1,hu.2.trans hcy⟩ hU
    refine ⟨p,⟨hp,hQ⟩,?_⟩
    rw [hClock,hAt]
    exact hu.2
  · rintro ⟨p,hp,hB⟩
    obtain ⟨hu,hU⟩ := lineEnsembleLastPassage_eq_lineCut_of_maximizingClock f base k l hsy hp
    rw [hClock] at hB
    exact ⟨_,⟨hu.1,hB⟩,hU⟩

/-- The one-sided tail of the rightmost optimizing jump clock bounds the
failure probability of finding any early maximizing crossing. -/
theorem measure_lineEnsembleHasMaximizingCrossingBy_compl_le_rightmost
    (μ : Measure (ℕ → C(ℝ,ℝ))) (base k l : ℕ) {s c y : ℝ} (hcy : c ≤ y) (hsy : s ≤ y) :
    μ (lineEnsembleHasMaximizingCrossingBy base k l s c y)ᶜ ≤
      μ {f | c < lineEnsembleReverseJumpTimes (k+1+l)
        (rightmostLineEnsembleGeodesic f base (k+1+l) hsy) (k+1)} := by
  apply measure_mono
  intro f hf
  change c < lineEnsembleReverseJumpTimes (k+1+l)
      (rightmostLineEnsembleGeodesic f base (k+1+l) hsy) (k+1)
  by_contra! h
  exact hf ((lineEnsembleHasMaximizingCrossingBy_iff_reverseClock f base k l hcy hsy).mpr
    ⟨_,(isGreatest_rightmostLineEnsembleGeodesic f base (k+1+l) hsy).1,h⟩)

end HalfSpaceKPZ.Polymer
