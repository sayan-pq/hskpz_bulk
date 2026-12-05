module

public import HalfSpaceKPZ.Polymer.RankThreeDysonIndependentBlocks

/-! # Exact backward tests for prefix observations of the chronological words -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal

namespace HalfSpaceKPZ.Polymer

/-- Observation times including the initial time. -/
@[expose] def rankThreeGridTimes
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ)) (s : ℝ≥0) :
    Fin (grid.length+1) → ℝ≥0 :=
  Fin.cons s (fun i ↦ (grid.get i).1)

private theorem rankThreeGridTimes_cons_tail
    (p : ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ)
    (r : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ)) (s : ℝ≥0) :
    Fin.tail (rankThreeGridTimes (p::r) s) = rankThreeGridTimes r p.1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private theorem rankThreeGridTimes_strictMono
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : grid.Pairwise (fun a b ↦ a.1<b.1)) (s : ℝ≥0) (hs : ∀ p ∈ grid, s<p.1) :
    StrictMono (rankThreeGridTimes grid s) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i,hi⟩
  · subst i
    obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hij)
    exact hs _ (List.get_mem _ _)
  · subst hi
    obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
    have hij' : i<j := Fin.succ_lt_succ_iff.mp hij
    have h := List.pairwise_iff_get.mp hG i j hij'
    exact h

private theorem monotone_poissonDriverVertex (N : ℕ) : Monotone (poissonDriverVertex N) := by
  intro s t h
  exact Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) (Nat.cast_nonneg N)))

private theorem rankThreeGridBlockLengths_eq (N : ℕ)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ)) (s : ℝ≥0) (i : Fin grid.length) :
    rankThreeGridBlockLengths N grid s i =
      poissonDriverVertex N (rankThreeGridTimes grid s i.succ)-
        poissonDriverVertex N (rankThreeGridTimes grid s i.castSucc) := by
  induction grid generalizing s with
  | nil => exact Fin.elim0 i
  | cons p r ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · have h₀ := congrFun (rankThreeGridTimes_cons_tail p r s) j.castSucc
      have h₁ := congrFun (rankThreeGridTimes_cons_tail p r s) j.succ
      rw [Fin.tail] at h₀ h₁
      change rankThreeGridBlockLengths N r p.1 j =
        poissonDriverVertex N (rankThreeGridTimes (p::r) s j.succ.succ)-
          poissonDriverVertex N (rankThreeGridTimes (p::r) s j.castSucc.succ)
      rw [h₀,h₁,ih]

/-- Evaluate the actual global chronological prefix at each test time. -/
@[expose] def rankThreeChronologicalGridValue (N : ℕ) (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (q : RankThreeIntegralArray) (ω : ℕ → RankThreeWord) :
    List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ) → ℝ≥0 → ℝ
  | [],s => F (rankThreeAffineHidden (rankThreeMesh N) (-((N:ℝ)*(s:ℝ))*rankThreeMesh N)
      (rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N s))))
  | (t,G)::rest,_ => G (rankThreeCenteredParticleReadout N (t:ℝ)
      (rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N t))))*
    rankThreeChronologicalGridValue N F q ω rest t

private theorem rankThreeInsertWord_append_chronological (q : RankThreeIntegralArray) (u v : List (Fin 3)) :
    rankThreeInsertWord q (u++v)=rankThreeInsertWord (rankThreeInsertWord q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons i r ih => simp only [List.cons_append,rankThreeInsertWord,ih]

private theorem rankThreeGridWordProduct_blocks (N : ℕ) (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (q : RankThreeIntegralArray) (ω : ℕ → RankThreeWord)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hG : grid.Pairwise (fun a b ↦ a.1<b.1)) (s : ℝ≥0) (hs : ∀ p ∈ grid, s<p.1) :
    rankThreeGridWordProduct N F grid s
      (rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N s)))
      (fun i ↦ rankThreePoissonBlockWord (poissonDriverVertex N (rankThreeGridTimes grid s i.castSucc))
        (rankThreeGridBlockLengths N grid s i) ω) =
      rankThreeChronologicalGridValue N F q ω grid s := by
  induction grid generalizing s with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨t,G⟩ := p
    have hst := hs (t,G) List.mem_cons_self
    let k := poissonDriverVertex N s
    let n := poissonDriverVertex N t-k
    have hkn : k+n = poissonDriverVertex N t :=
      Nat.add_sub_of_le (monotone_poissonDriverVertex N hst.le)
    have hLetters := rankThreeChronologicalLetters_add ω k n
    rw [hkn] at hLetters
    have hHead : rankThreeInsertWord (rankThreeInsertWord q (rankThreeChronologicalLetters ω k))
          (List.ofFn (rankThreePoissonBlockWord k n ω).letters) =
        rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N t)) := by
      rw [hLetters,rankThreeInsertWord_append_chronological]
    have hTail : Fin.tail (fun i : Fin (((t,G)::r).length) ↦
        rankThreePoissonBlockWord (poissonDriverVertex N (rankThreeGridTimes ((t,G)::r) s i.castSucc))
          (rankThreeGridBlockLengths N ((t,G)::r) s i) ω) =
        fun i : Fin r.length ↦ rankThreePoissonBlockWord
          (poissonDriverVertex N (rankThreeGridTimes r t i.castSucc)) (rankThreeGridBlockLengths N r t i) ω := by
      funext i
      have h := congrFun (rankThreeGridTimes_cons_tail (t,G) r s) i.castSucc
      rw [Fin.tail] at h
      simp only [Fin.tail,rankThreeGridBlockLengths,Fin.cons_succ]
      rw [show i.succ.castSucc=i.castSucc.succ from rfl,h]
    have hGR := List.pairwise_cons.mp hG
    let W (i : Fin (((t,G)::r).length)) :=
      rankThreePoissonBlockWord (poissonDriverVertex N (rankThreeGridTimes ((t,G)::r) s i.castSucc))
        (rankThreeGridBlockLengths N ((t,G)::r) s i) ω
    let z := rankThreeInsertWord (rankThreeInsertWord q (rankThreeChronologicalLetters ω k))
      (List.ofFn (rankThreePoissonBlockWord k n ω).letters)
    change rankThreeGridWordProduct N F ((t,G)::r) s _ W = _
    rw [rankThreeGridWordProduct,ite_eq_left hst,rankThreeChronologicalGridValue]
    change G (rankThreeCenteredParticleReadout N (t:ℝ) z)*rankThreeGridWordProduct N F r t z (Fin.tail W) = _
    rw [show z=rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N t)) from hHead]
    rw [show Fin.tail W = _ from hTail,ih hGR.2 t hGR.1]

/-- The exact expectation of tests at the chronological floor prefixes
equals independent backward word insertion, including the terminal mark. -/
theorem integral_rankThreeChronologicalGridValue (N : ℕ) (F : BoundedContinuousFunction RankThreeHidden ℝ)
    (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (q : RankThreeIntegralArray)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hGrid : grid.Pairwise (fun a b ↦ a.1<b.1)) (hs : ∀ p ∈ grid, 0<p.1)
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) :
    (∫ ω, rankThreeChronologicalGridValue N F q ω grid 0
      ∂(rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord))) =
      rankThreePoissonGridWordTest N F grid 0 q := by
  let k := poissonDriverVertex N ∘ rankThreeGridTimes grid 0
  have hk : Monotone k := (monotone_poissonDriverVertex N).comp
    (rankThreeGridTimes_strictMono grid hGrid 0 hs).monotone
  have hLaw := hasLaw_rankThreePoissonBlockWords k hk
  have hBin (i : Fin grid.length) : k i.succ-k i.castSucc = rankThreeGridBlockLengths N grid 0 i :=
    (rankThreeGridBlockLengths_eq N grid 0 i).symm
  simp only [hBin] at hLaw
  have hM : Measurable (rankThreeGridWordProduct N F grid 0 q) := Measurable.of_discrete
  rw [rankThreePoissonGridWordTest_eq_integral N F hF grid hG]
  rw [← hLaw.map_eq,integral_map hLaw.aemeasurable hM.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun ω ↦ by
    have h := (rankThreeGridWordProduct_blocks N F q ω grid hGrid 0 hs).symm
    have hz : poissonDriverVertex N 0=0 := by simp [poissonDriverVertex]
    have hp : rankThreeInsertWord q (rankThreeChronologicalLetters ω (poissonDriverVertex N 0))=q := by
      rw [hz,rankThreeChronologicalLetters,rankThreeInsertWord]
    rw [hp] at h
    simpa only [k,Function.comp_apply,hBin] using h

end HalfSpaceKPZ.Polymer
