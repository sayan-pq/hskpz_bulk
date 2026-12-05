module

public import HalfSpaceKPZ.Polymer.TropicalDysonChronologicalGrid

/-! # The terminal hidden law through an arbitrary observation grid -/

noncomputable section
public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

private theorem mul_unit {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

/-- Retain a terminal test on every hidden coordinate in the same
backward recursion as the visible Dyson observations. -/
@[expose] def markedWordGridBackward {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ) :
    WordGrid n → IntegralTropicalTriangle (n+1) → ℝ
  | [],q => F q
  | (k,G)::rest,q => poissonWordStep (((n+1:ℕ):ℝ≥0)*(k:ℝ≥0))
      (fun p ↦ G (dysonUpperLevels p)*markedWordGridBackward F rest p) q

theorem markedWordGridBackward_unit {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ q, F q ∈ Icc (0:ℝ) 1) (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (q : IntegralTropicalTriangle (n+1)) :
    markedWordGridBackward F grid q ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing q with
  | nil => exact hF q
  | cons p rest ih =>
    apply poissonWordStep_unit (Nat.succ_pos n)
    exact fun u ↦ mul_unit (hG p List.mem_cons_self _) (ih
      (fun v hv ↦ hG v (List.mem_cons_of_mem _ hv)) u)

/-- The expected marked observation depends on a terminal test only through
its means on the particle fibers. -/
theorem dysonFiberMean_markedWordGridBackward_congr {n : ℕ}
    (F H : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ q, F q ∈ Icc (0:ℝ) 1) (hH : ∀ q, H q ∈ Icc (0:ℝ) 1)
    (hFH : ∀ a, dysonFiberMean a F = dysonFiberMean a H)
    (grid : WordGrid n) (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1)
    (a : OYParticleConfiguration (n+1)) :
    dysonFiberMean a (markedWordGridBackward F grid) =
      dysonFiberMean a (markedWordGridBackward H grid) := by
  induction grid generalizing a with
  | nil => exact hFH a
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    have hRest : ∀ p ∈ rest, ∀ a, p.2 a ∈ Icc (0:ℝ) 1 :=
      fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    have hUnit (J : IntegralTropicalTriangle (n+1) → ℝ) (hJ : ∀ q, J q ∈ Icc (0:ℝ) 1)
        (q : IntegralTropicalTriangle (n+1)) :
        G (dysonUpperLevels q)*markedWordGridBackward J rest q ∈ Icc (0:ℝ) 1 :=
      mul_unit (hG _ List.mem_cons_self _) (markedWordGridBackward_unit J hJ rest hRest q)
    simp only [markedWordGridBackward]
    rw [dysonFiberMean_poissonWordStep _ _ _ (hUnit F hF),
      dysonFiberMean_poissonWordStep _ _ _ (hUnit H hH)]
    simp_rw [dysonFiberMean_mul_visible,ih hRest]

/-- Read the independent grouped words forward, retaining the terminal
triangle for the final test. -/
@[expose] def markedGroupedWordGridProduct {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ) :
    (grid : WordGrid n) → IntegralTropicalTriangle (n+1) → (Fin grid.length → TropicalWord n) → ℝ
  | [],q,_ => F q
  | (_,G)::rest,q,w =>
    let p := q.insertWord (List.ofFn (w 0).letters)
    G (dysonUpperLevels p)*markedGroupedWordGridProduct F rest p (Fin.tail w)

theorem markedGroupedWordGridProduct_unit {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ q, F q ∈ Icc (0:ℝ) 1) (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (q : IntegralTropicalTriangle (n+1))
    (w : Fin grid.length → TropicalWord n) : markedGroupedWordGridProduct F grid q w ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing q with
  | nil => exact hF q
  | cons p rest ih =>
    exact mul_unit (hG p List.mem_cons_self _) (ih
      (fun v hv ↦ hG v (List.mem_cons_of_mem _ hv)) _ _)

theorem integral_markedGroupedWordGridProduct {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ q, F q ∈ Icc (0:ℝ) 1) (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (q : IntegralTropicalTriangle (n+1)) :
    (∫ w, markedGroupedWordGridProduct F grid q w
      ∂Measure.pi (fun j ↦ tropicalPoissonWordLaw n (((n+1:ℕ):ℝ≥0)*((grid.get j).1:ℝ≥0)))) =
      markedWordGridBackward F grid q := by
  induction grid generalizing q with
  | nil => simp [markedGroupedWordGridProduct,markedWordGridBackward]
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    let τ (j : Fin ((k,G)::rest).length) :=
      tropicalPoissonWordLaw n (((n+1:ℕ):ℝ≥0)*((((k,G)::rest).get j).1:ℝ≥0))
    let H := markedGroupedWordGridProduct F ((k,G)::rest) q
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rest.length+1) ↦ TropicalWord n) 0
    have he := (measurePreserving_piFinSuccAbove τ 0).symm e
    have hI : Integrable H (Measure.pi τ) := (integrable_const (1:ℝ)).mono'
      (Measurable.of_discrete : Measurable H).aestronglyMeasurable (ae_of_all _ fun w ↦ by
        have hw := markedGroupedWordGridProduct_unit F hF _ hG q w
        rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
        exact hw.2)
    have hRest : ∀ p ∈ rest, ∀ a, p.2 a ∈ Icc (0:ℝ) 1 :=
      fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    have hUnit (p : IntegralTropicalTriangle (n+1)) :
        G (dysonUpperLevels p)*markedWordGridBackward F rest p ∈ Icc (0:ℝ) 1 :=
      mul_unit (hG _ List.mem_cons_self _) (markedWordGridBackward_unit F hF rest hRest p)
    change (∫ w : Fin (rest.length+1) → TropicalWord n, H w ∂Measure.pi τ) = _
    rw [← he.integral_comp' H]
    change (∫ w, (H ∘ e.symm) w
      ∂((τ 0).prod (Measure.pi fun j ↦ τ ((0:Fin (rest.length+1)).succAbove j)))) = _
    rw [integral_prod _ (he.integrable_comp_of_integrable hI),markedWordGridBackward,
      poissonWordStep_eq_integral _ _ hUnit]
    apply integral_congr_ae
    exact ae_of_all _ fun w ↦ by
      have hTail (v : Fin rest.length → TropicalWord n) : Fin.tail (e.symm (w,v))=v := by
        funext i
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.tail]
      have hHead (v : Fin rest.length → TropicalWord n) : e.symm (w,v) 0=w := by
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
      have hHeadList (v : Fin rest.length → TropicalWord n) :
          List.ofFn (e.symm (w,v) 0).letters = List.ofFn w.letters :=
        congrArg (fun u : TropicalWord n ↦ List.ofFn u.letters) (hHead v)
      have hTau (j : Fin rest.length) : τ ((0:Fin (rest.length+1)).succAbove j) =
          tropicalPoissonWordLaw n (((n+1:ℕ):ℝ≥0)*((rest.get j).1:ℝ≥0)) := by
        simp only [τ,Fin.zero_succAbove,List.get_cons_succ']
      simp only [H,Function.comp_apply,markedGroupedWordGridProduct,hHeadList,hTail,hTau]
      rw [integral_const_mul,ih hRest]

/-- The marked chronological statistic of the original independent word
array, evaluating the terminal test after the final observation. -/
@[expose] def markedChronologicalWordGridValue {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ)
    (q : IntegralTropicalTriangle (n+1)) (ω : ℕ → TropicalWord n) : WordGrid n → ℕ → ℝ
  | [],s => F (q.insertWord (tropicalChronologicalLetters ω s))
  | (k,G)::rest,s =>
    G (dysonUpperLevels (q.insertWord (tropicalChronologicalLetters ω (s+k)))) *
      markedChronologicalWordGridValue F q ω rest (s+k)

theorem markedGroupedWordGridProduct_eq_chronological {n : ℕ} (F : IntegralTropicalTriangle (n+1) → ℝ)
    (q : IntegralTropicalTriangle (n+1)) (ω : ℕ → TropicalWord n) (grid : WordGrid n) (s : ℕ) :
    markedGroupedWordGridProduct F grid (q.insertWord (tropicalChronologicalLetters ω s))
        (wordGridBlocks grid s ω) = markedChronologicalWordGridValue F q ω grid s := by
  induction grid generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    have hHead : wordGridBlocks ((k,G)::rest) s ω 0 = tropicalPoissonBlockWord s k ω := rfl
    have hTail : Fin.tail (wordGridBlocks ((k,G)::rest) s ω) = wordGridBlocks rest (s+k) ω := by
      funext i
      rfl
    have hNew : (q.insertWord (tropicalChronologicalLetters ω s)).insertWord
          (List.ofFn (tropicalPoissonBlockWord s k ω).letters) =
        q.insertWord (tropicalChronologicalLetters ω (s+k)) := by
      rw [← insertWord_append,← tropicalChronologicalLetters_add]
    rw [markedGroupedWordGridProduct,hHead,hTail,hNew,markedChronologicalWordGridValue]
    dsimp only
    rw [ih]

/-- On the actual chronological array, the whole observed grid can be
retained while replacing the terminal test by any test with the same
means on the terminal fibers. -/
theorem integral_markedChronologicalWordGridValue_zero_congr {n : ℕ}
    (F H : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ q, F q ∈ Icc (0:ℝ) 1) (hH : ∀ q, H q ∈ Icc (0:ℝ) 1)
    (hFH : ∀ a, dysonFiberMean a F = dysonFiberMean a H)
    (grid : WordGrid n) (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) :
    (∫ ω, markedChronologicalWordGridValue F (zero (n+1)) ω grid 0
        ∂(tropicalPoissonClockLaw n : Measure (ℕ → TropicalWord n))) =
      ∫ ω, markedChronologicalWordGridValue H (zero (n+1)) ω grid 0
        ∂(tropicalPoissonClockLaw n : Measure (ℕ → TropicalWord n)) := by
  have hInt (J : IntegralTropicalTriangle (n+1) → ℝ) (hJ : ∀ q, J q ∈ Icc (0:ℝ) 1) :
      (∫ ω, markedChronologicalWordGridValue J (zero (n+1)) ω grid 0
          ∂(tropicalPoissonClockLaw n : Measure (ℕ → TropicalWord n))) =
        markedWordGridBackward J grid (zero (n+1)) := by
    let V := markedGroupedWordGridProduct J grid (zero (n+1))
    have hLaw := (hasLaw_wordGridBlocks grid 0).integral_comp
      (Measurable.of_discrete : Measurable V).aestronglyMeasurable
    have hEq : (fun ω ↦ markedChronologicalWordGridValue J (zero (n+1)) ω grid 0) =
        V ∘ wordGridBlocks grid 0 := by
      funext ω
      exact (markedGroupedWordGridProduct_eq_chronological J (zero (n+1)) ω grid 0).symm
    rw [hEq,hLaw,integral_markedGroupedWordGridProduct J hJ grid hG]
  rw [hInt F hF,hInt H hH,← dysonFiberMean_staircase (markedWordGridBackward F grid),
    ← dysonFiberMean_staircase (markedWordGridBackward H grid)]
  exact dysonFiberMean_markedWordGridBackward_congr F H hF hH hFH grid hG _

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
