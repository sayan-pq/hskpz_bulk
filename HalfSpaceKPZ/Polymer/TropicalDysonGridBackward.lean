module

public import HalfSpaceKPZ.Polymer.TropicalIntegralDysonStaircase
public import HalfSpaceKPZ.Polymer.TropicalPoissonWordBlocks
import Mathlib.MeasureTheory.Integral.Pi

/-! # Backward Dyson tests for chronological Poisson words -/

noncomputable section
public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Each observation specifies the number of microscopic bins since the last
observation and a test of the increasing shifted particle row. -/
abbrev WordGrid (n : ℕ) := List (ℕ × ((Fin (n+1) → ℕ) → ℝ))

/-- Apply the tests backward through the chronological insertion operators. -/
@[expose] def wordGridBackward {n : ℕ} :
    WordGrid n → IntegralTropicalTriangle (n+1) → ℝ
  | [],_ => 1
  | (k,G)::rest,q => poissonWordStep (((n+1:ℕ):ℝ≥0)*(k:ℝ≥0))
      (fun p ↦ G (dysonUpperLevels p)*wordGridBackward rest p) q

/-- Apply the same tests backward through the exact particle transition. -/
@[expose] def dysonGridBackward {n : ℕ} :
    WordGrid n → OYParticleConfiguration (n+1) → ℝ
  | [],_ => 1
  | (k,G)::rest,q => oyPoissonizedDyson (((n+1:ℕ):ℝ≥0)*(k:ℝ≥0))
      (fun p ↦ G p.level*dysonGridBackward rest p) q

private theorem mul_mem_unit {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem wordGridBackward_unit {n : ℕ} (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (q : IntegralTropicalTriangle (n+1)) :
    wordGridBackward grid q ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing q with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    apply poissonWordStep_unit (Nat.succ_pos n)
    exact fun p ↦ mul_mem_unit (hG _ List.mem_cons_self _) (ih
      (fun u hu ↦ hG u (List.mem_cons_of_mem _ hu)) p)

theorem dysonFiberMean_one {n : ℕ} (a : OYParticleConfiguration (n+1)) :
    dysonFiberMean a (fun _ ↦ 1) = 1 := by
  simp [dysonFiberMean,(dysonFiber_card_pos a).ne']

theorem dysonFiberMean_mul_visible {m : ℕ} (a : OYParticleConfiguration m)
    (G : (Fin m → ℕ) → ℝ) (F : IntegralTropicalTriangle m → ℝ) :
    dysonFiberMean a (fun p ↦ G (dysonUpperLevels p)*F p) = G a.level*dysonFiberMean a F := by
  have h (p : IntegralTropicalTriangle m) (hp : p ∈ dysonFiber a) :
      G (dysonUpperLevels p)*F p = G a.level*F p := by
    rw [dysonUpperLevels_eq_of_mem_dysonFiber a hp]
  unfold dysonFiberMean
  rw [Finset.sum_congr rfl h,← Finset.mul_sum,mul_div_assoc]

theorem dysonFiberMean_wordGridBackward {n : ℕ} (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (a : OYParticleConfiguration (n+1)) :
    dysonFiberMean a (wordGridBackward grid) = dysonGridBackward grid a := by
  induction grid generalizing a with
  | nil => exact dysonFiberMean_one a
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    have hRest : ∀ p ∈ rest, ∀ a, p.2 a ∈ Icc (0:ℝ) 1 := fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    have hUnit (p : IntegralTropicalTriangle (n+1)) :
        G (dysonUpperLevels p)*wordGridBackward rest p ∈ Icc (0:ℝ) 1 :=
      mul_mem_unit (hG _ List.mem_cons_self _) (wordGridBackward_unit rest hRest p)
    change dysonFiberMean a (poissonWordStep _
      (fun p ↦ G (dysonUpperLevels p)*wordGridBackward rest p)) = _
    rw [dysonGridBackward]
    rw [dysonFiberMean_poissonWordStep _ _ _ hUnit]
    simp_rw [dysonFiberMean_mul_visible,ih hRest]

theorem wordGridBackward_zero {n : ℕ} (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) :
    wordGridBackward grid (zero (n+1)) = dysonGridBackward grid (oyConsecutiveParticleConfiguration (n+1) 0) := by
  rw [← dysonFiberMean_staircase (wordGridBackward grid),dysonFiberMean_wordGridBackward _ hG]

theorem poissonWordStep_eq_integral {n : ℕ} (total : ℝ≥0) (F : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ p, F p ∈ Icc (0:ℝ) 1) (q : IntegralTropicalTriangle (n+1)) :
    poissonWordStep total F q = ∫ w : TropicalWord n, F (q.insertWord (List.ofFn w.letters))
      ∂tropicalPoissonWordLaw n total := by
  rw [integral_tropicalPoissonWordLaw _ _ (fun w ↦ hF _)]
  unfold poissonWordStep
  simp_rw [wordStep_iterate_eq_wordAverage]

/-- Read independent grouped words in chronological order, multiplying the
test observed at the end of each word. -/
@[expose] def groupedWordGridProduct {n : ℕ} :
    (grid : WordGrid n) → IntegralTropicalTriangle (n+1) → (Fin grid.length → TropicalWord n) → ℝ
  | [],_,_ => 1
  | (_,G)::rest,q,w =>
    let p := q.insertWord (List.ofFn (w 0).letters)
    G (dysonUpperLevels p)*groupedWordGridProduct rest p (Fin.tail w)

theorem groupedWordGridProduct_unit {n : ℕ} (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1)
    (q : IntegralTropicalTriangle (n+1)) (w : Fin grid.length → TropicalWord n) :
    groupedWordGridProduct grid q w ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing q with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    exact mul_mem_unit (hG _ List.mem_cons_self _) (ih
      (fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)) _ _)

/-- The insertion recursion is the expectation of the product test under
the independent word blocks. -/
theorem integral_groupedWordGridProduct {n : ℕ} (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) (q : IntegralTropicalTriangle (n+1)) :
    (∫ w, groupedWordGridProduct grid q w
      ∂Measure.pi (fun j ↦ tropicalPoissonWordLaw n (((n+1:ℕ):ℝ≥0)*((grid.get j).1:ℝ≥0)))) =
      wordGridBackward grid q := by
  induction grid generalizing q with
  | nil => simp [groupedWordGridProduct,wordGridBackward]
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    let τ (j : Fin ((k,G)::rest).length) :=
      tropicalPoissonWordLaw n (((n+1:ℕ):ℝ≥0)*((((k,G)::rest).get j).1:ℝ≥0))
    let H := groupedWordGridProduct ((k,G)::rest) q
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rest.length+1) ↦ TropicalWord n) 0
    have he := (measurePreserving_piFinSuccAbove τ 0).symm e
    have hI : Integrable H (Measure.pi τ) := (integrable_const (1:ℝ)).mono'
      (Measurable.of_discrete : Measurable H).aestronglyMeasurable (ae_of_all _ fun w ↦ by
        have hw := groupedWordGridProduct_unit _ hG q w
        rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
        exact hw.2)
    have hRest : ∀ p ∈ rest, ∀ a, p.2 a ∈ Icc (0:ℝ) 1 := fun p hp ↦ hG p (List.mem_cons_of_mem _ hp)
    have hUnit (p : IntegralTropicalTriangle (n+1)) :
        G (dysonUpperLevels p)*wordGridBackward rest p ∈ Icc (0:ℝ) 1 :=
      mul_mem_unit (hG _ List.mem_cons_self _) (wordGridBackward_unit rest hRest p)
    change (∫ w : Fin (rest.length+1) → TropicalWord n, H w ∂Measure.pi τ) = _
    rw [← he.integral_comp' H]
    change (∫ w, (H ∘ e.symm) w
      ∂((τ 0).prod (Measure.pi fun j ↦ τ ((0:Fin (rest.length+1)).succAbove j)))) = _
    rw [integral_prod _ (he.integrable_comp_of_integrable hI),wordGridBackward,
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
      simp only [H,Function.comp_apply,groupedWordGridProduct,hHeadList,hTail,hTau]
      rw [integral_const_mul,ih hRest]

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
