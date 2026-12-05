module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeChronologicalWords

/-! # Diffusively scaled chronological rank-three drivers -/

noncomputable section
public section

open Finset MeasureTheory Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

local instance : MeasurableSpace (List (Fin 3)) := ⊤
local instance : DiscreteMeasurableSpace (List (Fin 3)) := ⟨fun _ ↦ trivial⟩

/-- Center the chronological count path by the shared clock and divide
by the diffusive standard deviation. The raw horizon is `m/N`. -/
@[expose] def rankThreeCenteredChronologicalDriver (N m : ℕ) (ω : ℕ → RankThreeWord) :
    C(Fin 3 × ℝ, ℝ) :=
  ⟨fun p ↦ (rankThreeChronologicalDriver N m ω p.1.val p.2 - (N:ℝ)*max 0 p.2)/Real.sqrt N,by
    rw [continuous_prod_of_discrete_left]
    intro i
    exact ((rankThreeChronologicalDriver N m ω i.val).continuous.sub
      (continuous_const.mul (continuous_const.max continuous_id))).div_const _⟩

private theorem measurable_rankThreeChronologicalLetters (k : ℕ) :
    Measurable (fun ω : ℕ → RankThreeWord ↦ rankThreeChronologicalLetters ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hW : Measurable (fun ω : ℕ → RankThreeWord ↦ List.ofFn (ω k).letters) :=
      (Measurable.of_discrete : Measurable (fun w : RankThreeWord ↦ List.ofFn w.letters)).comp
        (measurable_pi_apply k)
    exact (Measurable.of_discrete : Measurable (fun p : List (Fin 3) × List (Fin 3) ↦ p.1 ++ p.2)).comp
      (ih.prodMk hW)

/-- The chronological path depends measurably on the word coordinates. -/
theorem measurable_rankThreeCenteredChronologicalDriver (N m : ℕ) :
    Measurable (rankThreeCenteredChronologicalDriver N m) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro p
  have mWord : Measurable (fun ω : ℕ → RankThreeWord ↦ rankThreeChronologicalWord ω m) :=
    (Measurable.of_discrete : Measurable (fun l : List (Fin 3) ↦ (⟨l.length,l.get⟩ : RankThreeWord))).comp
      (measurable_rankThreeChronologicalLetters m)
  have mEval : Measurable (fun a : RankThreeWord × ℝ ↦ rankThreeWordDriver a.1 p.1.val a.2) := by
    let : TopologicalSpace RankThreeWord := ⊥
    let : DiscreteTopology RankThreeWord := ⟨rfl⟩
    let : BorelSpace RankThreeWord := ⟨borel_eq_top_of_discrete.symm⟩
    apply Continuous.measurable
    show Continuous (fun a : RankThreeWord × ℝ ↦ rankThreeWordDriver a.1 p.1.val a.2)
    rw [continuous_prod_of_discrete_left]
    intro w
    exact (rankThreeWordDriver w p.1.val).continuous
  have mClock : Measurable (fun ω : ℕ → RankThreeWord ↦
      rankThreeWordBinClock (fun k : Fin (m+1) ↦ rankThreeMicroEdge N k.val)
        (fun k : Fin m ↦ (ω k.val).length) p.2) := by
    change Measurable (fun ω : ℕ → RankThreeWord ↦ ∑ k : Fin m, ((ω k.val).length:ℝ) * _)
    exact Finset.measurable_sum _ fun k _ ↦
      (((Measurable.of_discrete : Measurable (fun w : RankThreeWord ↦ (w.length:ℝ))).comp
        (measurable_pi_apply k.val)).mul_const _)
  exact ((mEval.comp (mWord.prodMk mClock)).sub_const _).div_const _

/-- The chronological and cumulative-count interpolations have the same
negative-time extension. -/
theorem rankThreeCenteredChronologicalDriver_eq_polygonal_of_nonpos
    {N m : ℕ} (hN : 0 < N) (ω : ℕ → RankThreeWord) (i : Fin 3) {t : ℝ} (ht : t ≤ 0) :
    rankThreeCenteredChronologicalDriver N m ω (i,t) =
      poissonCenteredRankedDriver N (cumulativePoissonCells rankThreePoissonClockCell) ω (i,t) := by
  change (rankThreeChronologicalDriver N m ω i.val t - (N:ℝ)*max 0 t)/Real.sqrt N =
    poissonCenteredPolygonal N (cumulativePoissonCells rankThreePoissonClockCell i) (max 0 t) ω
  rw [rankThreeChronologicalDriver_of_nonpos hN ω i.val ht,max_eq_left ht,mul_zero,sub_zero,zero_div]
  simp [poissonCenteredPolygonal,linearInterpolate,poissonCenteredGrid,cumulativePoissonCells]

/-- On one physical microbin the order in which the letters are laid out
changes the line by at most the number of its letters divided by `√N`. -/
theorem abs_sub_rankThreeCenteredChronologicalDriver_le_cell {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → RankThreeWord) (i : Fin 3) (k : Fin m) {t : ℝ}
    (ht : t ∈ Icc (rankThreeMicroEdge N k.val) (rankThreeMicroEdge N (k.val+1))) :
    |rankThreeCenteredChronologicalDriver N m ω (i,t) -
      poissonCenteredRankedDriver N (cumulativePoissonCells rankThreePoissonClockCell) ω (i,t)| ≤
      (rankThreePoissonClockCell (i,k.val) ω:ℝ)/Real.sqrt N := by
  let a := rankThreeMicroEdge N k.val
  let b := rankThreeMicroEdge N (k.val+1)
  let Z := cumulativePoissonCells rankThreePoissonClockCell i
  let d : ℝ := rankThreePoissonClockCell (i,k.val) ω
  let g (s : ℝ) := (Z k.val ω:ℝ) + ((N:ℝ)*s-k.val)*d
  let f := rankThreeChronologicalDriver N m ω i.val
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hA : (N:ℝ)*a = k.val := by unfold a rankThreeMicroEdge; field_simp
  have hB : (N:ℝ)*b = (k.val:ℝ)+1 := by
    unfold b rankThreeMicroEdge
    push_cast
    field_simp
  have ht0 : 0 ≤ t := (show 0 ≤ a by unfold a rankThreeMicroEdge; positivity).trans ht.1
  have hNT : (N:ℝ)*t ∈ Icc ((k.val:ℤ):ℝ) (((k.val:ℤ):ℝ)+1) := by
    push_cast
    exact ⟨hA ▸ mul_le_mul_of_nonneg_left ht.1 hN'.le,hB ▸ mul_le_mul_of_nonneg_left ht.2 hN'.le⟩
  have hStep : (Z (k.val+1) ω:ℝ) = Z k.val ω + d := by
    simp [Z,d,cumulativePoissonCells,sum_range_succ,Nat.cast_add]
  have hFa : f a = Z k.val ω := rankThreeChronologicalDriver_edge hN ω i k.castSucc
  have hFb : f b = Z (k.val+1) ω := rankThreeChronologicalDriver_edge hN ω i k.succ
  have hGa : g a = Z k.val ω := by simp [g,hA]
  have hGb : g b = Z (k.val+1) ω := by rw [hStep]; simp [g,hB]
  have hg : Monotone g := by
    intro s v hsv
    unfold g
    gcongr
  have hAbs := abs_sub_le_binIncrement ht ((monotone_rankThreeChronologicalDriver hN m ω i.val).monotoneOn _)
    (hg.monotoneOn _) (hFa.trans hGa.symm) (hFb.trans hGb.symm)
  have hPoly : poissonCenteredPolygonal N Z t ω = (g t - (N:ℝ)*t)/Real.sqrt N := by
    rw [poissonCenteredPolygonal,linearInterpolate_of_mem _ (k.val:ℤ) hNT]
    simp only [poissonCenteredGrid,Int.toNat_natCast,← Int.natCast_succ,Int.cast_natCast]
    rw [hStep]
    push_cast
    unfold g
    ring
  change |(f t - (N:ℝ)*max 0 t)/Real.sqrt N -
    poissonCenteredPolygonal N Z (max 0 t) ω| ≤ d/Real.sqrt N
  rw [max_eq_right ht0,hPoly,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact hAbs.trans_eq (by rw [hFb,hFa,hStep,add_sub_cancel_left])

end HalfSpaceKPZ.Polymer
