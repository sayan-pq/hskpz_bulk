module

public import HalfSpaceKPZ.Polymer.HermitePhysicalPathLaw
public import HalfSpaceKPZ.Polymer.OUWindowGridDensityMatch
public import HalfSpaceKPZ.Polymer.FiniteRankWindowOrderedQueries

/-! # Exact whole-window grid resampling under the finite Hermite law -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Identifying the middle kernel density gives the exact projected
continuous Hermite joint law on any split ordered sampling grid. -/
theorem hermitePhysicalWindow_ascendingGrids {l r k : ℕ} (n : ℕ) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (s : Fin (l+1) → FiniteRankOutsideTime a T)
    (t : Fin (r+1) → FiniteRankOutsideTime a T) (u : Fin k → (Iic T : Set ℝ≥0))
    (hl : s (Fin.last l) = finiteRankOutsideLeft a T) (hr : t 0 = finiteRankOutsideRight a T)
    (hExt : StrictMono (fun j ↦ ((Fin.append s t j : FiniteRankOutsideTime a T) : ℝ)))
    (hFull : StrictMono (Fin.append (Subtype.val ∘ s)
      (Fin.append (fun j ↦ a+((u j).val:ℝ)) (Subtype.val ∘ t))))
    (hu : StrictMono (fun j ↦ (u j).val)) (hBetween : ∀ j, (u j).val ∈ Ioo 0 T) :
    let μ := (hermitePhysicalPathLaw n).toMeasure
    let P (p : FiniteRankOutside (n+1) a T × FiniteRankWindow (n+1) T) :=
      (ouAscendingExteriorGrid (Fin.append s t) p.1,ouAscendingInteriorGrid u p.2)
    (μ.map (fun f ↦ (finiteRankOutside (n+1) a T f,finiteRankWindow (n+1) a T f))).map P =
      ((μ.map (finiteRankOutside (n+1) a T)).compProd (finiteRankOUWindowKernel (n+1) a hT)).map P := by
  intro μ P
  let S := Fin.append s t
  let v (j : Fin k) := a+((u j).val:ℝ)
  let L := Subtype.val ∘ s
  let R := Subtype.val ∘ t
  let X := Fin ((l+1)+(r+1)) → Fin (n+1) → ℝ
  let Y := Fin k → Fin (n+1) → ℝ
  let Z := Fin ((l+1)+(k+(r+1))) → Fin (n+1) → ℝ
  let E : Z ≃ᵐ X × Y := consecutiveGridSplitEquiv (l+1) k (r+1)
  let A := finiteRankOutside (n+1) a T
  let B := finiteRankWindow (n+1) a T
  let F (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin ((l+1)+(k+(r+1)))) (i : Fin (n+1)) :=
    f (i.rev,Fin.append L (Fin.append v R) j)
  have mP : Measurable P := ((measurable_ouAscendingExteriorGrid S).comp measurable_fst).prodMk
    ((measurable_ouAscendingInteriorGrid u).comp measurable_snd)
  have mF : Measurable F := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mA := measurable_finiteRankOutside (n+1) a T
  have mB := measurable_finiteRankWindow (n+1) a T
  have hExtTimes : (fun j ↦ (S j).val) = Fin.append L R := by
    funext j
    refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) j
    · simp only [S,L,Function.comp_apply,Fin.append_left]
    · simp only [S,R,Function.comp_apply,Fin.append_right]
  have hRead : P ∘ (fun f ↦ (A f,B f)) = E ∘ F := by
    funext f
    change P (A f,B f) = consecutiveGridSplitEquiv (l+1) k (r+1) (F f)
    rw [consecutiveGridSplitEquiv_apply]
    apply Prod.ext
    · funext j i
      change f (i.rev,(S j).val) = f (i.rev,Fin.append L (Fin.append v R)
        (consecutiveGridSplitIndex (l+1) k (r+1) (.inl j)))
      rw [congrFun hExtTimes j]
      refine Fin.addCases (fun q ↦ ?_) (fun q ↦ ?_) j
      · rw [consecutiveGridSplitIndex_left,Fin.append_left,Fin.append_left]
      · rw [consecutiveGridSplitIndex_right,Fin.append_right,Fin.append_right,Fin.append_right]
    · funext j i
      change f (i.rev,v j) = f (i.rev,Fin.append L (Fin.append v R)
        (consecutiveGridSplitIndex (l+1) k (r+1) (.inr j)))
      rw [consecutiveGridSplitIndex_middle,Fin.append_right,Fin.append_left]
  have hFullLaw : μ.map F = orderedOUGridMeasure (n := n+1) (l := (l+1)+(k+r))
      (Fin.append (m := l+1) (n := k+(r+1)) L (Fin.append v R)) :=
    map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity n _ hFull
  have hExtLaw : (μ.map A).map (ouAscendingExteriorGrid S) =
      orderedOUGridMeasure (n := n+1) (l := (l+1)+r) (Fin.append (m := l+1) (n := r+1) L R) := by
    rw [Measure.map_map (measurable_ouAscendingExteriorGrid S) mA]
    have hE : ouAscendingExteriorGrid S ∘ A = fun (f : C(Fin (n+1) × ℝ,ℝ)) j (i : Fin (n+1)) ↦
        f (i.rev,Fin.append L R j) := by
      funext f j i
      change f (i.rev,(S j).val) = f (i.rev,Fin.append L R j)
      rw [congrFun hExtTimes j]
    rw [hE]
    exact map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity n _ (hExtTimes ▸ hExt)
  have hKl : S (Fin.castAdd (r+1) (Fin.last l)) = finiteRankOutsideLeft a T := by
    change Fin.append s t (Fin.castAdd (r+1) (Fin.last l)) = _
    rw [Fin.append_left,hl]
  have hKr : S (Fin.natAdd (l+1) (0:Fin (r+1))) = finiteRankOutsideRight a T := by
    change Fin.append s t (Fin.natAdd (l+1) (0:Fin (r+1))) = _
    rw [Fin.append_right,hr]
  rw [Measure.map_map mP (mA.prodMk mB),hRead,← Measure.map_map E.measurable mF,hFullLaw]
  change (orderedOUGridMeasure (n := n+1) (l := (l+1)+(k+r))
    (Fin.append (m := l+1) (n := k+(r+1)) L (Fin.append v R))).map E = _
  rw [show P = fun p ↦ (ouAscendingExteriorGrid S p.1,ouAscendingInteriorGrid u p.2) from rfl,
    map_finiteRankOUWindow_compProd_ascendingGrids hT S u _ _ hKl hKr (μ.map A),hExtLaw]
  have hL : L (Fin.last l) = a := congrArg Subtype.val hl
  have hR : R 0 = a+(T:ℝ) := congrArg Subtype.val hr
  have he : R 0 = L (Fin.last l)+(T:ℝ) := by rw [hL,hR]
  have h := orderedOUGridMeasure_map_split_windowKernel (n := n+1) L R hT (hExtTimes ▸ hExt)
    he u hu hBetween
  simpa only [hL,v] using h

/-- The actual continuous physical Hermite ensemble, conditioned on
all ranks outside a deterministic window, is the ordered OU bridge family. -/
theorem hermitePhysicalPathLaw_window_eq_orderedOU (n : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let μ := (hermitePhysicalPathLaw n).toMeasure
    μ.map (fun f ↦ (finiteRankOutside (n+1) a T f,finiteRankWindow (n+1) a T f)) =
      (μ.map (finiteRankOutside (n+1) a T)).compProd (finiteRankOUWindowKernel (n+1) a hT) := by
  intro μ
  let A := finiteRankOutside (n+1) a T
  have mA := measurable_finiteRankOutside (n+1) a T
  apply map_finiteRankOUWindow_eq_compProd_of_interiorGrids a hT μ
  · have mStrict : MeasurableSet {x : Fin (n+1) → ℝ | StrictAnti x} := by
      rw [show {x : Fin (n+1) → ℝ | StrictAnti x} =
          ⋂ i : {_q : Fin (n+1) × Fin (n+1) // _q.1 < _q.2}, {x | x i.val.2 < x i.val.1} by
        ext x
        simp only [StrictAnti,mem_iInter,Subtype.forall,Prod.forall,mem_ofPred_eq]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply i.val.2) (measurable_pi_apply i.val.1)
    let P := ouWindowEndpoints (n+1) a T
    have mP := measurable_ouWindowEndpoints (n+1) a T
    have mEnds : MeasurableSet {p | StrictAnti (P p).1 ∧ StrictAnti (P p).2} :=
      (mStrict.preimage (measurable_fst.comp mP)).inter (mStrict.preimage (measurable_snd.comp mP))
    apply (ae_map_iff mA.aemeasurable mEnds).mpr
    filter_upwards [ae_hermitePhysicalPathLaw_strictAnti_at n a,
      ae_hermitePhysicalPathLaw_strictAnti_at n (a+(T:ℝ))] with f hf hg
    exact ⟨hf,hg⟩
  intro S U hL hR hU
  let G := finiteRankWindowOrderedQueries S U hL hR hU
  let s (i : Fin (G.leftSteps+1)) : FiniteRankOutsideTime a T := ⟨G.left i,Or.inl (G.left_le i)⟩
  let t (i : Fin (G.rightSteps+1)) : FiniteRankOutsideTime a T := ⟨G.right i,Or.inr (G.right_ge i)⟩
  have hExt : StrictMono (fun j ↦ (Fin.append s t j).val) := by
    have hEq : (fun j ↦ (Fin.append s t j).val) = G.outsideTimes :=
      funext G.outsideTimesSubtype_val
    rw [hEq]
    exact G.strictMono_outsideTimes hT
  have hs : s (Fin.last G.leftSteps) = finiteRankOutsideLeft a T := Subtype.ext G.left_last
  have ht : t 0 = finiteRankOutsideRight a T := Subtype.ext G.right_zero
  have h := hermitePhysicalWindow_ascendingGrids n a hT s t G.middleSubtype hs ht hExt
    (G.strictMono_fullTimes hT) G.middle_strictMono G.middle_between
  let F (p : (Fin ((G.leftSteps+1)+(G.rightSteps+1)) → Fin (n+1) → ℝ) ×
      (Fin U.card → Fin (n+1) → ℝ)) : (S → Fin (n+1) → ℝ) × (U → Fin (n+1) → ℝ) :=
    (fun x i ↦ p.1 (G.outsideIndex x) i.rev,fun x i ↦ p.2 (G.interiorIndex x) i.rev)
  have mF : Measurable F :=
    (Measurable.of_eval fun x : S ↦ Measurable.of_eval fun i : Fin (n+1) ↦
      (measurable_pi_apply i.rev).comp ((measurable_pi_apply (G.outsideIndex x)).comp measurable_fst)).prodMk
    (Measurable.of_eval fun x : U ↦ Measurable.of_eval fun i : Fin (n+1) ↦
      (measurable_pi_apply i.rev).comp ((measurable_pi_apply (G.interiorIndex x)).comp measurable_snd))
  let Q (p : FiniteRankOutside (n+1) a T × FiniteRankWindow (n+1) T) :=
    (ouAscendingExteriorGrid (Fin.append s t) p.1,ouAscendingInteriorGrid G.middleSubtype p.2)
  have mQ : Measurable Q := ((measurable_ouAscendingExteriorGrid (Fin.append s t)).comp measurable_fst).prodMk
    ((measurable_ouAscendingInteriorGrid G.middleSubtype).comp measurable_snd)
  have hQ : finiteRankWindowGrid (n := n+1) S U = F ∘ Q := by
    funext p
    apply Prod.ext
    · funext x i
      change p.1 (i,x.val) = p.1 (i.rev.rev,G.outsideTimesSubtype (G.outsideIndex x))
      rw [Fin.rev_rev,G.outsideTimesSubtype_lookup]
    · funext x i
      change p.2 (i,x.val) = p.2 (i.rev.rev,G.middleSubtype (G.interiorIndex x))
      rw [Fin.rev_rev,G.middleSubtype_lookup]
  rw [hQ,← Measure.map_map mF mQ,← Measure.map_map mF mQ,h]

end HalfSpaceKPZ.Polymer
