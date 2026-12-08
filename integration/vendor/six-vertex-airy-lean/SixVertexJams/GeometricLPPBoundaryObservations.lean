import SixVertexJams.GeometricLPPBoundaryInterpolation
import SixVertexJams.GeometricLPPExitMesh

/-!
# Joint boundary values at the lattice observation times
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory ProbabilityTheory Probe Brownian
open scoped ENNReal Topology BigOperators

noncomputable section

def boundaryPrefix {m n : ℕ} (h : m ≤ n) (x : Fin n → ℕ) : Fin m → ℕ :=
  fun i => x (Fin.castLE h i)

theorem gridBoundary_prefix {m n k : ℕ} (hm : m ≤ n) (hk : k ≤ m) (x : Fin n → ℕ) :
    gridBoundary (boundaryPrefix hm x) k = gridBoundary x k := by
  unfold gridBoundary
  apply Finset.sum_congr rfl
  intro s hs
  have hsm : s < m := (Finset.mem_range.mp hs).trans_le hk
  simp only [finiteIncrement, dif_pos hsm, dif_pos (hsm.trans_le hm), boundaryPrefix]
  rfl

theorem geometricVectorLaw_map_prefix {m n : ℕ} (h : m ≤ n) {p : ℝ≥0∞} (hp : p < 1) :
    (geometricVectorLaw n p).map (boundaryPrefix h) = geometricVectorLaw m p := by
  haveI := isProbabilityMeasure_geometricLaw hp
  let ν := geometricVectorLaw n p
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_geometricVectorLaw n hp
  let g : Fin m ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hI : iIndepFun (fun i (x : Fin n → ℕ) => x i) ν :=
    iIndepFun_pi (X := fun _ : Fin n => (id : ℕ → ℕ)) (fun _ => measurable_id.aemeasurable)
  have hM : ∀ i : Fin m, Measurable (fun x : Fin n → ℕ => x (g i)) := fun _ => measurable_pi_apply _
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hM i).aemeasurable)).mp (hI.precomp g.injective)
  change ν.map (fun x i => x (g i)) = _
  rw [he]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => geometricLaw p) (g i)).map_eq

def criticalBoundaryParameter (q r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-geometricBoundaryTilt q r n))

theorem criticalBoundaryParameter_lt_one {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) (n : ℕ) :
    criticalBoundaryParameter q r n < 1 :=
  ENNReal.ofReal_lt_one.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (geometricBoundaryTilt_pos hq h₁ r n)))

def criticalBoundaryPairLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ) (m n : ℕ) :
    ProbabilityMeasure ((Fin m → ℕ) × (Fin m → ℕ)) :=
  ⟨(geometricVectorLaw m (criticalBoundaryParameter q rL n)).prod
      (geometricVectorLaw m (criticalBoundaryParameter q rR n)),
    by
      haveI := isProbabilityMeasure_geometricVectorLaw m (criticalBoundaryParameter_lt_one hq h₁ rL n)
      haveI := isProbabilityMeasure_geometricVectorLaw m (criticalBoundaryParameter_lt_one hq h₁ rR n)
      infer_instance⟩

theorem criticalBoundaryWindowLaw_eq_map_pair {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (rL rR T : ℝ) {S : ℝ} (hS : 0 < S) (m n : ℕ)
    (hScope : S/2 ≤ (m : ℝ)/geometricEdgeHorizontal q n) :
    (criticalBoundaryWindowLaw q hq h₁ rL rR T S hS m n : Measure C(Icc (-T) T, ℝ)) =
      (criticalBoundaryPairLaw q hq h₁ rL rR m n : Measure ((Fin m → ℕ) × (Fin m → ℕ))).map
        (fun x => (centeredBoundaryInterpolation m (geometricEdgeHorizontal q n)
          (geometricEdgeVertical q n) (geometricBoundaryMean q)
          (geometricBoundaryTilt q rL n) (geometricBoundaryTilt q rR n) x.1 x.2).restrict (Icc (-T) T)) := by
  let L := geometricBoundaryTilt q rL n
  let R := geometricBoundaryTilt q rR n
  let H := geometricEdgeHorizontal q n
  let Q := geometricEdgeVertical q n
  let P : BoundaryWindowParameters :=
    (⟨max (S/2) ((m : ℝ)/H), (half_pos hS).trans_le (le_max_left _ _)⟩,
      probeBlockScale geometricWalkWeights L m/Q, probeBlockScale geometricWalkWeights R m/Q,
      (stepMean geometricWalkWeights L - geometricBoundaryMean q)*H/Q,
      (stepMean geometricWalkWeights R - geometricBoundaryMean q)*H/Q)
  let νL := geometricVectorLaw m (criticalBoundaryParameter q rL n)
  let νR := geometricVectorLaw m (criticalBoundaryParameter q rR n)
  let fL := scaledProbePath geometricWalkWeights L (n := m)
  let fR := scaledProbePath geometricWalkWeights R (n := m)
  let F := boundaryWindowMap T ∘ Prod.mk P
  change ((Measure.dirac P).prod (((νL.map fL).prod (νR.map fR)))).map (boundaryWindowMap T) = _
  rw [Measure.dirac_prod, Measure.map_map (continuous_boundaryWindowMap T).measurable measurable_prodMk_left,
    Measure.map_prod_map _ _ (measurable_of_countable fL) (measurable_of_countable fR)]
  have hF : Measurable F := (continuous_boundaryWindowMap T).measurable.comp measurable_prodMk_left
  change ((νL.prod νR).map (Prod.map fL fR)).map F = _
  rw [Measure.map_map hF ((measurable_of_countable fL).prodMap (measurable_of_countable fR))]
  congr 1
  funext w
  dsimp only [F, Function.comp_apply, boundaryWindowMap, P, Prod.map_apply, centeredBoundaryInterpolation]
  rw [max_eq_right hScope]
  rfl

def boundaryObservationLaw {ι : Type*} [Fintype ι] (q : ℝ) (hq : 0 < q) (h₁ : q < 1)
    (rL rR : ℝ) {n : ℕ} (a : ι → AxisEntrance n n) : ProbabilityMeasure (ι → ℝ) :=
  (criticalBoundaryPairLaw q hq h₁ rL rR (n+1) (n+1)).map
    (measurable_of_countable (fun x i => centeredExitBoundary q x.1 x.2 (a i))).aemeasurable

/-- The sampled boundary coordinates are exactly the evaluations of the
finite-window interpolations once all sampled exits lie inside the prefix. -/
theorem boundaryObservationLaw_eq_window_eval {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ) {T S : ℝ} (hS : 0 < S)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n+1) (a : ι → AxisEntrance n n)
    (hScope : S/2 ≤ (m : ℝ)/geometricEdgeHorizontal q (n+1))
    (hCut : ∀ i, exitIndex (a i) ≤ m)
    (hW : ∀ i, exitTime q n (a i) ∈ Icc (-T) T) :
    (boundaryObservationLaw q hq h₁ rL rR a : Measure (ι → ℝ)) =
      (criticalBoundaryWindowLaw q hq h₁ rL rR T S hS m (n+1) : Measure C(Icc (-T) T, ℝ)).map
        (fun p i => p ⟨exitTime q n (a i), hW i⟩) := by
  let P (w : (Fin (n+1) → ℕ) × (Fin (n+1) → ℕ)) :=
    Prod.map (boundaryPrefix hmn) (boundaryPrefix hmn) w
  let E (p : C(Icc (-T) T, ℝ)) (i : ι) := p ⟨exitTime q n (a i), hW i⟩
  have hE : Continuous E := continuous_pi fun _ => continuous_eval_const _
  rw [criticalBoundaryWindowLaw_eq_map_pair hq h₁ rL rR T hS m (n+1) hScope]
  have hp := criticalBoundaryParameter_lt_one hq h₁ rL (n+1)
  have hv := criticalBoundaryParameter_lt_one hq h₁ rR (n+1)
  have he : (criticalBoundaryPairLaw q hq h₁ rL rR (n+1) (n+1) :
      Measure ((Fin (n+1) → ℕ) × (Fin (n+1) → ℕ))).map P =
      (criticalBoundaryPairLaw q hq h₁ rL rR m (n+1) : Measure ((Fin m → ℕ) × (Fin m → ℕ))) := by
    change ((geometricVectorLaw _ _).prod (geometricVectorLaw _ _)).map
      (Prod.map (boundaryPrefix hmn) (boundaryPrefix hmn)) = _
    rw [← Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
      geometricVectorLaw_map_prefix hmn hp, geometricVectorLaw_map_prefix hmn hv]
    rfl
  let G (x : (Fin m → ℕ) × (Fin m → ℕ)) :=
    (centeredBoundaryInterpolation m (geometricEdgeHorizontal q (n+1))
      (geometricEdgeVertical q (n+1)) (geometricBoundaryMean q)
      (geometricBoundaryTilt q rL (n+1)) (geometricBoundaryTilt q rR (n+1)) x.1 x.2).restrict (Icc (-T) T)
  have hG : Measurable G := measurable_of_countable _
  change (boundaryObservationLaw q hq h₁ rL rR a : Measure (ι → ℝ)) =
    ((criticalBoundaryPairLaw q hq h₁ rL rR m (n+1) : Measure ((Fin m → ℕ) × (Fin m → ℕ))).map G).map E
  rw [← he, Measure.map_map hE.measurable hG, Measure.map_map (hE.measurable.comp hG) (measurable_of_countable P)]
  change Measure.map _ _ = Measure.map _ _
  congr 1
  funext x i
  let H := geometricEdgeHorizontal q (n+1)
  let Q := geometricEdgeVertical q (n+1)
  let L := geometricBoundaryTilt q rL (n+1)
  let R := geometricBoundaryTilt q rR (n+1)
  let μ := geometricBoundaryMean q
  have hH : 0 < H := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
  have hK := hCut i
  change centeredExitBoundary q x.1 x.2 (a i) =
    centeredBoundaryInterpolation m H Q μ L R (boundaryPrefix hmn x.1) (boundaryPrefix hmn x.2)
      (exitTime q n (a i))
  cases h : a i with
  | inl j =>
    rw [h] at hK
    change ((gridBoundary x.1 (j.val + 1) : ℝ) - μ * ((j.val+1 : ℕ) : ℝ)) / Q =
      centeredBoundaryInterpolation _ _ _ _ _ _ _ _ (-((j.val : ℝ) + 1) / H)
    change j.val + 1 ≤ m at hK
    have he := centeredBoundaryInterpolation_eq_grid_left (k := j.val+1) (Q := Q) (lamR := R)
      hm hK hH (show 0 < L from geometricBoundaryTilt_pos hq h₁ rL (n+1)) μ
      (boundaryPrefix hmn x.1) (boundaryPrefix hmn x.2)
    rw [gridBoundary_prefix hmn hK] at he
    simpa only [Nat.cast_add, Nat.cast_one, neg_div] using he.symm
  | inr j =>
    rw [h] at hK
    change ((gridBoundary x.2 (j.val + 1) : ℝ) - μ * ((j.val+1 : ℕ) : ℝ)) / Q =
      centeredBoundaryInterpolation _ _ _ _ _ _ _ _ (((j.val : ℝ) + 1) / H)
    change j.val + 1 ≤ m at hK
    have he := centeredBoundaryInterpolation_eq_grid_right (k := j.val+1) (Q := Q) (lamL := L)
      hm hK hH (show 0 < R from geometricBoundaryTilt_pos hq h₁ rR (n+1)) μ
      (boundaryPrefix hmn x.1) (boundaryPrefix hmn x.2)
    rw [gridBoundary_prefix hmn hK] at he
    simpa only [Nat.cast_add, Nat.cast_one] using he.symm

end

end SixVertexJams.GeometricLPP
