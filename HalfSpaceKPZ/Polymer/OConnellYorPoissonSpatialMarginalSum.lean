module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialMarginals
public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingTimeCut

/-! # Exact discrete sums of the integrated Poisson cylinder cells -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The positive-drift ceiling cell occupied by one lattice level. -/
@[expose] def oyPoissonSpatialCell (N : ℕ) (s : ℝ) (l : ℤ) : Set ℝ :=
  Ioc (((l:ℝ)-1-(N:ℝ)*s)/√(N:ℝ)) (((l:ℝ)-(N:ℝ)*s)/√(N:ℝ))

theorem mem_oyPoissonSpatialCell_iff {N : ℕ} (hN : 0 < N) (s z : ℝ) (l : ℤ) :
    z ∈ oyPoissonSpatialCell N s l ↔ oyPoissonSpatialGridRank N s z = l := by
  have hs : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [oyPoissonSpatialCell,Set.mem_Ioc,oyPoissonSpatialGridRank,Int.ceil_eq_iff,
    div_lt_iff₀ hs,le_div_iff₀ hs]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem volume_oyPoissonSpatialCell (N : ℕ) (s : ℝ) (l : ℤ) :
    volume (oyPoissonSpatialCell N s l) = ENNReal.ofReal (√(N:ℝ))⁻¹ := by
  rw [oyPoissonSpatialCell,Real.volume_Ioc,← sub_div]
  congr 1
  rw [inv_eq_one_div]
  congr 1
  ring

private theorem oyPoissonNonintersectingBridgeCylinderMass_eq_zero_of_unbounded
    {m r L N k : ℕ} {t : ℝ} {u : Fin (r+1) → ℝ} (hN : 0 < N)
    (hu : StrictMono u) (hT : u (Fin.last r) < t)
    (hk : ∀ i : Fin m, (oyConsecutiveParticleConfiguration m k).level i ≤ L)
    (c : Fin (r+1) → OYParticleConfiguration m)
    (hc : ¬ ∀ j i, (c j).level i ≤ L) :
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
      (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) c = 0 := by
  by_contra hNZ
  have hN' : 0 < (N:ℝ≥0) := by exact_mod_cast hN
  have hn : (∏ j : Fin r, oyPoissonNonintersectingTransition (N:ℝ≥0) (u j.succ-u j.castSucc)
        (c j.castSucc) (c j.succ)) ≠ 0 := by
    intro h
    exact hNZ (by simp [oyPoissonNonintersectingBridgeCylinderMass,h])
  have hMid (j : Fin r) (i : Fin m) : (c j.castSucc).level i ≤ (c j.succ).level i := by
    have hNN := oyPoissonNonintersectingTransition_nonneg (N:ℝ≥0)
      (hu j.castSucc_lt_succ).le (c j.castSucc) (c j.succ)
    have hNE := (Finset.prod_ne_zero_iff.mp hn) j (mem_univ j)
    exact (oyPoissonNonintersectingTransition_pos_iff hN' (hu j.castSucc_lt_succ) _ _).mp
      (lt_of_le_of_ne hNN hNE.symm) i
  have hOut (i : Fin m) : (c (Fin.last r)).level i ≤ (oyConsecutiveParticleConfiguration m k).level i := by
    have hNN := oyPoissonNonintersectingTransition_nonneg (N:ℝ≥0) hT.le
      (c (Fin.last r)) (oyConsecutiveParticleConfiguration m k)
    have hNE : oyPoissonNonintersectingTransition (N:ℝ≥0) (t-u (Fin.last r))
        (c (Fin.last r)) (oyConsecutiveParticleConfiguration m k) ≠ 0 := by
      intro h
      exact hNZ (by simp [oyPoissonNonintersectingBridgeCylinderMass,h])
    exact (oyPoissonNonintersectingTransition_pos_iff hN' hT _ _).mp (lt_of_le_of_ne hNN hNE.symm) i
  apply hc
  intro j i
  have hm : Monotone (fun a : Fin (r+1) ↦ (c a).level i) :=
    Fin.monotone_iff_le_succ.mpr (fun j ↦ hMid j i)
  exact (hm (Fin.le_last j)).trans ((hOut i).trans (hk i))

private def oyPoissonUnusedCoordinateCell {m r : ℕ} (N : ℕ) (u : Fin (r+1) → ℝ)
    (i : Fin (r+1) → Fin (m+1)) (c : Fin (r+1) → OYParticleConfiguration (m+1)) :
    Set (Fin (r+1) → Fin m → ℝ) :=
  Set.univ.pi (fun j ↦ Set.univ.pi
    (fun l ↦ oyPoissonSpatialCell N (u j) ((c j).level ((i j).succAbove l))))

private theorem measurableSet_oyPoissonUnusedCoordinateCell {m r : ℕ} (N : ℕ)
    (u : Fin (r+1) → ℝ) (i : Fin (r+1) → Fin (m+1))
    (c : Fin (r+1) → OYParticleConfiguration (m+1)) :
    MeasurableSet (oyPoissonUnusedCoordinateCell N u i c) :=
  MeasurableSet.univ_pi (fun _ ↦ MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc))

private theorem volume_oyPoissonUnusedCoordinateCell {m r : ℕ} (N : ℕ)
    (u : Fin (r+1) → ℝ) (i : Fin (r+1) → Fin (m+1))
    (c : Fin (r+1) → OYParticleConfiguration (m+1)) :
    volume (oyPoissonUnusedCoordinateCell N u i c) =
      ENNReal.ofReal ((√(N:ℝ))⁻¹ ^ (m*(r+1))) := by
  unfold oyPoissonUnusedCoordinateCell
  rw [volume_pi,Measure.pi_pi]
  simp_rw [volume_pi,Measure.pi_pi,volume_oyPoissonSpatialCell]
  rw [Fin.prod_const,Fin.prod_const,← pow_mul,← ENNReal.ofReal_pow (by positivity)]

private theorem match_oyPoissonInsertedGrid_iff {m r N : ℕ} (hN : 0 < N)
    (u : Fin (r+1) → ℝ) (i : Fin (r+1) → Fin (m+1))
    (c : Fin (r+1) → OYParticleConfiguration (m+1))
    (y : Fin (r+1) → ℝ) (v : Fin (r+1) → Fin m → ℝ) :
    (∀ j l, oyPoissonSpatialGridRank N (u j) (oyInsertCutCoordinates i y v j l) = ((c j).level l:ℤ)) ↔
      (∀ j, oyPoissonSpatialGridRank N (u j) (y j) = ((c j).level (i j):ℤ)) ∧
        v ∈ oyPoissonUnusedCoordinateCell N u i c := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_,?_⟩
    · simpa only [oyInsertCutCoordinates,Fin.insertNth_apply_same] using h j (i j)
    · intro j _ l _
      apply (mem_oyPoissonSpatialCell_iff hN _ _ _).2
      simpa only [oyInsertCutCoordinates,Fin.insertNth_apply_succAbove] using h j ((i j).succAbove l)
  · rintro ⟨hs,hv⟩ j l
    refine Fin.succAboveCases (i := i j) ?_ (fun p ↦ ?_) l
    · simpa only [oyInsertCutCoordinates,Fin.insertNth_apply_same] using hs j
    · simpa only [oyInsertCutCoordinates,Fin.insertNth_apply_succAbove] using
        (mem_oyPoissonSpatialCell_iff hN _ _ _).1 (hv j (Set.mem_univ j) p (Set.mem_univ p))

private theorem oyPoissonGridMass_eq_sum {m r N k L : ℕ} (hN : 0 < N)
    (u : Fin (r+1) → ℝ) (hu : StrictMono u) {t : ℝ} (hT : u (Fin.last r) < t)
    (hk : ∀ i : Fin m, (oyConsecutiveParticleConfiguration m k).level i ≤ L)
    (a : Fin (r+1) → Fin m → ℤ) :
    oyPoissonGridMass N k u t a =
      ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
        if ∀ j i, a j i = ((c j).val.level i:ℤ) then
          (√(N:ℝ))^(m*(r+1)) * oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
            (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) (fun j ↦ (c j).val)
        else 0 := by
  classical
  unfold oyPoissonGridMass
  split
  · rename_i ha
    let d (j : Fin (r+1)) : OYParticleConfiguration m := ⟨fun i ↦ (a j i).toNat,ha.2 j⟩
    have hd (j : Fin (r+1)) (i : Fin m) : a j i = ((d j).level i:ℤ) := (Int.toNat_of_nonneg (ha.1 j i)).symm
    have hUnique {c : Fin (r+1) → ↥(oyBoundedConfigurations m L)}
        (hc : ∀ j i, a j i = ((c j).val.level i:ℤ)) : ∀ j, (c j).val = d j := by
      intro j
      ext i
      exact_mod_cast (hc j i).symm.trans (hd j i)
    by_cases hBound : ∀ j i, (d j).level i ≤ L
    · let c₀ (j : Fin (r+1)) : ↥(oyBoundedConfigurations m L) :=
        ⟨d j, mem_oyBoundedConfigurations.mpr (hBound j)⟩
      rw [Finset.sum_eq_single c₀]
      · rw [ite_eq_left hd]
      · intro c _ hc
        apply ite_eq_right
        intro hm
        exact hc (funext (fun j ↦ Subtype.ext (hUnique hm j)))
      · simp
    · trans 0
      · change (√(N:ℝ))^(m*(r+1)) * oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
          (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) d = 0
        rw [oyPoissonNonintersectingBridgeCylinderMass_eq_zero_of_unbounded hN hu hT hk d hBound,mul_zero]
      · symm
        apply Finset.sum_eq_zero
        intro c _
        apply ite_eq_right
        intro hm
        apply hBound
        intro j i
        exact hUnique hm j ▸ (mem_oyBoundedConfigurations.mp (c j).property i)
  · rename_i ha
    symm
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    intro hm
    apply ha
    refine ⟨?_,?_⟩
    · intro j i
      rw [hm]
      exact Int.natCast_nonneg _
    · intro j
      have he (i : Fin m) : (a j i).toNat = (c j).val.level i := by simp only [hm,Int.toNat_natCast]
      simpa only [he] using (c j).val.strictMono

/-- Integrating the unused coordinates recovers the finite lattice marginal
with one diffusive mass factor per retained coordinate. -/
theorem integral_oyPoissonCylinderStepDensity_insertCutCoordinates_eq_sum {m r N k L : ℕ}
    (hN : 0 < N) (u : Fin (r+1) → ℝ) (hu : StrictMono u) {t : ℝ}
    (hT : u (Fin.last r) < t)
    (hk : ∀ i : Fin (m+1), (oyConsecutiveParticleConfiguration (m+1) k).level i ≤ L)
    (i : Fin (r+1) → Fin (m+1)) (y : Fin (r+1) → ℝ) :
    (∫ v, oyPoissonCylinderStepDensity N k u t (oyInsertCutCoordinates i y v)) =
      (√(N:ℝ))^(r+1) * ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations (m+1) L),
        if ∀ j, oyPoissonSpatialGridRank N (u j) (y j) = ((c j).val.level (i j):ℤ) then
          oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
            (oyConsecutiveParticleConfiguration (m+1) 0) (oyConsecutiveParticleConfiguration (m+1) k)
            (fun j ↦ (c j).val)
        else 0 := by
  classical
  let X := Fin (r+1) → ↥(oyBoundedConfigurations (m+1) L)
  let B (c : X) := oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
    (oyConsecutiveParticleConfiguration (m+1) 0) (oyConsecutiveParticleConfiguration (m+1) k) (fun j ↦ (c j).val)
  let W (c : X) := if ∀ j, oyPoissonSpatialGridRank N (u j) (y j) = ((c j).val.level (i j):ℤ) then B c else 0
  let S (c : X) := oyPoissonUnusedCoordinateCell N u i (fun j ↦ (c j).val)
  let R := (√(N:ℝ))^((m+1)*(r+1))
  have hEq (v : Fin (r+1) → Fin m → ℝ) :
      oyPoissonCylinderStepDensity N k u t (oyInsertCutCoordinates i y v) =
        ∑ c : X, (S c).indicator (fun _ ↦ R*W c) v := by
    unfold oyPoissonCylinderStepDensity
    rw [oyPoissonGridMass_eq_sum hN u hu hT hk]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : v ∈ S c
    · rw [indicator_of_mem hc]
      simp only [match_oyPoissonInsertedGrid_iff hN u i (fun j ↦ (c j).val),
        show v ∈ oyPoissonUnusedCoordinateCell N u i (fun j ↦ (c j).val) from hc,
        and_true,R,W,B,mul_ite,mul_zero]
    · rw [indicator_of_notMem hc]
      simp only [match_oyPoissonInsertedGrid_iff hN u i (fun j ↦ (c j).val),
        show v ∉ oyPoissonUnusedCoordinateCell N u i (fun j ↦ (c j).val) from hc,
        and_false,ite_false]
  have hVol (c : X) : volume (S c) = ENNReal.ofReal ((√(N:ℝ))⁻¹ ^ (m*(r+1))) :=
    volume_oyPoissonUnusedCoordinateCell N u i _
  have hS (c : X) : MeasurableSet (S c) := measurableSet_oyPoissonUnusedCoordinateCell _ _ _ _
  have hI (c : X) : Integrable ((S c).indicator (fun _ ↦ R * W c)) := by
    rw [integrable_indicator_iff (hS c)]
    exact integrableOn_const (by rw [hVol]; exact ENNReal.ofReal_lt_top.ne)
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun c _ ↦ hI c),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_indicator (hS c),setIntegral_const,Measure.real,hVol,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  change (√(N:ℝ))⁻¹ ^ (m*(r+1))*((√(N:ℝ))^((m+1)*(r+1))*W c) = (√(N:ℝ))^(r+1)*W c
  have hP : (√(N:ℝ))^(m*(r+1)) ≠ 0 := by positivity
  rw [add_mul,one_mul,pow_add,inv_pow]
  field_simp [hP]

end HalfSpaceKPZ.Polymer
