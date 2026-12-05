module

public import HalfSpaceKPZ.Polymer.TropicalRankThreePathReadout

/-! # Aligning marked Dyson observations with the actual chronological path -/

noncomputable section
public section

open Filter MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Convert descending upper coordinates to the increasing Dyson convention
and retain the corresponding hidden coordinates. -/
@[expose] def rankThreePathMarkedCoordinates (x : TropicalRankThreeCoordinates) :
    (Fin 3 → ℝ) × RankThreeHidden := (fun i ↦ x.1 i.rev,x.2.1 0,x.2.1 1,x.2.2)

theorem continuous_rankThreePathMarkedCoordinates : Continuous rankThreePathMarkedCoordinates :=
  (continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk
    (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))

/-- The deterministic corrections align the microscopic floor time and
level shifts of the exact Dyson observation. -/
@[expose] def rankThreePathMarkedCoordinates_correction (N : ℕ) (t : ℝ) :
    (Fin 3 → ℝ) × RankThreeHidden :=
  let c := (Real.sqrt (N:ℝ))⁻¹
  let Δ := c * (((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ)-(N:ℝ)*t)
  (fun i ↦ Δ+c*i.val,Δ,Δ,Δ)

private theorem tendsto_rankThreePathMarkedCoordinates_correction (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N ↦ rankThreePathMarkedCoordinates_correction N t) atTop (𝓝 0) := by
  let c (N : ℕ) := (Real.sqrt (N:ℝ))⁻¹
  let Δ (N : ℕ) := c N * (((⌊(N:ℝ)*t⌋ : ℤ).toNat:ℝ)-(N:ℝ)*t)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    apply squeeze_zero (fun _ ↦ abs_nonneg _) _ hc
    intro N
    have he := rankThreeFloorTimeCentering_error N ht
    simpa only [Δ,c,abs_mul,abs_sub_comm] using he
  have hU : Tendsto (fun N ↦ fun i : Fin 3 ↦ Δ N+c N*i.val) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Pi.zero_apply,zero_mul,add_zero] using hΔ.add (hc.mul_const (i.val:ℝ))
  exact hU.prodMk_nhds (hΔ.prodMk_nhds (hΔ.prodMk_nhds hΔ))

/-- Weak convergence of the actual ranked paths gives the joint marked
Dyson readout on any finite grid, including its microscopic corrections. -/
theorem tendsto_tropicalRankThreePathLaw_markedFloorGrid {J : Type*} [Fintype J]
    {ρ : ℕ → ProbabilityMeasure C(ℝ,TropicalRankThreeCoordinates)}
    {ρ₀ : ProbabilityMeasure C(ℝ,TropicalRankThreeCoordinates)}
    (hρ : Tendsto ρ atTop (𝓝 ρ₀)) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    Tendsto (fun N : ℕ ↦ (ρ N).map (fun f j ↦
      rankThreePathMarkedCoordinates (f (rankThreeFloorEdge N (t j))) +
        rankThreePathMarkedCoordinates_correction N (t j))) atTop
      (𝓝 (ρ₀.map (fun f j ↦ rankThreePathMarkedCoordinates (f (t j))))) := by
  let E := C(ℝ,TropicalRankThreeCoordinates)
  let F (N : ℕ) (f : E) (j : J) := rankThreePathMarkedCoordinates (f (rankThreeFloorEdge N (t j))) +
    rankThreePathMarkedCoordinates_correction N (t j)
  let G (f : E) (j : J) := rankThreePathMarkedCoordinates (f (t j))
  have mF (N : ℕ) : Measurable (F N) := Measurable.of_eval fun j ↦
    (continuous_rankThreePathMarkedCoordinates.measurable.comp (ContinuousMap.measurable_eval _)).add measurable_const
  have mG : Measurable G := Measurable.of_eval fun j ↦
    continuous_rankThreePathMarkedCoordinates.measurable.comp (ContinuousMap.measurable_eval _)
  apply tendsto_probabilityMeasure_map_of_ae_varying_continuous hρ F G mF mG
  apply ae_of_all
  intro f
  apply tendsto_pi_nhds.mpr
  intro j
  have hd : Tendsto (fun N : ℕ ↦ rankThreeFloorEdge N (t j)) atTop (𝓝 (t j)) :=
    tendsto_poissonGrid_floor_div (t j) (ht j)
  have hEval : Tendsto (fun p : ℕ × E ↦ p.2 (rankThreeFloorEdge p.1 (t j)))
      (atTop ×ˢ 𝓝 f) (𝓝 (f (t j))) :=
    continuous_eval.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds (hd.comp tendsto_fst))
  have hA := continuous_rankThreePathMarkedCoordinates.continuousAt.tendsto.comp hEval
  have hB := (tendsto_rankThreePathMarkedCoordinates_correction (t j) (ht j)).comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ × E → ℕ) (atTop ×ˢ 𝓝 f) atTop)
  simpa only [F,G,Function.comp_apply,add_zero] using hA.add hB

private theorem rankThreeInsertWord_upper_le (x : RankThreeIntegralArray) (l : List (Fin 3))
    (i : Fin 3) : x.upper i ≤ (rankThreeInsertWord x l).upper i := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [rankThreeInsertWord]
    refine le_trans ?_ (ih (x.insert a).1)
    rw [RankThreeIntegralArray.insert_upper]
    split_ifs <;> omega

/-- At a physical time, the corrected chronological path reads exactly
its centered Dyson levels and the scaled hidden coordinates on the floor grid. -/
theorem tropicalRankThreePackedPath_chronological_markedFloorEdge {N m : ℕ} (hN : 0 < N)
    (ω : ℕ → RankThreeWord) (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (hx₀ : ∀ i : Fin 3, 0 ≤ x.upper i.rev+(i.val:ℤ))
    (t : ℝ) (hk : (⌊(N:ℝ)*t⌋ : ℤ).toNat ≤ m) :
    let c := (Real.sqrt (N:ℝ))⁻¹
    let q := rankThreeInsertWord x (rankThreeChronologicalLetters ω (⌊(N:ℝ)*t⌋ : ℤ).toNat)
    rankThreePathMarkedCoordinates (tropicalRankThreePackedPath
      ((tropicalRankThreeAffineState c 0 x.toTropicalState).coordinates,
        rankThreeCenteredChronologicalDriver N m ω) (rankThreeFloorEdge N t)) +
        rankThreePathMarkedCoordinates_correction N t =
      (fun i ↦ ((rankThreeUpperParticleLevels q i:ℝ)-(N:ℝ)*t)*c,
        rankThreeAffineHidden c (-(N:ℝ)*t*c) q) := by
  dsimp only
  rw [tropicalRankThreePackedPath_chronological_floorEdge hN ω x hx 0 t hk]
  let q := rankThreeInsertWord x (rankThreeChronologicalLetters ω (⌊(N:ℝ)*t⌋ : ℤ).toNat)
  have hPos (i : Fin 3) : 0 ≤ q.upper i.rev+(i.val:ℤ) :=
    (hx₀ i).trans (add_le_add_left (rankThreeInsertWord_upper_le x _ i.rev) _)
  have hUpper (i : Fin 3) : q.toTropicalState.upper i = (q.upper i:ℝ) := by
    fin_cases i <;> rfl
  apply Prod.ext
  · funext i
    have he : ((rankThreeUpperParticleLevels q i:ℕ):ℝ) = (q.upper i.rev:ℝ)+i.val := by
      unfold rankThreeUpperParticleLevels
      exact_mod_cast Int.toNat_of_nonneg (hPos i)
    change _ = (((rankThreeUpperParticleLevels q i:ℕ):ℝ)-(N:ℝ)*t)*(Real.sqrt (N:ℝ))⁻¹
    rw [he]
    simp only [rankThreePathMarkedCoordinates,rankThreePathMarkedCoordinates_correction,
      TropicalRankThreeState.coordinates,tropicalRankThreeAffineState,Prod.fst_add,Pi.add_apply]
    change (Real.sqrt (N:ℝ))⁻¹ * q.toTropicalState.upper i.rev + _ + _ = _
    rw [hUpper]
    ring
  · simp [rankThreePathMarkedCoordinates,rankThreePathMarkedCoordinates_correction,
      TropicalRankThreeState.coordinates,tropicalRankThreeAffineState,
      RankThreeIntegralArray.toTropicalState,rankThreeAffineHidden,rankThreeAffineCoordinate]
    constructor
    · ring
    · constructor <;> ring

end HalfSpaceKPZ.Polymer
