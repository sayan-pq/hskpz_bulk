module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonizedIncrementL2
public import HalfSpaceKPZ.Polymer.OConnellYorSpatialInterpolation
public import HalfSpaceKPZ.Probability.WienerSymmetry

/-! # Reversal of the actual Poissonized coefficient on the affine grid -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Reverse time and reflect raw strip coordinates about the boundary
translation which sends a raw rank `j` to `L-j`. -/
@[expose] noncomputable def oyReversePoissonPoint (N : ℕ) (t : ℝ) (L : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.1+((L:ℝ)+1-2*(N:ℝ)^2+(N:ℝ)*t)/√(N:ℝ),t-z.2)

@[expose] noncomputable def oyReversePoissonPoints (N : ℕ) (t : ℝ) (L : ℤ) (m : ℕ)
    (z : Fin m → ℝ × ℝ) : Fin m → ℝ × ℝ :=
  permuteOrderedPoints (oyReversePoissonPoint N t L) Fin.revPerm z

theorem measurePreserving_oyReversePoissonPoint (N : ℕ) (t : ℝ) (L : ℤ) :
    MeasurePreserving (oyReversePoissonPoint N t L) volume volume := by
  let c := ((L:ℝ)+1-2*(N:ℝ)^2+(N:ℝ)*t)/√(N:ℝ)
  have h := (measurePreserving_spaceTimeTranslate c t).comp
    (measurePreserving_spaceReflect.comp measurePreserving_timeReflect)
  convert h using 1
  funext z
  exact Prod.ext rfl (by change t-z.2 = -z.2+t; ring)

theorem measurePreserving_oyReversePoissonPoints (N : ℕ) (t : ℝ) (L : ℤ) (m : ℕ) :
    MeasurePreserving (oyReversePoissonPoints N t L m) volume volume :=
  measurePreserving_permuteOrderedPoints (measurePreserving_oyReversePoissonPoint N t L) Fin.revPerm

private theorem ae_oyDiffusivePoint_avoid_strip_boundary {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ j : ℤ, (oyDiffusivePoint N z).1 ≠ (j:ℝ) := by
  have he : QuasiMeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      by rw [map_volume_oyDiffusivePoint hN]; exact Measure.smul_absolutelyContinuous⟩
  have h : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ j : ℤ, z.1 ≠ (j:ℝ) := by
    refine ae_all_iff.mpr fun (j : ℤ) ↦ ?_
    rw [ae_iff]
    simp only [not_ne_iff]
    rw [show {z : ℝ × ℝ | z.1 = (j:ℝ)} = {(j:ℝ)} ×ˢ (univ : Set ℝ) by ext z; simp]
    change ((volume : Measure ℝ).prod volume) _ = 0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  exact he.ae h

private theorem oyDiffusiveRank_reverse {N : ℕ} (hN : 0 < N) (t : ℝ) (L : ℤ) (z : ℝ × ℝ)
    (hz : ∀ j : ℤ, (oyDiffusivePoint N z).1 ≠ (j:ℝ)) :
    oyDiffusiveRank N (oyReversePoissonPoint N t L z).1 (oyReversePoissonPoint N t L z).2 =
      L-oyDiffusiveRank N z.1 z.2 := by
  let w := (oyDiffusivePoint N z).1
  let j := ⌊w⌋
  have hRoot := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have he : (oyDiffusivePoint N (oyReversePoissonPoint N t L z)).1 = (L:ℝ)+1-w := by
    dsimp only [w,oyDiffusivePoint,oyReversePoissonPoint]
    field_simp [hRoot]
    ring
  change ⌊(oyDiffusivePoint N (oyReversePoissonPoint N t L z)).1⌋ = L-j
  rw [he,Int.floor_eq_iff,Int.cast_sub]
  have hf₀ : (j:ℝ) < w := (Int.floor_le w).lt_of_ne (hz j).symm
  have hf₁ : w < (j:ℝ)+1 := Int.lt_floor_add_one w
  constructor <;> linarith

private theorem oyNoiseCutTimes_reverse (N : ℕ) (t : ℝ) (L : ℤ) {m : ℕ}
    (z : Fin m → ℝ × ℝ) (i : Fin (m+2)) :
    oyNoiseCutTimes t (oyReversePoissonPoints N t L m z) i = t-oyNoiseCutTimes t z i.rev := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [oyNoiseCutTimes_zero,Fin.rev_zero_eq_top,Fin.top_eq_last,oyNoiseCutTimes_last,sub_self]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.succ_last,Fin.rev_last,oyNoiseCutTimes_zero,oyNoiseCutTimes_last,sub_zero]
    · rw [Fin.rev_succ,Fin.rev_castSucc,Fin.castSucc_succ,oyNoiseCutTimes_internal,oyNoiseCutTimes_internal]
      rfl

/-- Reflected endpoints are the exact reflected ranks, represented by
their lattice points at the new times. -/
@[expose] noncomputable def oyReversedEndpoint (N : ℕ) (s q x : ℝ) (L : ℤ) : ℝ :=
  oyTerminalGridPoint N s (L-oyDiffusiveRank N x q)

private theorem oyNoiseCutRanks_reverse {N : ℕ} (hN : 0 < N) (t x y : ℝ) (L : ℤ)
    {m : ℕ} (z : Fin m → ℝ × ℝ) (hz : ∀ (i : Fin m) (j : ℤ), (oyDiffusivePoint N (z i)).1 ≠ (j:ℝ))
    (i : Fin (m+2)) :
    oyNoiseCutRanks N t (oyReversedEndpoint N 0 t y L) (oyReversedEndpoint N t 0 x L)
      (oyReversePoissonPoints N t L m z) i = L-oyNoiseCutRanks N t x y z i.rev := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [oyNoiseCutRanks_zero,Fin.rev_zero_eq_top,Fin.top_eq_last,oyNoiseCutRanks_last,
      oyReversedEndpoint,oyDiffusiveRank_oyTerminalGridPoint hN]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.succ_last,Fin.rev_last,oyNoiseCutRanks_zero,oyNoiseCutRanks_last,
        oyReversedEndpoint,oyDiffusiveRank_oyTerminalGridPoint hN]
    · rw [Fin.rev_succ,Fin.rev_castSucc,Fin.castSucc_succ,oyNoiseCutRanks_internal,oyNoiseCutRanks_internal]
      exact oyDiffusiveRank_reverse hN t L (z j.rev) (hz j.rev)

private theorem oyReversePoissonPoints_order_iff (N : ℕ) (t : ℝ) (L : ℤ) {m : ℕ} (z : Fin m → ℝ × ℝ) :
    Prod.snd ∘ oyReversePoissonPoints N t L m z ∈ oyJumpSimplex m 0 t ↔
      Prod.snd ∘ z ∈ oyJumpSimplex m 0 t := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_,fun i ↦ ?_⟩
    · have hlt := h.1 (Fin.rev_lt_rev.mpr hij)
      change t-(z j.rev.rev).2 < t-(z i.rev.rev).2 at hlt
      simp only [Fin.rev_rev] at hlt
      exact (sub_lt_sub_iff_left _).mp hlt
    · have hi := h.2 i.rev
      change 0 < t-(z i.rev.rev).2 ∧ t-(z i.rev.rev).2 < t at hi
      simp only [Fin.rev_rev] at hi
      change 0 < (z i).2 ∧ (z i).2 < t
      exact ⟨by linarith [hi.2],by linarith [hi.1]⟩
  · intro h
    refine ⟨fun i j hij ↦ ?_,fun i ↦ ?_⟩
    · have hlt := h.1 (Fin.rev_lt_rev.mpr hij)
      change t-(z i.rev).2 < t-(z j.rev).2
      exact sub_lt_sub_left hlt t
    · have hi := h.2 i.rev
      change 0 < (z i.rev).2 ∧ (z i.rev).2 < t at hi
      change 0 < t-(z i.rev).2 ∧ t-(z i.rev).2 < t
      exact ⟨by linarith [hi.2],by linarith [hi.1]⟩

/-- Almost every fixed-order coefficient is exactly the reverse of the
coefficient with the two endpoints exchanged and their ranks reflected. -/
theorem ae_oyPoissonizedOrderCoefficient_reverse {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (x y : ℝ) (L : ℤ) (hY : 0 ≤ oyDiffusiveRank N y t)
    (hYX : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0) (hX : oyDiffusiveRank N x 0 ≤ L) (m : ℕ) :
    oyPoissonizedOrderCoefficient N m t x y =ᵐ[(volume : Measure (Fin m → ℝ × ℝ))]
      oyPoissonizedOrderCoefficient N m t (oyReversedEndpoint N 0 t y L) (oyReversedEndpoint N t 0 x L) ∘
        oyReversePoissonPoints N t L m := by
  let X := oyReversedEndpoint N 0 t y L
  let Y := oyReversedEndpoint N t 0 x L
  let R := oyReversePoissonPoints N t L m
  have hStrip : ∀ᵐ z ∂(volume : Measure (Fin m → ℝ × ℝ)),
      ∀ (i : Fin m) (j : ℤ), (oyDiffusivePoint N (z i)).1 ≠ (j:ℝ) := by
    exact ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin m ↦ (volume : Measure (ℝ × ℝ))) i).ae (ae_oyDiffusivePoint_avoid_strip_boundary hN)
  have hY' : 0 ≤ oyDiffusiveRank N Y t := by
    rw [show oyDiffusiveRank N Y t = L-oyDiffusiveRank N x 0 from oyDiffusiveRank_oyTerminalGridPoint hN t _]
    omega
  have hYX' : oyDiffusiveRank N Y t ≤ oyDiffusiveRank N X 0 := by
    rw [show oyDiffusiveRank N Y t = L-oyDiffusiveRank N x 0 from oyDiffusiveRank_oyTerminalGridPoint hN t _,
      show oyDiffusiveRank N X 0 = L-oyDiffusiveRank N y t from oyDiffusiveRank_oyTerminalGridPoint hN 0 _]
    omega
  filter_upwards [hStrip] with z hz
  change oyPoissonizedOrderCoefficient N m t x y z = oyPoissonizedOrderCoefficient N m t X Y (R z)
  have hOrder := oyReversePoissonPoints_order_iff N t L z
  by_cases hO : Prod.snd ∘ z ∈ oyJumpSimplex m 0 t
  · have hO' := hOrder.mpr hO
    rw [oyPoissonizedOrderCoefficient_eq_product N m ht hO.1 hO.2 hY hYX,
      oyPoissonizedOrderCoefficient_eq_product N m ht hO'.1 hO'.2 hY' hYX']
    conv_lhs => rw [← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun j _ ↦ ?_
    have hGap : oyNoiseGaps t (R z) j = oyNoiseGaps t z j.rev := by
      simp only [oyNoiseGaps,R,oyNoiseCutTimes_reverse,Fin.rev_succ,Fin.rev_castSucc]
      ring
    have hRank : oyNoiseRankDrops N t X Y (R z) j = oyNoiseRankDrops N t x y z j.rev := by
      simp only [oyNoiseRankDrops,X,Y,R,oyNoiseCutRanks_reverse hN t x y L z hz,Fin.rev_succ,Fin.rev_castSucc]
      ring
    change √(N:ℝ)*oyPoissonAtom ((N:ℝ)*oyNoiseGaps t z j.rev).toNNReal (oyNoiseRankDrops N t x y z j.rev) =
      √(N:ℝ)*oyPoissonAtom ((N:ℝ)*oyNoiseGaps t (R z) j).toNNReal (oyNoiseRankDrops N t X Y (R z) j)
    rw [hGap,hRank]
  · simp only [oyPoissonizedOrderCoefficient,
      oyRescaledInteriorOrderCoefficient_eq_zero_of_time N t x y z hO,
      oyRescaledInteriorOrderCoefficient_eq_zero_of_time N t X Y (R z) (fun h ↦ hO (hOrder.mp h)),mul_zero]

private theorem oyReversePoissonPoints_preserves_order (N : ℕ) (t : ℝ) (L : ℤ) (m : ℕ) :
    oyReversePoissonPoints N t L m ⁻¹' orderedSimplex m ⊆ orderedSimplex m := by
  intro z hz i j hij
  have h := (show oyReversePoissonPoints N t L m z ∈ orderedSimplex m from hz) (Fin.rev_lt_rev.mpr hij)
  change t-(z j.rev.rev).2 < t-(z i.rev.rev).2 at h
  simp only [Fin.rev_rev] at h
  exact (sub_lt_sub_iff_left _).mp h

private theorem orderedWienerCoefficient_oyPoissonizedWickPartitionL2_reverse {N : ℕ}
    (hN : 0 < N) {t : ℝ} (ht : 0 < t) (x y : ℝ) (L : ℤ) (hY : 0 ≤ oyDiffusiveRank N y t)
    (hYX : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0) (hX : oyDiffusiveRank N x 0 ≤ L) (m : ℕ) :
    orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x y) =
      permuteOrderedWienerTests (measurePreserving_oyReversePoissonPoint N t L) Fin.revPerm
        (oyReversePoissonPoints_preserves_order N t L m)
        (orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t
          (oyReversedEndpoint N 0 t y L) (oyReversedEndpoint N t 0 x L))) := by
  let X := oyReversedEndpoint N 0 t y L
  let Y := oyReversedEndpoint N t 0 x L
  let R := oyReversePoissonPoints N t L m
  let he := measurePreserving_oyReversePoissonPoint N t L
  let hs := oyReversePoissonPoints_preserves_order N t L m
  let A := orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t X Y)
  apply Subtype.ext
  apply Lp.ext
  have hAE := ae_orderedWienerCoefficient_oyPoissonizedWickPartitionL2 hN ht X Y m
  refine (ae_orderedWienerCoefficient_oyPoissonizedWickPartitionL2 hN ht x y m).trans ?_
  refine (ae_oyPoissonizedOrderCoefficient_reverse hN ht x y L hY hYX hX m).trans ?_
  refine ((measurePreserving_oyReversePoissonPoints N t L m).quasiMeasurePreserving.ae_eq_comp hAE.symm).trans ?_
  exact (coeFn_permuteOrderedWienerTests he Fin.revPerm hs A).symm

/-- The initial-point difference has the same square-norm estimate as a
terminal-point difference. The reversal acts on both tests by a single
measure-preserving change of spacetime variables. -/
theorem exists_norm_sq_ordered_oyPoissonizedWickPartitionL2_initial_sub_le {t : ℝ} (ht : 0 < t) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (N m : ℕ), 0 < N → ∀ (x w y : ℝ),
      0 ≤ oyDiffusiveRank N y t → oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0 →
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N w 0 →
      ‖orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x y)-
        orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t w y)‖^2 ≤
          D*C^m*√(|(oyDiffusiveRank N x 0:ℝ)-(oyDiffusiveRank N w 0:ℝ)|/√(N:ℝ))*
            timeGapIntegral (1/4) (List.replicate m (1/2)) t := by
  obtain ⟨C,D,hC,hD,hBound⟩ := exists_norm_sq_ordered_oyPoissonizedWickPartitionL2_sub_le ht
  refine ⟨C,D,hC,hD,?_⟩
  intro N m hN x w y hY hX hW
  let L := max (oyDiffusiveRank N x 0) (oyDiffusiveRank N w 0)
  let X := oyReversedEndpoint N 0 t y L
  let Y := oyReversedEndpoint N t 0 x L
  let V := oyReversedEndpoint N t 0 w L
  have hx : oyDiffusiveRank N x 0 ≤ L := le_max_left _ _
  have hw : oyDiffusiveRank N w 0 ≤ L := le_max_right _ _
  have h₀ : oyDiffusiveRank N X 0 = L-oyDiffusiveRank N y t := oyDiffusiveRank_oyTerminalGridPoint hN 0 _
  have h₁ : oyDiffusiveRank N Y t = L-oyDiffusiveRank N x 0 := oyDiffusiveRank_oyTerminalGridPoint hN t _
  have h₂ : oyDiffusiveRank N V t = L-oyDiffusiveRank N w 0 := oyDiffusiveRank_oyTerminalGridPoint hN t _
  let T : OrderedWienerTests m →ₗᵢ[ℝ] OrderedWienerTests m :=
    permuteOrderedWienerTests (measurePreserving_oyReversePoissonPoint N t L) Fin.revPerm
      (oyReversePoissonPoints_preserves_order N t L m)
  rw [orderedWienerCoefficient_oyPoissonizedWickPartitionL2_reverse hN ht x y L hY hX hx m,
    orderedWienerCoefficient_oyPoissonizedWickPartitionL2_reverse hN ht w y L hY hW hw m]
  change ‖T _-T _‖^2 ≤ _
  rw [← map_sub,T.norm_map]
  have hB := hBound N m hN X Y V (by rw [h₁]; omega) (by rw [h₂]; omega)
    (by rw [h₀,h₁]; omega) (by rw [h₀,h₂]; omega)
  have hDrop : (oyDiffusiveRank N Y t:ℝ)-(oyDiffusiveRank N V t:ℝ) =
      (oyDiffusiveRank N w 0:ℝ)-(oyDiffusiveRank N x 0:ℝ) := by rw [h₁,h₂]; push_cast; ring
  rw [hDrop,abs_sub_comm (oyDiffusiveRank N w 0:ℝ) (oyDiffusiveRank N x 0:ℝ)] at hB
  exact hB

/-- The normalized Brownian polymer satisfies the same quarter-Hölder
moment bound when the source rank changes. -/
theorem exists_lp_oyPoissonizedWickPartitionL2_initial_increment {t : ℝ} (ht : 0 < t) (p : ℕ) (hp : p ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 0 < N → ∀ (x w y : ℝ),
      0 ≤ oyDiffusiveRank N y t → oyDiffusiveRank N y t < oyDiffusiveRank N x 0 →
      oyDiffusiveRank N y t < oyDiffusiveRank N w 0 →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
        (oyPoissonizedWickPartitionL2 N t x y) (oyPoissonizedWickPartitionL2 N t w y)
        (B*(|(oyDiffusiveRank N x 0:ℝ)-(oyDiffusiveRank N w 0:ℝ)|/√(N:ℝ))^(1/4:ℝ)) := by
  obtain ⟨C,D,hC,hD,hS⟩ := exists_norm_sq_ordered_oyPoissonizedWickPartitionL2_initial_sub_le ht
  obtain ⟨B,hB,hLift⟩ := exists_lp_oyPoissonizedWickPartitionL2_increment_of_coeffBounds ht p hp hC hD
  refine ⟨B,hB,fun N hN x w y hY hX hW ↦ ?_⟩
  exact hLift N hN x y w y _ (by positivity) hX hW (fun n ↦ hS N n hN x w y hY hX.le hW.le)

end HalfSpaceKPZ.Polymer
