module

public import HalfSpaceKPZ.Polymer.OConnellYorHigherChaosKernel
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonIncrement

/-! # Poissonization isolates the terminal spatial increment -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The deterministic point-to-point transition mass at the endpoint scale. -/
@[expose] noncomputable def oyDiffusivePoissonMean (N : ℕ) (t x y : ℝ) : ℝ :=
  √(N:ℝ)*oyPoissonAtom ((N:ℝ)*t).toNNReal (oyDiffusiveRank N x 0-oyDiffusiveRank N y t)

/-- Upon multiplying the annealed-normalized coefficient by its rescaled
central Poisson atom, each link is an unconditioned Poisson transition. -/
@[expose] noncomputable def oyPoissonizedOrderCoefficient (N m : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) : ℝ :=
  oyDiffusivePoissonMean N t x y*oyRescaledInteriorOrderCoefficient N m t x y z

/-- Interior positive gaps on the common spacetime grid. -/
@[expose] def oyNoiseGaps {m : ℕ} (t : ℝ) (z : Fin m → ℝ × ℝ) (i : Fin (m+1)) : ℝ :=
  oyNoiseCutTimes t z i.succ-oyNoiseCutTimes t z i.castSucc

/-- Signed changes of rank on successive links of an endpoint chain. -/
@[expose] noncomputable def oyNoiseRankDrops {m : ℕ} (N : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) (i : Fin (m+1)) : ℤ :=
  oyNoiseCutRanks N t x y z i.castSucc-oyNoiseCutRanks N t x y z i.succ

private theorem oyPoissonAtom_eq_of_nonneg (q : ℝ≥0) {n : ℤ} (hn : 0 ≤ n) :
    oyPoissonAtom q n = (poissonMeasure q).real {n.toNat} := by rw [oyPoissonAtom,ite_eq_left hn]

private theorem oyPoissonAtom_eq_zero_of_neg (q : ℝ≥0) {n : ℤ} (hn : n < 0) :
    oyPoissonAtom q n = 0 := by rw [oyPoissonAtom,ite_eq_right hn.not_ge]

/-- Exact product of unconditioned Poisson transition densities between the
successive ordered points, including any inadmissible negative rank drops. -/
theorem oyPoissonizedOrderCoefficient_eq_product (N m : ℕ) {t x y : ℝ}
    (ht : 0 < t) {z : Fin m → ℝ × ℝ} (hO : z ∈ orderedSimplex m)
    (hI : ∀ j, (z j).2 ∈ Ioo 0 t) (hBase : 0 ≤ oyDiffusiveRank N y t)
    (hRank : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0) :
    oyPoissonizedOrderCoefficient N m t x y z = ∏ j : Fin (m+1),
      √(N:ℝ)*oyPoissonAtom ((N:ℝ)*oyNoiseGaps t z j).toNNReal (oyNoiseRankDrops N t x y z j) := by
  let ρ := oyNoiseCutRanks N t x y z
  let τ := oyNoiseCutTimes t z
  let a := oyRankGapCounts ρ
  let k := oyDiffusiveCount N 0 x t y
  let r := oyMultiCutFractions τ
  let rate := ((N:ℝ)*t).toNNReal
  unfold oyPoissonizedOrderCoefficient oyRescaledInteriorOrderCoefficient
  rw [ite_eq_left hI,oyRescaledOrderMeanIndicator_eq_multinomial N m ht hO hI hBase hRank]
  by_cases hA : Antitone ρ
  · rw [ite_eq_left hA]
    have hD : ρ 0-ρ (Fin.last (m+1)) = (k:ℤ) := by
      simp only [ρ,oyNoiseCutRanks_zero,oyNoiseCutRanks_last]
      exact (Int.toNat_of_nonneg (sub_nonneg.mpr hRank)).symm
    have hCt := sum_oyRankGapCounts hA hD
    have hτ := strictMono_oyNoiseCutTimes ht hO hI
    have hSum : ∑ i, r i = 1 := sum_oyMultiCutFractions m τ hτ
    have he (j : Fin (m+1)) : ((N:ℝ)*oyNoiseGaps t z j).toNNReal = rate*r j := by
      have hGap : 0 ≤ oyNoiseGaps t z j := sub_nonneg.mpr (hτ j.castSucc_lt_succ).le
      apply NNReal.eq
      unfold rate r oyMultiCutFractions
      dsimp only [τ]
      rw [oyNoiseCutTimes_zero,oyNoiseCutTimes_last,sub_zero,NNReal.coe_mul,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hGap),
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) ht.le)]
      change _ = (N:ℝ)*t*((oyNoiseGaps t z j/t).toNNReal:ℝ)
      rw [Real.coe_toNNReal _ (div_nonneg hGap ht.le)]
      field_simp [ht.ne']
    have hP := oyPoissonBridgeCountMass_mul_poisson rate r a hSum hCt
    have hAtom (j : Fin (m+1)) :
        oyPoissonAtom (rate*r j) (oyNoiseRankDrops N t x y z j) =
          (poissonMeasure (rate*r j)).real {a j} :=
      oyPoissonAtom_eq_of_nonneg _ (sub_nonneg.mpr (hA j.castSucc_lt_succ.le))
    simp_rw [he,hAtom]
    change oyDiffusivePoissonMean N t x y*((√(N:ℝ))^m*oyPoissonBridgeCountMass k r a) =
      ∏ j : Fin (m+1), √(N:ℝ)*(poissonMeasure (rate*r j)).real {a j}
    rw [prod_mul_distrib,← hP,prod_const,card_univ,Fintype.card_fin,pow_succ,
      oyDiffusivePoissonMean,oyPoissonAtom_eq_of_nonneg _ (sub_nonneg.mpr hRank)]
    change √(N:ℝ)*(poissonMeasure rate).real {k}*((√(N:ℝ))^m*oyPoissonBridgeCountMass k r a) = _
    ring
  · rw [ite_eq_right hA,mul_zero]
    rw [Fin.antitone_iff_succ_le] at hA
    push Not at hA
    obtain ⟨j,hj⟩ := hA
    symm
    have hj' : oyNoiseRankDrops N t x y z j < 0 := sub_neg.mpr hj
    exact prod_eq_zero (mem_univ j) (by rw [oyPoissonAtom_eq_zero_of_neg _ hj',mul_zero])

private theorem oyNoiseCutRanks_eq_of_ne_last {m : ℕ} (N : ℕ) (t x y w : ℝ)
    (z : Fin m → ℝ × ℝ) (j : Fin (m+2)) (hj : j ≠ Fin.last (m+1)) :
    oyNoiseCutRanks N t x y z j = oyNoiseCutRanks N t x w z j := by
  revert hj
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · intro _; rw [oyNoiseCutRanks_zero,oyNoiseCutRanks_zero]
  · refine Fin.lastCases ?_ (fun i _ ↦ ?_) i
    · rw [Fin.succ_last]; exact fun h ↦ (h rfl).elim
    · rw [oyNoiseCutRanks_internal,oyNoiseCutRanks_internal]

/-- Changing the terminal spatial endpoint changes only the last factor.
The singular duration of that final link has exponent `-3/4`. -/
theorem exists_oyPoissonizedOrderCoefficient_sub_le :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (N m : ℕ), 0 < N → ∀ {t x y w : ℝ}, 0 < t →
      ∀ {z : Fin m → ℝ × ℝ}, z ∈ orderedSimplex m → (∀ j, (z j).2 ∈ Ioo 0 t) →
      0 ≤ oyDiffusiveRank N y t → 0 ≤ oyDiffusiveRank N w t →
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0 → oyDiffusiveRank N w t ≤ oyDiffusiveRank N x 0 →
      |oyPoissonizedOrderCoefficient N m t x y z-oyPoissonizedOrderCoefficient N m t x w z| ≤
        C^m*D*√(|(oyDiffusiveRank N y t:ℝ)-(oyDiffusiveRank N w t:ℝ)|/√(N:ℝ))*
          ((∏ j : Fin m, (√(oyNoiseGaps t z j.castSucc))⁻¹)*
            oyNoiseGaps t z (Fin.last m)^(-(3/4:ℝ))) := by
  obtain ⟨C,hC,hP⟩ := exists_diffusivePoissonAtom_le_inv_sqrt
  obtain ⟨D,hD,hR⟩ := exists_diffusivePoissonAtom_sub_le
  refine ⟨C,D,hC,hD,?_⟩
  intro N m hN t x y w ht z hO hI hy hw hRy hRw
  let Q (j : Fin (m+1)) := oyNoiseGaps t z j
  let P (v : ℝ) (j : Fin (m+1)) :=
    √(N:ℝ)*oyPoissonAtom ((N:ℝ)*Q j).toNNReal (oyNoiseRankDrops N t x v z j)
  have hQ (j : Fin (m+1)) : 0 < Q j :=
    sub_pos.mpr ((strictMono_oyNoiseCutTimes ht hO hI) j.castSucc_lt_succ)
  have hEq (j : Fin m) : P y j.castSucc = P w j.castSucc := by
    have hj : j.castSucc ≠ Fin.last m := ne_of_lt j.castSucc_lt_last
    unfold P oyNoiseRankDrops
    rw [oyNoiseCutRanks_eq_of_ne_last N t x y w z _ (ne_of_lt j.castSucc.castSucc_lt_last),
      oyNoiseCutRanks_eq_of_ne_last N t x y w z _ (by rw [← Fin.succ_last,ne_eq,Fin.succ_inj]; exact hj)]
  have hLast : |P y (Fin.last m)-P w (Fin.last m)| ≤
      D*√(|(oyDiffusiveRank N y t:ℝ)-(oyDiffusiveRank N w t:ℝ)|/√(N:ℝ))*Q (Fin.last m)^(-(3/4:ℝ)) := by
    have h := hR (N:ℝ) (Q (Fin.last m)) (Nat.cast_pos.mpr hN) (hQ _) (oyNoiseRankDrops N t x y z (Fin.last m))
      (oyNoiseRankDrops N t x w z (Fin.last m))
    have he : (oyNoiseRankDrops N t x y z (Fin.last m):ℝ)-(oyNoiseRankDrops N t x w z (Fin.last m):ℝ) =
        (oyDiffusiveRank N w t:ℝ)-(oyDiffusiveRank N y t:ℝ) := by
      unfold oyNoiseRankDrops
      rw [Fin.succ_last,oyNoiseCutRanks_last,oyNoiseCutRanks_last,
        oyNoiseCutRanks_eq_of_ne_last N t x y w z _ (ne_of_lt (Fin.last m).castSucc_lt_last)]
      push_cast
      ring
    rw [he,abs_sub_comm (oyDiffusiveRank N w t:ℝ) (oyDiffusiveRank N y t:ℝ)] at h
    exact h
  have hP₀ (j : Fin (m+1)) : 0 ≤ P w j := mul_nonneg (Real.sqrt_nonneg _) (oyPoissonAtom_nonneg ..)
  have hBound : (∏ j : Fin m, P w j.castSucc) ≤ C^m*(∏ j : Fin m, (√(Q j.castSucc))⁻¹) := by
    calc
      _ ≤ ∏ j : Fin m, C*(√(Q j.castSucc))⁻¹ := by
        apply prod_le_prod₀ (fun j _ ↦ hP₀ j.castSucc)
        intro j _
        simpa only [div_eq_mul_inv] using hP (N:ℝ) (Q j.castSucc) (Nat.cast_pos.mpr hN) (hQ _) _
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [oyPoissonizedOrderCoefficient_eq_product N m ht hO hI hy hRy,
    oyPoissonizedOrderCoefficient_eq_product N m ht hO hI hw hRw]
  change |(∏ j, P y j)-(∏ j, P w j)| ≤ _
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp_rw [hEq]
  have hPprod : 0 ≤ ∏ j : Fin m, P w j.castSucc := prod_nonneg fun j _ ↦ hP₀ j.castSucc
  rw [← mul_sub,abs_mul,abs_of_nonneg hPprod]
  refine (mul_le_mul hBound hLast (abs_nonneg _) (hPprod.trans hBound)).trans_eq ?_
  unfold Q
  ring

end HalfSpaceKPZ.Polymer
