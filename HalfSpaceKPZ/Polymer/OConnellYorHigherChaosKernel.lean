module

public import HalfSpaceKPZ.Polymer.OConnellYorRescaledOccupation
public import HalfSpaceKPZ.Probability.SHEChaos

/-! # Diffusive local limits for the actual ordered occupation kernels -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem sum_adjacent_sub {m : ℕ} (a : Fin (m+2) → ℝ) :
    (∑ i : Fin (m+1), (a i.succ-a i.castSucc)) = a (Fin.last (m+1))-a 0 := by
  have h₁ := Fin.sum_univ_succ a
  have h₂ := Fin.sum_univ_castSucc a
  rw [sum_sub_distrib]
  linarith

private theorem oyPathTimes_firstSplit {m : ℕ} (s t : ℝ) (a : Fin (m+1) → ℝ) :
    oyPathTimes s t a = Fin.cons s (oyPathTimes (a 0) t (a ∘ Fin.succ)) := by
  have h : a = Fin.cons (a 0) (a ∘ Fin.succ) := (Fin.cons_self_tail a).symm
  conv_lhs => rw [h]
  simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons]

/-- The usual recursive chain test is the product of the heat kernels
between successive endpoint and interior spacetime locations. -/
theorem kernelChain_eq_explicit_product {m : ℕ} {s t x y : ℝ}
    {z : Fin m → ℝ × ℝ} (hO : z ∈ orderedSimplex m)
    (hI : ∀ j, (z j).2 ∈ Ioo s t) :
    kernelChain fullChainKernel m (x,s) (y,t) z =
      ∏ i : Fin (m+1),
        heatKernel ((oyPathTimes s t (Prod.snd ∘ z) i.succ)-
          (oyPathTimes s t (Prod.snd ∘ z) i.castSucc)).toNNReal
          ((oyPathTimes x y (Prod.fst ∘ z) i.succ)-
            (oyPathTimes x y (Prod.fst ∘ z) i.castSucc)) := by
  induction m generalizing s x with
  | zero =>
    simp only [kernelChain,fullChainKernel,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,
      oyPathTimes,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ]
    change heatKernel (t-s).toNNReal (y-x) =
      heatKernel (Fin.snoc (Prod.snd ∘ z) (α := fun _ ↦ ℝ) t (Fin.last 0)-s).toNNReal
        (Fin.snoc (Prod.fst ∘ z) (α := fun _ ↦ ℝ) y (Fin.last 0)-x)
    simp only [Fin.snoc_last]
  | succ m ih =>
    have hO' : z ∘ Fin.succ ∈ orderedSimplex m := by
      intro i j hij
      exact hO (Fin.succ_lt_succ_iff.mpr hij)
    have hI' (j : Fin m) : ((z ∘ Fin.succ) j).2 ∈ Ioo (z 0).2 t :=
      ⟨hO (Fin.succ_pos j),(hI j.succ).2⟩
    rw [kernelChain,ite_eq_left (hI 0),ih hO' hI']
    conv_rhs => rw [oyPathTimes_firstSplit,oyPathTimes_firstSplit,Fin.prod_univ_succ]
    simp [fullChainKernel,oyPathTimes,Fin.castSucc_succ]
    exact Or.inl rfl

/-- The normalized limiting kernel is the full SHE chaos chain divided
by the heat kernel between the two endpoints. -/
@[expose] noncomputable def oyNormalizedSHEOrderKernel (m : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) : ℝ :=
  kernelChain fullChainKernel m (x,0) (y,t) z/heatKernel t.toNNReal (y-x)

/-- The finite coefficient with the endpoint time hyperplanes assigned
zero. This does not affect its spacetime `L²` class. -/
@[expose] noncomputable def oyRescaledInteriorOrderCoefficient (N m : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) : ℝ :=
  if ∀ i, (z i).2 ∈ Ioo 0 t then oyRescaledOrderMeanIndicator N m t x y z else 0

/-- At every fixed interior and ordered tuple, the rescaled occupation
mass tends to the normalized SHE product kernel. -/
theorem tendsto_oyRescaledOrderMeanIndicator {m : ℕ} {t x y : ℝ} (ht : 0 < t)
    (z : Fin m → ℝ × ℝ) (hO : z ∈ orderedSimplex m) (hI : ∀ j, (z j).2 ∈ Ioo 0 t) :
    Tendsto (fun N : ℕ ↦ oyRescaledOrderMeanIndicator N m t x y z) atTop
      (𝓝 (oyNormalizedSHEOrderKernel m t x y z)) := by
  let τ := oyNoiseCutTimes t z
  let w := oyNoiseCutSpaces x y z
  let ρ (N : ℕ) := oyNoiseCutRanks N t x y z
  let q (i : Fin (m+1)) := τ i.succ-τ i.castSucc
  let v (i : Fin (m+1)) := w i.castSucc-w i.succ
  let a (N : ℕ) := oyRankGapCounts (ρ N)
  have hτ : StrictMono τ := strictMono_oyNoiseCutTimes ht hO hI
  have hq (i : Fin (m+1)) : 0 < q i := sub_pos.mpr (hτ i.castSucc_lt_succ)
  have hSumQ : ∑ i, q i = t := by
    change ∑ i : Fin (m+1), (τ i.succ-τ i.castSucc) = _
    rw [sum_adjacent_sub,show τ (Fin.last (m+1)) = t from oyNoiseCutTimes_last t z,
      show τ 0 = 0 from oyNoiseCutTimes_zero t z,sub_zero]
  have hSumV : ∑ i, v i = x-y := by
    have h := sum_adjacent_sub w
    have h' : ∑ i : Fin (m+1), v i = -(∑ i : Fin (m+1), (w i.succ-w i.castSucc)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ ↦ by dsimp only [v]; ring
    rw [h',h,show w (Fin.last (m+1)) = y from oyNoiseCutSpaces_last x y z,
      show w 0 = x from oyNoiseCutSpaces_zero x y z]
    ring
  have hScale (i : Fin (m+1)) :
      (∀ᶠ N in atTop, ρ N i.succ < ρ N i.castSucc) ∧
      Tendsto (fun N : ℕ ↦ (a N i:ℝ)/N) atTop (𝓝 (q i)) ∧
      Tendsto (fun N : ℕ ↦ ((a N i:ℝ)-(N:ℝ)*q i)/√(N:ℝ)) atTop (𝓝 (v i)) :=
    oyDiffusiveCount_scaling (x := w i.castSucc) (y := w i.succ) (hτ i.castSucc_lt_succ)
  have hAnti : ∀ᶠ N in atTop, Antitone (ρ N) := by
    have hEv : ∀ᶠ N in atTop, ∀ i : Fin (m+1), ρ N i.succ < ρ N i.castSucc :=
      Filter.eventually_all.mpr (fun i ↦ (hScale i).1)
    exact hEv.mono fun _ hN ↦ Fin.antitone_iff_succ_le.mpr (fun i ↦ (hN i).le)
  have hTarget := tendsto_oyPoissonBridgeCountMass_diffusive m q v hq a
    (fun i ↦ (hScale i).2.1) (fun i ↦ (hScale i).2.2)
  dsimp only at hTarget
  rw [hSumQ,hSumV] at hTarget
  have hE : (∏ i, heatKernel (q i).toNNReal (v i)) / heatKernel t.toNNReal (x-y) =
      oyNormalizedSHEOrderKernel m t x y z := by
    rw [oyNormalizedSHEOrderKernel,kernelChain_eq_explicit_product hO hI,
      show x-y = -(y-x) by ring,heatKernel_neg]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    change heatKernel (q i).toNNReal (w i.castSucc-w i.succ) =
      heatKernel (q i).toNNReal (w i.succ-w i.castSucc)
    rw [show w i.castSucc-w i.succ = -(w i.succ-w i.castSucc) by ring,heatKernel_neg]
  rw [hE] at hTarget
  apply hTarget.congr'
  filter_upwards [hAnti,oyDiffusiveRank_eventually_nonneg y t] with N hA hB
  have hR : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0 := by
    simpa only [ρ,oyNoiseCutRanks_last,oyNoiseCutRanks_zero] using hA (Fin.zero_le (Fin.last (m+1)))
  have hFrac : (fun i ↦ (q i/t).toNNReal) = oyMultiCutFractions τ := by
    funext i
    dsimp only [oyMultiCutFractions,q]
    rw [show τ (Fin.last (m+1)) = t from oyNoiseCutTimes_last t z,
      show τ 0 = 0 from oyNoiseCutTimes_zero t z,sub_zero]
  have hD : ρ N 0-ρ N (Fin.last (m+1)) = (oyDiffusiveCount N 0 x t y:ℤ) := by
    dsimp only [ρ]
    rw [oyNoiseCutRanks_zero,oyNoiseCutRanks_last]
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr hR)).symm
  have hK := sum_oyRankGapCounts hA hD
  rw [oyRescaledOrderMeanIndicator_eq_multinomial N m ht hO hI hB hR,
    ite_eq_left hA,hFrac]
  congr 2

end HalfSpaceKPZ.Polymer
