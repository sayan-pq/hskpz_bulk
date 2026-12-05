module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonizedTimeGap
public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveHigherChaos
import HalfSpaceKPZ.Polymer.OConnellYorSpaceTimeProduct

/-! # Square-integral bounds for terminal increments of the discrete chaos -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The finite polymer in the normalization for which the deterministic
transition factor is the diffusive Poisson density. -/
@[expose] noncomputable def oyPoissonizedWickPartitionL2 (N : ℕ) (t x y : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  oyDiffusivePoissonMean N t x y • oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N)
    (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t

/-- The actual deterministic coefficients have the interior Poissonized
occupation density as a representative in `L²`. -/
theorem ae_orderedWienerCoefficient_oyPoissonizedWickPartitionL2 {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) (m : ℕ) :
    ⇑(orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x y)).val =ᵐ[
      (volume : Measure (Fin m → ℝ × ℝ))] oyPoissonizedOrderCoefficient N m t x y := by
  let b := (oyDiffusiveRank N y t).toNat
  let k := oyDiffusiveCount N 0 x t y
  let β := oyDiffusiveTemperature N
  let A := orderedWienerCoefficient m (oyRescaledWickPartitionL2 N β b k 0 t)
  let C := oyDiffusivePoissonMean N t x y
  have hAE : ⇑A.val =ᵐ[(volume : Measure (Fin m → ℝ × ℝ))] oyRescaledInteriorOrderCoefficient N m t x y :=
    (ae_orderedWienerCoefficient_oyRescaledWickPartitionL2 hN β b k m le_rfl ht).trans
      (ae_oyRescaledOrderMeanIndicator_eq_interior N m ht x y)
  unfold oyPoissonizedWickPartitionL2
  rw [map_smul]
  change ⇑(C • A.val) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul C A.val,hAE] with z hz ha
  rw [hz,Pi.smul_apply,smul_eq_mul,ha]
  rfl

private theorem oyDiffusivePoissonMean_nonneg (N : ℕ) (t x y : ℝ) :
    0 ≤ oyDiffusivePoissonMean N t x y := mul_nonneg (Real.sqrt_nonneg _) (oyPoissonAtom_nonneg ..)

private theorem oyPoissonizedOrderCoefficient_nonneg {m : ℕ} (N : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) : 0 ≤ oyPoissonizedOrderCoefficient N m t x y z :=
  mul_nonneg (oyDiffusivePoissonMean_nonneg ..) (oyRescaledInteriorOrderCoefficient_nonneg ..)

private theorem integrable_integral_oyPoissonizedOrderCoefficient_space {N m : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) {q : Fin m → ℝ} (hq : q ∈ oyJumpSimplex m 0 t) :
    Integrable (fun z : Fin m → ℝ ↦ oyPoissonizedOrderCoefficient N m t x y (fun j ↦ (z j,q j))) ∧
      (∫ z : Fin m → ℝ, oyPoissonizedOrderCoefficient N m t x y (fun j ↦ (z j,q j))) =
        oyDiffusivePoissonMean N t x y := by
  have h := integrable_integral_oyRescaledOrderMeanIndicator_space hN ht x y hq
  have hI (z : Fin m → ℝ) : ∀ j, ((z j,q j) : ℝ × ℝ).2 ∈ Ioo 0 t := hq.2
  simp_rw [oyPoissonizedOrderCoefficient,oyRescaledInteriorOrderCoefficient,ite_eq_left (hI _)]
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2,mul_one]⟩

/-- The square of the norm of each actual coefficient increment is bounded
by a common integrable time-gap factor and a half-power of the terminal
spatial displacement on the rescaled grid. -/
theorem exists_norm_sq_ordered_oyPoissonizedWickPartitionL2_sub_le {t : ℝ} (ht : 0 < t) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (N m : ℕ), 0 < N → ∀ (x y w : ℝ),
      0 ≤ oyDiffusiveRank N y t → 0 ≤ oyDiffusiveRank N w t →
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0 → oyDiffusiveRank N w t ≤ oyDiffusiveRank N x 0 →
      ‖orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x y)-
        orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x w)‖^2 ≤
          D*C^m*√(|(oyDiffusiveRank N y t:ℝ)-(oyDiffusiveRank N w t:ℝ)|/√(N:ℝ))*
            timeGapIntegral (1/4) (List.replicate m (1/2)) t := by
  obtain ⟨C,D,hC,hD,hBound⟩ := exists_oyPoissonizedOrderCoefficient_sub_le
  obtain ⟨B,hB,hMean⟩ := exists_diffusivePoissonAtom_le_inv_sqrt
  let M := 2*B/√t
  have hM : 0 < M := by positivity
  refine ⟨C,M*D,hC,mul_pos hM hD,?_⟩
  intro N m hN x y w hy hw hRy hRw
  let F := oyPoissonizedOrderCoefficient N m t x y
  let G := oyPoissonizedOrderCoefficient N m t x w
  let Z (p : (Fin m → ℝ) × (Fin m → ℝ)) (j : Fin m) := (p.1 j,p.2 j)
  let H (p : (Fin m → ℝ) × (Fin m → ℝ)) := (F (Z p)-G (Z p))^2
  let A := orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x y)
  let E := orderedWienerCoefficient m (oyPoissonizedWickPartitionL2 N t x w)
  let d := |(oyDiffusiveRank N y t:ℝ)-(oyDiffusiveRank N w t:ℝ)|/√(N:ℝ)
  let K := C^m*D*√d
  have hK : 0 ≤ K := by positivity
  have hAE : ⇑(A.val-E.val) =ᵐ[(volume : Measure (Fin m → ℝ × ℝ))] fun z ↦ F z-G z := by
    filter_upwards [Lp.coeFn_sub A.val E.val,ae_orderedWienerCoefficient_oyPoissonizedWickPartitionL2 hN ht x y m,
      ae_orderedWienerCoefficient_oyPoissonizedWickPartitionL2 hN ht x w m] with z hz hA hE
    rw [hz,Pi.sub_apply,show A.val z = _ from hA,show E.val z = _ from hE]
  have hLp : MemLp (fun z ↦ F z-G z) 2 volume := (Lp.memLp (A.val-E.val)).ae_eq hAE
  have hI : Integrable (fun z ↦ (F z-G z)^2) volume :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  have hZ : MeasurePreserving Z volume volume := measurePreserving_zipSpaceTime m
  have hImap : Integrable (fun z ↦ (F z-G z)^2) ((volume : Measure ((Fin m → ℝ) × (Fin m → ℝ))).map Z) := by
    rw [hZ.map_eq]
    exact hI
  have hInt : Integrable H volume := hImap.comp_measurable hZ.measurable
  have hEq : ‖A-E‖^2 = (∫ p, H p) := by
    change ‖A.val-E.val‖^2 = _
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ = ∫ z, (F z-G z)^2 := by
        apply integral_congr_ae
        filter_upwards [hAE] with z hz
        rw [Real.inner_apply,hz,pow_two]
      _ = ∫ p, H p := by
        have h := integral_map hZ.measurable.aemeasurable hImap.aestronglyMeasurable
        rw [hZ.map_eq] at h
        exact h
  let W := timeGapChain (1/4) m 0 t
  have hSections : ∀ᵐ q ∂(volume : Measure (Fin m → ℝ)),
      (∫ z : Fin m → ℝ, H (z,q)) ≤ (M*K)*W q := by
    change Integrable H ((volume : Measure (Fin m → ℝ)).prod volume) at hInt
    filter_upwards [hInt.prod_left_ae] with q hqI
    by_cases hq : q ∈ oyJumpSimplex m 0 t
    · have hFI := integrable_integral_oyPoissonizedOrderCoefficient_space hN ht x y hq
      have hGI := integrable_integral_oyPoissonizedOrderCoefficient_space hN ht x w hq
      have hAbs : (∫ z : Fin m → ℝ, |F (Z (z,q))-G (Z (z,q))|) ≤ M := by
        calc
          _ ≤ ∫ z : Fin m → ℝ, F (Z (z,q))+G (Z (z,q)) :=
            integral_mono (hFI.1.sub hGI.1).abs (hFI.1.add hGI.1) (fun z ↦ by
              exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (oyPoissonizedOrderCoefficient_nonneg ..),
                abs_of_nonneg (oyPoissonizedOrderCoefficient_nonneg ..)]))
          _ ≤ M := by
            rw [integral_add hFI.1 hGI.1,hFI.2,hGI.2]
            exact (add_le_add (hMean N t (Nat.cast_pos.mpr hN) ht _) (hMean N t (Nat.cast_pos.mpr hN) ht _)).trans_eq (by unfold M; ring)
      have hP (z : Fin m → ℝ) : |F (Z (z,q))-G (Z (z,q))| ≤ K*W q := by
        have h := hBound N m hN ht (z := Z (z,q)) hq.1 hq.2 hy hw hRy hRw
        have hwq := timeGapChain_quarter_eq_oyNoiseGapWeight ht (z := Z (z,q)) hq.1 hq.2
        exact h.trans_eq (congrArg (fun u ↦ K*u) hwq.symm)
      calc
        _ ≤ ∫ z : Fin m → ℝ, (K*W q)*|F (Z (z,q))-G (Z (z,q))| :=
          integral_mono hqI ((hFI.1.sub hGI.1).abs.const_mul _) (fun z ↦ by
            unfold H
            rw [← sq_abs,pow_two]
            exact mul_le_mul_of_nonneg_right (hP z) (abs_nonneg _))
        _ ≤ (M*K)*W q := by
          rw [integral_const_mul,show M*K*W q=(K*W q)*M by ring]
          exact mul_le_mul_of_nonneg_left hAbs (mul_nonneg hK (timeGapChain_nonneg ..))
    · have hZero (z : Fin m → ℝ) : H (z,q) = 0 := by
        have hy0 := oyRescaledInteriorOrderCoefficient_eq_zero_of_time N t x y (Z (z,q)) hq
        have hw0 := oyRescaledInteriorOrderCoefficient_eq_zero_of_time N t x w (Z (z,q)) hq
        simp only [H,F,G,oyPoissonizedOrderCoefficient,hy0,hw0,mul_zero,sub_self,zero_pow (by decide : 2 ≠ 0)]
      simp_rw [hZero,integral_zero]
      exact mul_nonneg (mul_nonneg hM.le hK) (timeGapChain_nonneg ..)
  have hW := integrable_timeGapChain (by norm_num : 0 < (1/4:ℝ)) m ht
  change Integrable H ((volume : Measure (Fin m → ℝ)).prod volume) at hInt
  change ‖A-E‖^2 ≤ _
  rw [hEq]
  change (∫ p, H p ∂(volume : Measure (Fin m → ℝ)).prod volume) ≤ _
  rw [integral_prod_symm H hInt]
  exact (integral_mono_ae hInt.integral_prod_right (hW.1.const_mul _) hSections).trans_eq (by
    rw [integral_const_mul,show (∫ q, W q) = _ from hW.2,sub_zero]
    unfold K
    ring)

end HalfSpaceKPZ.Polymer
