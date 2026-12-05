module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveLimit
public import HalfSpaceKPZ.Polymer.OConnellYorLineGauge
import HalfSpaceKPZ.Polymer.OConnellYorPoissonLocalLimit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.Matrix

/-! # Fixed-endpoint diffusive convergence of the O'Connell–Yor determinant -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology Classical

namespace HalfSpaceKPZ.Polymer

/-- The lattice heat mass in the same fixed-time diffusive coordinates as
the Brownian polymer. -/
@[expose] def oyDiffusiveHeatMass (N : ℕ) (t x y : ℝ) : ℝ :=
  √(N:ℝ)*(poissonMeasure (((N:ℝ)*t).toNNReal)).real {oyDiffusiveCount N 0 x t y}

theorem tendsto_oyDiffusiveHeatMass {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun N ↦ oyDiffusiveHeatMass N t x y) atTop (𝓝 (heatKernel t.toNNReal (y-x))) := by
  obtain ⟨_,hR,hD⟩ := oyDiffusiveCount_scaling (x := x) (y := y) ht
  simp only [sub_zero] at hR hD
  have h := tendsto_sqrt_mul_poissonMeasure_real_singleton ht hR hD
  rw [show x-y = -(y-x) by ring,heatKernel_neg] at h
  exact h

/-- The heat-scaled partition on the common rescaled Brownian noise. -/
@[expose] def oyDiffusiveHeatScaledPartition (N : ℕ) (t x y : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  oyDiffusiveHeatMass N t x y *
    (oyPartition (oyDiffusiveTemperature N)
      (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)))
      (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t /
      (exp (t*(oyDiffusiveTemperature N)^2/2)*
        (t^(oyDiffusiveCount N 0 x t y)/((oyDiffusiveCount N 0 x t y).factorial:ℝ))))

private theorem aemeasurable_oyDiffusiveHeatScaledPartition (N : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    AEMeasurable (oyDiffusiveHeatScaledPartition N t x y) whiteNoiseLaw := by
  by_cases hN : 0 < N
  · apply AEMeasurable.const_mul
    have hAe := ae_oyRescaledWickPartitionL2_eq_normalized hN (oyDiffusiveTemperature N)
      (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) (s := 0) (t := t) le_rfl ht
    exact (Lp.aestronglyMeasurable _).aemeasurable.congr (by simpa only [sub_zero] using hAe)
  · have he : oyDiffusiveHeatScaledPartition N t x y = fun _ ↦ 0 := by
      have h0 : N = 0 := by omega
      subst N
      funext ω
      simp [oyDiffusiveHeatScaledPartition,oyDiffusiveHeatMass]
    rw [he]
    exact aemeasurable_const

/-- On a fixed finite endpoint grid, the determinant of the heat-scaled
Brownian partitions converges in probability to the determinant of the
actual continuous full-space SHE kernels at those endpoints. -/
theorem tendstoInMeasure_det_oyDiffusiveHeatScaledPartition {m : ℕ}
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t)
    (x y : Fin m → ℝ) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω ↦ (Matrix.of fun i j ↦ oyDiffusiveHeatScaledPartition N t (x i) (y j) ω).det) atTop
      (fun ω ↦ (Matrix.of fun i j ↦
        F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω).det) := by
  let I : Fin m × Fin m ≃ Fin (m*m) := finProdFinEquiv
  let S (i : Fin (m*m)) := x (I.symm i).1
  let T (j : Fin (m*m)) := y (I.symm j).2
  let A (N : ℕ) (i : Fin (m*m)) (ω : NoiseTests → ℝ) :=
    oyPartition (oyDiffusiveTemperature N) (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)))
      (oyDiffusiveRank N (T i) t).toNat (oyDiffusiveCount N 0 (S i) t (T i)) 0 t /
      (exp (t*(oyDiffusiveTemperature N)^2/2)*
        (t^(oyDiffusiveCount N 0 (S i) t (T i))/((oyDiffusiveCount N 0 (S i) t (T i)).factorial:ℝ)))
  let B (i : Fin (m*m)) (ω : NoiseTests → ℝ) :=
    F.kernel ⟨((S i,0),(T i,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω/heatKernel t.toNNReal (T i-S i)
  have hJoint : TendstoInMeasure whiteNoiseLaw (fun N ω i ↦ A N i ω) atTop (fun ω i ↦ B i ω) :=
    tendstoInMeasure_oyDiffusiveBrownianPartition_finiteEndpoints F (fun _ ↦ t) S T (fun _ ↦ ht)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N ↦ ?_)).2
  · intro ns hns
    obtain ⟨ns',hns',hAE⟩ := (hJoint.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns',hns',?_⟩
    filter_upwards [hAE] with ω hω
    have hEntries (i j : Fin m) :
        Tendsto (fun n ↦ oyDiffusiveHeatScaledPartition (ns (ns' n)) t (x i) (y j) ω) atTop
          (𝓝 (F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω)) := by
      have hA := (continuous_apply (I (i,j))).continuousAt.tendsto.comp hω
      have hM := (tendsto_oyDiffusiveHeatMass ht (x i) (y j)).comp (hns.tendsto_atTop.comp hns'.tendsto_atTop)
      have hH : heatKernel t.toNNReal (y j-x i) ≠ 0 :=
        (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _).ne'
      have hST₁ : S (I (i,j)) = x i := by simp [S]
      have hST₂ : T (I (i,j)) = y j := by simp [T]
      simp only [Function.comp_def,A,B,hST₁,hST₂] at hA
      have hCancel : heatKernel t.toNNReal (y j-x i) *
          (F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω /
            heatKernel t.toNNReal (y j-x i)) =
          F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω := by field_simp
      simpa only [Function.comp_def,oyDiffusiveHeatScaledPartition,hCancel] using hM.mul hA
    have hMat : Tendsto (fun n ↦ Matrix.of fun i j ↦ oyDiffusiveHeatScaledPartition (ns (ns' n)) t (x i) (y j) ω)
        atTop (𝓝 (Matrix.of fun i j ↦ F.kernel ⟨((x i,0),(y j,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      exact hEntries i
    exact (continuous_id.matrix_det.continuousAt.tendsto.comp hMat)
  · apply AEMeasurable.aestronglyMeasurable
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact Finset.aemeasurable_fun_sum _ fun σ _ ↦ aemeasurable_const.mul
      (Finset.aemeasurable_fun_prod _ fun j _ ↦ aemeasurable_oyDiffusiveHeatScaledPartition N ht (x (σ j)) (y j))

private theorem oyDiffusiveHeatScaledPartition_eq_unweighted (N : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : ℝ) (ω : NoiseTests → ℝ) :
    oyDiffusiveHeatScaledPartition N t x y ω =
      (√(N:ℝ)*exp (-(N:ℝ)*t-t*(oyDiffusiveTemperature N)^2/2))*
        (N:ℝ)^(oyDiffusiveCount N 0 x t y)*
          oyPartition (oyDiffusiveTemperature N)
            (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)))
            (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t := by
  rw [oyDiffusiveHeatScaledPartition,oyDiffusiveHeatMass,poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) ht.le),mul_pow]
  rw [show -(N:ℝ)*t-t*(oyDiffusiveTemperature N)^2/2 =
    -((N:ℝ)*t)+-(t*(oyDiffusiveTemperature N)^2/2) by ring,exp_add]
  generalize t*(oyDiffusiveTemperature N)^2/2 = θ
  rw [exp_neg θ]
  have hk : t^(oyDiffusiveCount N 0 x t y) ≠ 0 := pow_ne_zero _ ht.ne'
  have hf : (((oyDiffusiveCount N 0 x t y).factorial:ℕ):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk,hf,exp_ne_zero]

/-- The factors in the heat-scaled determinant separate across starting
and terminal levels. This normalization turns the actual finite
nonintersecting partition into the heat-scaled determinant. -/
theorem det_oyDiffusiveHeatScaledPartition_eq_nonintersecting {m N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : Fin m → ℝ) (L : ℕ) (a b : OYParticleConfiguration m)
    (ha : ∀ i, a.level i ≤ L) (hb : ∀ j, b.level j ≤ L)
    (hs : ∀ i, (L-a.level i:ℕ) = oyDiffusiveRank N (x i) 0)
    (he : ∀ j, (L-b.level j:ℕ) = oyDiffusiveRank N (y j) t)
    (hab : ∀ i j, a.level i ≤ b.level j) (ω : NoiseTests → ℝ) :
    (Matrix.of fun i j ↦ oyDiffusiveHeatScaledPartition N t (x i) (y j) ω).det =
      (∏ i, √(N:ℝ)*exp (-(N:ℝ)*t-t*(oyDiffusiveTemperature N)^2/2) *
        (N:ℝ)^(L-a.level i)) *
      oyNonintersectingLinePartition (oyDiffusiveTemperature N)
        (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) L a b 0 t *
      (∏ j, ((N:ℝ)^(L-b.level j))⁻¹) := by
  let A := Matrix.diagonal fun i : Fin m ↦ √(N:ℝ)*exp (-(N:ℝ)*t-t*(oyDiffusiveTemperature N)^2/2) *
    (N:ℝ)^(L-a.level i)
  let B := Matrix.diagonal fun j : Fin m ↦ ((N:ℝ)^(L-b.level j))⁻¹
  let β := oyDiffusiveTemperature N
  let f := oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))
  let K := Matrix.of fun i j ↦ if a.level i ≤ b.level j then
    oyPartition β f (L-b.level j) (b.level j-a.level i) 0 t else 0
  have hMat : (Matrix.of fun i j ↦ oyDiffusiveHeatScaledPartition N t (x i) (y j) ω) = A*K*B := by
    ext i j
    simp only [A,B,K,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,ite_eq_left (hab i j)]
    have hK : oyDiffusiveCount N 0 (x i) t (y j) = b.level j-a.level i := by
      rw [oyDiffusiveCount,← hs i,← he j]
      have hi := ha i
      have hj := hb j
      omega
    have hBase : (oyDiffusiveRank N (y j) t).toNat = L-b.level j := by rw [← he j,Int.toNat_natCast]
    rw [oyDiffusiveHeatScaledPartition_eq_unweighted N ht,hK,hBase]
    have hDiff : b.level j-a.level i = (L-a.level i)-(L-b.level j) := by
      have := ha i
      have := hb j
      have := hab i j
      omega
    have hPow : (N:ℝ)^(b.level j-a.level i) =
        (N:ℝ)^(L-a.level i)*((N:ℝ)^(L-b.level j))⁻¹ :=
      hDiff ▸ pow_sub₀ _ (Nat.cast_ne_zero.mpr hN.ne') (Nat.sub_le_sub_left (hab i j) L)
    rw [hPow]
    simp only [β,f]
    ring
  rw [hMat,Matrix.det_mul,Matrix.det_mul,show K.det = _ from det_oyPartition_eq_nonintersecting β f L a b ht.le hb]
  simp only [A,B,Matrix.det_diagonal,β,f]

end HalfSpaceKPZ.Polymer
