module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonLocalLimit
public import HalfSpaceKPZ.Polymer.OConnellYorBridgeOccupation
public import HalfSpaceKPZ.Probability.FirstSHEChaos
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The normalized first O'Connell–Yor chaos at diffusive scale -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The common map to the raw line strip. The drift in the descending
line index is `-Nq`, with line spacing `1/√N` after rescaling. The
offset `N²` keeps every fixed compact window at positive ranks eventually. -/
@[expose] noncomputable def oyDiffusivePoint (N : ℕ) (zq : ℝ × ℝ) : ℝ × ℝ :=
  ((N:ℝ)^2 + √(N:ℝ)*zq.1-(N:ℝ)*zq.2,zq.2)

/-- The half-open unit strip containing the transformed spacetime point. -/
@[expose] noncomputable def oyDiffusiveRank (N : ℕ) (z q : ℝ) : ℤ :=
  ⌊(oyDiffusivePoint N (z,q)).1⌋

/-- The inverse temperature on the unit strips, with physical time fixed. -/
@[expose] noncomputable def oyDiffusiveTemperature (N : ℕ) : ℝ := √(√(N:ℝ))

theorem sq_oyDiffusiveTemperature (N : ℕ) : oyDiffusiveTemperature N ^ 2 = √(N:ℝ) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem measurable_oyDiffusivePoint (N : ℕ) : Measurable (oyDiffusivePoint N) := by
  unfold oyDiffusivePoint
  fun_prop

/-- The pullback of the unit-strip noise scales by the square root of the
spatial Jacobian. This identity gives the Jacobian before taking that root. -/
theorem map_volume_oyDiffusivePoint {N : ℕ} (hN : 0 < N) :
    (volume : Measure (ℝ × ℝ)).map (oyDiffusivePoint N) =
      ENNReal.ofReal ((√(N:ℝ))⁻¹) • volume := by
  let D (zq : ℝ × ℝ) : ℝ × ℝ := (√(N:ℝ)*zq.1,zq.2)
  let S (zq : ℝ × ℝ) : ℝ × ℝ := (zq.1+((N:ℝ)^2-(N:ℝ)*zq.2),zq.2)
  have ha : Measurable (fun q : ℝ ↦ (N:ℝ)^2-(N:ℝ)*q) := by fun_prop
  have hS : MeasurePreserving S volume volume := measurePreserving_spaceShear ha
  have hD : Measurable D := by unfold D; fun_prop
  have he : oyDiffusivePoint N = S ∘ D := by
    funext zq
    apply Prod.ext
    · change (N:ℝ)^2+√(N:ℝ)*zq.1-(N:ℝ)*zq.2 =
        √(N:ℝ)*zq.1+((N:ℝ)^2-(N:ℝ)*zq.2)
      ring
    · rfl
  have hRoot : 0 < √(N:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
  have hMap : (volume : Measure (ℝ × ℝ)).map D =
      ENNReal.ofReal ((√(N:ℝ))⁻¹) • volume := by
    change ((volume : Measure ℝ).prod volume).map (Prod.map (fun x ↦ √(N:ℝ)*x) id) = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,Measure.map_id,
      Real.map_volume_mul_left hRoot.ne',abs_of_nonneg (inv_nonneg.mpr hRoot.le),Measure.prod_smul_left]
    rfl
  rw [he,← Measure.map_map hS.measurable hD,hMap,Measure.map_smul,hS.map_eq]
  exact hS.measurable.aemeasurable

/-- The integer floor gives the actual occupied strip, with the left
edge included and the right edge excluded. -/
theorem oyDiffusivePoint_mem_strip (N : ℕ) (z q : ℝ) (h : 0 ≤ oyDiffusiveRank N z q) :
    (oyDiffusivePoint N (z,q)).1 ∈ oySpatialStrip (oyDiffusiveRank N z q).toNat := by
  let a := (oyDiffusivePoint N (z,q)).1
  change (⌊a⌋.toNat:ℝ) ≤ a ∧ a < (⌊a⌋.toNat:ℝ)+1
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact h)]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

private theorem tendsto_oyFloorCount_scaling {f g : ℕ → ℝ} {a x : ℝ} (ha : 0 < a)
    (hfg : ∀ N, f N-g N = (N:ℝ)*a+√(N:ℝ)*x) :
    let k (N : ℕ) := (⌊f N⌋-⌊g N⌋).toNat
    (∀ᶠ N in atTop, 0 < ⌊f N⌋-⌊g N⌋) ∧
    Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 a) ∧
    Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*a)/√(N:ℝ)) atTop (𝓝 x) := by
  let D (N : ℕ) : ℝ := ((⌊f N⌋-⌊g N⌋ : ℤ):ℝ)
  let E (N : ℕ) := D N-(f N-g N)
  have hErr (N : ℕ) : |E N| ≤ 1 := by
    have := Int.floor_le (f N)
    have := Int.floor_le (g N)
    have := Int.lt_floor_add_one (f N)
    have := Int.lt_floor_add_one (g N)
    dsimp only [E,D]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSqrt := Real.tendsto_sqrt_atTop.comp hCast
  have hInv : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hSqrt
  have hSmall : Tendsto (fun N : ℕ ↦ E N/√(N:ℝ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hInv
    filter_upwards [hCast.eventually_gt_atTop 0] with N hN
    have hR : 0 < √(N:ℝ) := Real.sqrt_pos.2 hN
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg hR.le,← one_div]
    exact div_le_div_of_nonneg_right (hErr N) hR.le
  have hDev : Tendsto (fun N : ℕ ↦ (D N-(N:ℝ)*a)/√(N:ℝ)) atTop (𝓝 x) := by
    have hL : Tendsto (fun N : ℕ ↦ E N/√(N:ℝ)+x) atTop (𝓝 x) := by simpa using hSmall.add_const x
    apply hL.congr'
    filter_upwards [hCast.eventually_gt_atTop 0] with N hN
    have hR : 0 < √(N:ℝ) := Real.sqrt_pos.2 hN
    dsimp only [E]
    rw [hfg]
    field_simp [hR.ne']
    ring
  have hRatio : Tendsto (fun N : ℕ ↦ D N/N) atTop (𝓝 a) := by
    have hL : Tendsto (fun N : ℕ ↦ ((D N-(N:ℝ)*a)/√(N:ℝ))*(√(N:ℝ))⁻¹+a) atTop (𝓝 a) := by
      simpa using (hDev.mul hInv).add_const a
    apply hL.congr'
    filter_upwards [hCast.eventually_gt_atTop 0] with N hN
    have hR : 0 < √(N:ℝ) := Real.sqrt_pos.2 hN
    calc
      _ = (D N-(N:ℝ)*a)/(√(N:ℝ))^2+a := by ring
      _ = _ := by rw [Real.sq_sqrt hN.le]; field_simp [hN.ne']; ring
  have hPos : ∀ᶠ N in atTop, 0 < ⌊f N⌋-⌊g N⌋ := by
    filter_upwards [hRatio.eventually_const_lt ha,hCast.eventually_gt_atTop 0] with N h hN
    have hD : 0 < D N := (div_pos_iff_of_pos_right hN).mp h
    change 0 < ((⌊f N⌋-⌊g N⌋ : ℤ):ℝ) at hD
    exact_mod_cast hD
  refine ⟨hPos,hRatio.congr' ?_,hDev.congr' ?_⟩
  · filter_upwards [hPos] with N hN
    have hD : ((⌊f N⌋-⌊g N⌋).toNat:ℝ) = D N := by
      dsimp only [D]
      exact_mod_cast Int.toNat_of_nonneg hN.le
    rw [hD]
  · filter_upwards [hPos] with N hN
    have hD : ((⌊f N⌋-⌊g N⌋).toNat:ℝ) = D N := by
      dsimp only [D]
      exact_mod_cast Int.toNat_of_nonneg hN.le
    rw [hD]

theorem oyDiffusiveRank_eventually_nonneg (z q : ℝ) :
    ∀ᶠ N in atTop, 0 ≤ oyDiffusiveRank N z q := by
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually_gt_atTop (1+|z|+|q|)] with N hN
  have hN₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hR : √(N:ℝ) ≤ (N:ℝ) := (Real.sqrt_le_iff).mpr ⟨hN₀,by
    nlinarith [abs_nonneg z,abs_nonneg q]⟩
  have hz : -(N:ℝ)*|z| ≤ √(N:ℝ)*z := by
    calc
      _ ≤ -(√(N:ℝ))*|z| := mul_le_mul_of_nonneg_right (neg_le_neg hR) (abs_nonneg _)
      _ = √(N:ℝ)*(-|z|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le _) (Real.sqrt_nonneg _)
  have hq := mul_le_mul_of_nonneg_left (le_abs_self q) hN₀
  unfold oyDiffusiveRank
  apply Int.floor_nonneg.mpr
  change 0 ≤ (N:ℝ)^2+√(N:ℝ)*z-(N:ℝ)*q
  nlinarith [mul_nonneg hN₀ (show 0 ≤ (N:ℝ)-|z|-|q| by linarith)]

/-- Number of descending jumps between two transformed strip ranks. -/
@[expose] noncomputable def oyDiffusiveCount (N : ℕ) (s x t y : ℝ) : ℕ :=
  (oyDiffusiveRank N x s-oyDiffusiveRank N y t).toNat

theorem oyDiffusiveCount_scaling {s t x y : ℝ} (hst : s < t) :
    (∀ᶠ N in atTop, oyDiffusiveRank N y t < oyDiffusiveRank N x s) ∧
    Tendsto (fun N : ℕ ↦ (oyDiffusiveCount N s x t y:ℝ)/N) atTop (𝓝 (t-s)) ∧
    Tendsto (fun N : ℕ ↦ ((oyDiffusiveCount N s x t y:ℝ)-(N:ℝ)*(t-s))/√(N:ℝ))
      atTop (𝓝 (x-y)) := by
  have hfg (N : ℕ) : (oyDiffusivePoint N (x,s)).1-(oyDiffusivePoint N (y,t)).1 =
      (N:ℝ)*(t-s)+√(N:ℝ)*(x-y) := by
    unfold oyDiffusivePoint
    ring
  obtain ⟨h,hR,hD⟩ := tendsto_oyFloorCount_scaling (sub_pos.mpr hst) hfg
  exact ⟨h.mono fun _ hN ↦ sub_pos.mp hN,hR,hD⟩

private theorem oyDiffusiveCount_cut_eq {N : ℕ} {t x y z q : ℝ}
    (h₀ : oyDiffusiveRank N y t ≤ oyDiffusiveRank N z q)
    (h₁ : oyDiffusiveRank N z q ≤ oyDiffusiveRank N x 0) :
    oyDiffusiveCount N 0 x q z + oyDiffusiveCount N q z t y = oyDiffusiveCount N 0 x t y := by
  let a := oyDiffusiveRank N x 0
  let b := oyDiffusiveRank N z q
  let c := oyDiffusiveRank N y t
  change (a-b).toNat+(b-c).toNat = (a-c).toNat
  omega

/-- The deterministic coefficient in rescaled spacetime. Each raw strip
has width `1/√N`, so its normalized bridge mass acquires a factor `√N`. -/
@[expose] noncomputable def oyDiffusiveFirstCoefficient (N : ℕ) (t x y : ℝ)
    (zq : ℝ × ℝ) : ℝ :=
  if zq.2 ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N zq.1 zq.2 ∧
      oyDiffusiveRank N zq.1 zq.2 ≤ oyDiffusiveRank N x 0 then
    √(N:ℝ)*oyBinomialBridgeMass (oyDiffusiveCount N 0 x zq.2 zq.1)
      (oyDiffusiveCount N zq.2 zq.1 t y) zq.2 t
  else 0

private theorem eventually_oyDiffusiveCut_admissible {t q x y z : ℝ} (hq : q ∈ Ioo 0 t) :
    ∀ᶠ N in atTop, q ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N z q ∧
      oyDiffusiveRank N z q ≤ oyDiffusiveRank N x 0 := by
  filter_upwards [oyDiffusiveRank_eventually_nonneg y t,
    (oyDiffusiveCount_scaling (x := x) (y := z) hq.1).1,
    (oyDiffusiveCount_scaling (x := z) (y := y) hq.2).1] with N hBottom hUpper hLower
  exact ⟨hq,hBottom,hLower.le,hUpper.le⟩

/-- For each fixed interior spacetime point the first coefficient tends
to the normalized order-one SHE integrand. -/
theorem tendsto_oyDiffusiveFirstCoefficient {t q x y z : ℝ} (hq : q ∈ Ioo 0 t) :
    Tendsto (fun N : ℕ ↦ oyDiffusiveFirstCoefficient N t x y (z,q)) atTop
      (𝓝 (firstSHEIntegrand 0 x t y (z,q)/heatKernel t.toNNReal (y-x))) := by
  obtain ⟨_,hL,hLd⟩ := oyDiffusiveCount_scaling (x := x) (y := z) hq.1
  obtain ⟨_,hR,hRd⟩ := oyDiffusiveCount_scaling (x := z) (y := y) hq.2
  rw [sub_zero] at hL hLd
  have h := tendsto_sqrt_mul_oyBinomialBridgeMass hq.1 hq.2 hL hR hLd hRd
  have he : heatKernel q.toNNReal (x-z)*heatKernel (t-q).toNNReal (z-y)/
      heatKernel t.toNNReal (x-z+(z-y)) =
        firstSHEIntegrand 0 x t y (z,q)/heatKernel t.toNNReal (y-x) := by
    rw [show x-z+(z-y) = -(y-x) by ring,show x-z = -(z-x) by ring,
      show z-y = -(y-z) by ring]
    simp only [heatKernel_neg,firstSHEIntegrand,ite_eq_left hq,sub_zero]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_oyDiffusiveCut_admissible (x := x) (y := y) (z := z) hq] with N hN
  exact (ite_eq_left hN).symm

/-- The actual white-noise coefficient pulled back by the diffusive map,
including the square-root factor for the noise intensity. -/
@[expose] noncomputable def oyActualDiffusiveFirstCoefficient (N : ℕ) (t x y : ℝ) (zq : ℝ × ℝ) : ℝ :=
  oyDiffusiveTemperature N *
    whiteNoiseIntegral.toContinuousLinearMap.adjoint
      (oyWickPartitionL2 (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
        (oyDiffusiveCount N 0 x t y) 0 t) (oyDiffusivePoint N zq)

theorem ae_oyActualDiffusiveFirstCoefficient_of_admissible {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∀ᵐ zq ∂(volume : Measure (ℝ × ℝ)),
      (zq.2 ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
        oyDiffusiveRank N y t ≤ oyDiffusiveRank N zq.1 zq.2 ∧
        oyDiffusiveRank N zq.1 zq.2 ≤ oyDiffusiveRank N x 0) →
      oyActualDiffusiveFirstCoefficient N t x y zq = oyDiffusiveFirstCoefficient N t x y zq := by
  let β := oyDiffusiveTemperature N
  let b := (oyDiffusiveRank N y t).toNat
  have hQP : QuasiMeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,by rw [map_volume_oyDiffusivePoint hN]; exact Measure.smul_absolutelyContinuous⟩
  have hAE : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ m n : ℕ,
      p.1 ∈ oySpatialStrip (b+n) → p.2 ∈ Ioo 0 t →
      whiteNoiseIntegral.toContinuousLinearMap.adjoint (oyWickPartitionL2 β b (m+n) 0 t) p =
        β*((m+n).choose m:ℝ)*((p.2-0)/(t-0))^m*((t-p.2)/(t-0))^n := by
    refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ ?_
    exact ae_firstWienerCoefficient_oyWickPartitionL2_on_strip β b m n le_rfl ht
  filter_upwards [hQP.ae hAE] with zq hp hPred
  let m := oyDiffusiveCount N 0 x zq.2 zq.1
  let n := oyDiffusiveCount N zq.2 zq.1 t y
  have hCounts : m+n = oyDiffusiveCount N 0 x t y := oyDiffusiveCount_cut_eq hPred.2.2.1 hPred.2.2.2
  have hStrip : (oyDiffusiveRank N zq.1 zq.2).toNat = b+n := by
    dsimp only [b,n,oyDiffusiveCount]
    omega
  have hMem : (oyDiffusivePoint N zq).1 ∈ oySpatialStrip (b+n) := by
    rw [← hStrip]
    exact oyDiffusivePoint_mem_strip N zq.1 zq.2 (hPred.2.1.trans hPred.2.2.1)
  have hEq := hp m n hMem hPred.1
  unfold oyActualDiffusiveFirstCoefficient oyDiffusiveFirstCoefficient
  rw [ite_eq_left hPred]
  change β * whiteNoiseIntegral.toContinuousLinearMap.adjoint
      (oyWickPartitionL2 β b (oyDiffusiveCount N 0 x t y) 0 t) (oyDiffusivePoint N zq) =
    √(N:ℝ)*oyBinomialBridgeMass m n zq.2 t
  rw [← hCounts,hEq]
  change β*(β*((m+n).choose m:ℝ)*((zq.2-0)/(t-0))^m*((t-zq.2)/(t-0))^n) = _
  rw [sub_zero,sub_zero,oyBinomialBridgeMass,← sq_oyDiffusiveTemperature]
  unfold β
  ring

/-- Along a single common diffusive grid, the actual first coefficient has
the normalized SHE order-one kernel as its limit at almost every interior point. -/
theorem ae_tendsto_oyActualDiffusiveFirstCoefficient {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∀ᵐ zq ∂(volume : Measure (ℝ × ℝ)), zq.2 ∈ Ioo 0 t →
      Tendsto (fun N : ℕ ↦ oyActualDiffusiveFirstCoefficient N t x y zq) atTop
        (𝓝 (firstSHEIntegrand 0 x t y zq/heatKernel t.toNNReal (y-x))) := by
  have hAll : ∀ᵐ zq ∂(volume : Measure (ℝ × ℝ)), ∀ N : ℕ, 0 < N →
      (zq.2 ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
        oyDiffusiveRank N y t ≤ oyDiffusiveRank N zq.1 zq.2 ∧
        oyDiffusiveRank N zq.1 zq.2 ≤ oyDiffusiveRank N x 0) →
      oyActualDiffusiveFirstCoefficient N t x y zq = oyDiffusiveFirstCoefficient N t x y zq := by
    refine ae_all_iff.mpr fun N ↦ ?_
    by_cases hN : 0 < N
    · exact (ae_oyActualDiffusiveFirstCoefficient_of_admissible hN ht x y).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ hn ↦ (hN hn).elim
  filter_upwards [hAll] with zq hz hq
  refine (tendsto_oyDiffusiveFirstCoefficient (x := x) (y := y) (z := zq.1) hq).congr' ?_
  filter_upwards [eventually_oyDiffusiveCut_admissible (x := x) (y := y) (z := zq.1) hq,
    eventually_gt_atTop (0:ℕ)] with N hPred hN
  exact (hz N hN hPred).symm

/-- At every interior time and every spatial position the rescaled first
coefficient has the product inverse-square-root bridge envelope. The
constant may depend on the macroscopic endpoint and duration. -/
theorem exists_oyDiffusiveFirstCoefficient_uniform_bound {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ z q : ℝ, q ∈ Ioo 0 t →
        0 ≤ oyDiffusiveFirstCoefficient N t x y (z,q) ∧
        oyDiffusiveFirstCoefficient N t x y (z,q) ≤ C/(√q*√(t-q)) := by
  let K (N : ℕ) := oyDiffusiveCount N 0 x t y
  let c := heatKernel t.toNNReal (x-y)/2
  have hG : 0 < heatKernel t.toNNReal (x-y) :=
    heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨_,hK,hKD⟩ := oyDiffusiveCount_scaling (x := x) (y := y) ht
  rw [sub_zero] at hK hKD
  have hD := tendsto_sqrt_mul_poissonMeasure_real_singleton ht hK hKD
  have hcl : c < heatKernel t.toNNReal (x-y) := by dsimp only [c]; linarith
  obtain ⟨C,hC,hP⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  refine ⟨C^2/c,by positivity,?_⟩
  filter_upwards [hD.eventually_const_lt hcl,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with N hL hN
  intro z q hq
  have hp : 0 < q := hq.1
  have hr : 0 < t-q := sub_pos.mpr hq.2
  have hPr (a : ℝ) (ha : 0 < a) (j : ℕ) :
      √(N:ℝ)*(poissonMeasure ((N:ℝ)*a).toNNReal).real {j} ≤ C/√a := by
    have h := hP ((N:ℝ)*a).toNNReal j (Real.toNNReal_pos.mpr (mul_pos hN ha))
    rw [Real.coe_toNNReal _ (mul_pos hN ha).le,Real.sqrt_mul hN.le] at h
    have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (N:ℝ))
    have hQ : √(N:ℝ)*(C/(√(N:ℝ)*√a)) = C/√a := by
      field_simp [(Real.sqrt_pos.2 hN).ne',(Real.sqrt_pos.2 ha).ne']
    rwa [hQ] at hh
  unfold oyDiffusiveFirstCoefficient
  split
  next h =>
    let m := oyDiffusiveCount N 0 x q z
    let n := oyDiffusiveCount N q z t y
    have hCount : m+n = K N := oyDiffusiveCount_cut_eq h.2.2.1 h.2.2.2
    let P (a : ℝ) (j : ℕ) := √(N:ℝ)*(poissonMeasure ((N:ℝ)*a).toNNReal).real {j}
    have hPN (a : ℝ) (j : ℕ) : 0 ≤ P a j := by dsimp only [P]; positivity
    have hDen : c < P t (m+n) := by simpa only [hCount,K,P] using hL
    have he := oyBinomialBridgeMass_mul_poisson m n hN hp hq.2
    have hEq : √(N:ℝ)*oyBinomialBridgeMass m n q t = P q m*P (t-q) n/P t (m+n) := by
      apply (eq_div_iff (hc.trans hDen).ne').mpr
      calc
        _ = (√(N:ℝ))^2*(oyBinomialBridgeMass m n q t*
            (poissonMeasure ((N:ℝ)*t).toNNReal).real {m+n}) := by unfold P; ring
        _ = _ := by rw [he]; unfold P; ring
    refine ⟨by unfold oyBinomialBridgeMass; positivity,?_⟩
    change √(N:ℝ)*oyBinomialBridgeMass m n q t ≤ _
    rw [hEq]
    calc
      _ ≤ ((C/√q)*(C/√(t-q)))/c :=
        div_le_div₀ (by positivity) (mul_le_mul (hPr q hp m) (hPr (t-q) hr n) (hPN _ _) (by positivity))
          hc hDen.le
      _ = _ := by ring
  next _ => exact ⟨le_rfl,by positivity⟩

end HalfSpaceKPZ.Polymer
