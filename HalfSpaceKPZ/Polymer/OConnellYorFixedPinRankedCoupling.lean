module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinSheetBrackets
public import HalfSpaceKPZ.Polymer.OConnellYorMovingRankedUniform

/-! # The actual fixed-pin sheet and the centered ranked paths on one noise -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyRankedPartition_smul_input (n k : ℕ) (hk : k ≤ n+1) (β : ℝ) (f : ℕ → C(ℝ,ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    oyRankedPartition n k 1 (fun j ↦ β • f j) u = oyRankedPartition n k β f u := by
  let a := oyConsecutiveParticleConfiguration k 0
  let b := oyConsecutiveParticleConfiguration k (n+1-k)
  have hb (j : Fin k) : b.level j ≤ n := by
    change n+1-k+j.val ≤ n
    have := j.isLt
    omega
  unfold oyRankedPartition
  rw [← det_oyPartition_eq_nonintersecting 1 _ n a b hu hb,
    ← det_oyPartition_eq_nonintersecting β _ n a b hu hb]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs
  · apply oyPartition_eq_of_eqOn_exponents 1 β _ _ _ _ _ _
    intro j _ _ v
    simp only [smul_apply,smul_eq_mul,one_mul]
  · rfl

private theorem eventually_oyFixedPinReferenceBase_eq {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N in atTop, oyFixedPinReferenceBase N t = N^2-oyFixedPinReferenceCount N t := by
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop t
  filter_upwards [hN] with N hN
  have htRank : 0 ≤ oyDiffusiveRank N 0 t := by
    unfold oyDiffusiveRank oyDiffusivePoint
    simp only [mul_zero,add_zero]
    apply Int.floor_nonneg.mpr
    have := mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) (sub_nonneg.mpr hN)
    nlinarith
  have h₀ : oyDiffusiveRank N 0 0 = ((N^2:ℕ):ℤ) := by
    unfold oyDiffusiveRank oyDiffusivePoint
    simp only [mul_zero,add_zero,sub_zero]
    rw [← Nat.cast_pow,← Int.cast_natCast,Int.floor_intCast]
  have hMax : oyDiffusiveRank N 0 t ≤ oyDiffusiveRank N 0 0 := by
    unfold oyDiffusiveRank oyDiffusivePoint
    simp only [mul_zero,add_zero,sub_zero]
    exact Int.floor_mono (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ht.le))
  have h := Int.toNat_of_nonneg htRank
  rw [oyFixedPinReferenceBase,oyFixedPinReferenceCount,oyDiffusiveCount,h₀] at *
  omega

/-- The restarted fixed-pin strip at the unshifted source window is exactly
the ranked system in the checked common-noise compact-open limit, after
adding its explicit deterministic centering. -/
theorem eventually_oyFixedPinRankedLines_eq_movingCenteredRankedPath (m : ℕ) {t : ℝ}
    (ht : 0 < t) (R : ℝ) (a : ℕ → ℝ) (ha : ∀ N,0 < a N) (hA : ∀ᶠ N in atTop,a N ≤ t/2) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |x| ≤ R → ∀ ω : NoiseTests → ℝ,
      let n := oyFixedPinReferenceCount N t
      let b := oyFixedPinReferenceBase N t
      oyFixedPinRankedLines N b n (ha N) ω m (t+x/√(N:ℝ)-a N) +
        oyCoalescingRankedLogCenter N (n-m) (t+x/√(N:ℝ)) = oyMovingCenteredRankedPath m n N ht ω x := by
  let n (N : ℕ) := oyFixedPinReferenceCount N t
  let b (N : ℕ) := oyFixedPinReferenceBase N t
  have hCount : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t) := by
    simpa only [n,oyFixedPinReferenceCount,sub_zero] using (oyDiffusiveCount_scaling (x := 0) (y := 0) ht).2.1
  filter_upwards [eventually_oyFixedPinReferenceBase_eq ht,eventually_rank_le_ambient ht hCount m,hA,
    eventually_oyMovingRankedTime_apply ht R] with N hBase hm hA hTime x hx ω
  have hTM := hTime x hx
  have hT' : t/2 ≤ t+x/√(N:ℝ) := (le_max_left _ _).trans_eq hTM
  have hu : 0 ≤ t+x/√(N:ℝ)-a N := sub_nonneg.mpr (hA.trans hT')
  let i : Fin (n N+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  change oyFiniteLineExtension (oyRankedRestartedRow (n N) (oyFixedPinExponentLines N (b N) ω) (ha N)) i.val
      (t+x/√(N:ℝ)-a N) + oyCoalescingRankedLogCenter N (n N-m) (t+x/√(N:ℝ)) = _
  rw [oyFiniteLineExtension_at,oyRankedRestartedRow_apply_of_nonneg _ _ _ _ hu]
  change _ = oyCenteredCoalescingRankedLog m (n N) N (oyMovingRankedTime N ht x) ω
  rw [hTM,oyCenteredCoalescingRankedLog,dite_eq_left hm]
  rw [show a N+(t+x/√(N:ℝ)-a N) = t+x/√(N:ℝ) by ring]
  congr 1
  let f (j : ℕ) := oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (N^2-n N+j)
  have hExp : oyFixedPinExponentLines N (b N) ω = fun j ↦ oyDiffusiveTemperature N • f j := by
    rw [show b N = N^2-n N from hBase]
    rfl
  rw [hExp]
  unfold oyRankedLogPartition
  rw [
    oyRankedPartition_smul_input _ _ (Nat.succ_le_iff.mpr i.isLt) _ f (by linarith),
    oyRankedPartition_smul_input _ _ i.isLt.le _ f (by linarith)]

/-- On the very same noise as the fixed-pin sheet tests, every finite
collection of canonical ranks converges uniformly in probability on a
compact interval. The unshifted strip is used for all positive sources. -/
theorem tendstoInMeasure_oyFixedPinRankedPaths_finite {j : ℕ} (ranks : Fin j → ℕ)
    {t : ℝ} (ht : 0 < t) (G : OYGaussianRankedPathVersion t ht) (a b : ℝ) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω i ↦ (oyMovingCenteredRankedPath (ranks i) (oyFixedPinReferenceCount N t) N ht ω).comp
        (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))) atTop
      (fun ω i ↦ (G.paths ω (ranks i)).comp ⟨Subtype.val,continuous_subtypeVal⟩) := by
  obtain ⟨_,hN,hX⟩ := oyDiffusiveCount_scaling (x := 0) (y := 0) ht
  have hCount : Tendsto (fun N : ℕ ↦ (oyFixedPinReferenceCount N t:ℝ)/N) atTop (𝓝 t) := by
    simpa only [oyFixedPinReferenceCount,sub_zero] using hN
  have hShift : Tendsto (fun N : ℕ ↦ ((oyFixedPinReferenceCount N t:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 0) := by
    simpa only [oyFixedPinReferenceCount,sub_zero] using hX
  simpa only [sub_zero] using tendstoInMeasure_oyMovingCenteredRankedPath_restrict_finite ranks ht G hCount hShift a b

/-- Finite sheet evaluations and finite blocks of complete ranked curves
have their joint continuum limit in probability on the actual noise. -/
theorem tendstoInMeasure_oyFixedPinSheetAndRankedPaths_finite {j m : ℕ}
    (ranks : Fin j → ℕ) (x y : Fin m → ℝ) (hx : ∀ i,0 ≤ x i) {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (G : OYGaussianRankedPathVersion t ht) (a b : ℝ) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω ↦
        ((fun i ↦ oyFixedPinWickTest N (oyFixedPinWindowBase N t 0) (oyFixedPinReferenceCount N t)
            (oyFixedPinWindowClock N 0 (x i)) (t+oyFixedPinWindowClock N 0 (y i)) ω),
          (fun i ↦ (oyMovingCenteredRankedPath (ranks i) (oyFixedPinReferenceCount N t) N ht ω).comp
            (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))))) atTop
      (fun ω ↦ ((fun i ↦ F.kernel ⟨((x i,0),(y i,t)),mem_univ _,mem_univ _,ht⟩ ω),
        (fun i ↦ (G.paths ω (ranks i)).comp ⟨Subtype.val,continuous_subtypeVal⟩))) := by
  let X (N : ℕ) (ω : NoiseTests → ℝ) (i : Fin m) :=
    oyFixedPinWickTest N (oyFixedPinWindowBase N t 0) (oyFixedPinReferenceCount N t)
      (oyFixedPinWindowClock N 0 (x i)) (t+oyFixedPinWindowClock N 0 (y i)) ω
  let Y (ω : NoiseTests → ℝ) (i : Fin m) := F.kernel ⟨((x i,0),(y i,t)),mem_univ _,mem_univ _,ht⟩ ω
  let Z (N : ℕ) (ω : NoiseTests → ℝ) (i : Fin j) :=
    (oyMovingCenteredRankedPath (ranks i) (oyFixedPinReferenceCount N t) N ht ω).comp
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))
  let W (ω : NoiseTests → ℝ) (i : Fin j) :=
    (G.paths ω (ranks i)).comp (⟨Subtype.val,continuous_subtypeVal⟩ : C(Icc a b,ℝ))
  have h₁ : TendstoInMeasure whiteNoiseLaw X atTop Y :=
    tendstoInMeasure_oyFixedPinWindowWickTest_finite ht le_rfl x y (by simpa only [neg_zero] using hx) F
  have h₂ : TendstoInMeasure whiteNoiseLaw Z atTop W :=
    tendstoInMeasure_oyFixedPinRankedPaths_finite ranks ht G a b
  change TendstoInMeasure whiteNoiseLaw (fun N ω ↦ (X N ω,Z N ω)) atTop (fun ω ↦ (Y ω,W ω))
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have h := ((tendstoInMeasure_iff_dist.mp h₁) ε hε).add ((tendstoInMeasure_iff_dist.mp h₂) ε hε)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) (fun N ↦ ?_)
  simp only [Prod.dist_eq,le_max_iff]
  rw [show {ω | ε ≤ dist (X N ω) (Y ω) ∨ ε ≤ dist (Z N ω) (W ω)} =
    {ω | ε ≤ dist (X N ω) (Y ω)} ∪ {ω | ε ≤ dist (Z N ω) (W ω)} from rfl]
  exact measure_union_le _ _

end HalfSpaceKPZ.Polymer
