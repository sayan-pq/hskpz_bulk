import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import AggarwalHuang.TallBridgeSubsequentialLimit
import AggarwalHuang.MatytsinActionConvex
import AggarwalHuang.DysonPasturContinuumStep

/-!
# Continuum Matytsin Variational Duality, Log-Energy, and Exact Tricomi Identity

Provides the continuum variational core for Milestone 3 Target 1 (`HasTallFixedBridgeLimits`):
1. Strict-slope endpoint perturbation `G_δ(r) = G(r) - δ * r` eliminating endpoint atoms while
   staying in `TallRectangleEndpointProfile L (U + 2 * δ * L^(1/2))` with bounded `L^∞` density
   `≤ 1 / δ`.
2. Jointly measurable density `regularLimitDensity ν` of any `TallBridgeRegularLimit L G H ν`,
   agreeing a.e. with the interior `L^∞` density at every `t ∈ (0, 1)`.
3. Log-energy `logEnergy`, regularized log-energy convergence, `L¹` stability of `logEnergy`,
   and extension of `tendsto_triple_kernel_cube_of_continuous` to bounded compactly supported
   measurable densities.
4. Regularized log-potential duality (`matytsinDual_lower_bound`): for any regular limit `ν`
   with bounded endpoint densities `ρ₀, ρ₁`,
   `benamouBrenierDual ν ψ + (π² / 6) ∫₀¹ ∫ ρ³ + logEnergy ρ₁ - logEnergy ρ₀ ≤ sup_φ matytsinDualJ ν φ`,
   along with `ρ ∈ L³([0, 1] × ℝ)`.
5. Exact Tricomi + log-energy identity for `SmoothHydroFlow`:
   `dysonFlowAction flow = (1/2) ∫₀¹ ∫ u² ρ + (π²/6) ∫₀¹ ∫ ρ³ + logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0)`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

noncomputable section

/-! ### Part 1: Clamped Unit Time, Strict-Slope Endpoint Perturbation, and Joint Density -/

/-- Clamping a real time `t` into `UnitTime = Icc 0 1`. -/
def clampUnitTime (t : ℝ) : UnitTime :=
  ⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clampUnitTime_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clampUnitTime t : ℝ) = t := by
  change max 0 (min t 1) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clampUnitTime : Continuous clampUnitTime :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

theorem clampUnitTime_of_le_zero {t : ℝ} (ht : t ≤ 0) : clampUnitTime t = unitTimeZero := by
  apply Subtype.ext
  change max 0 (min t 1) = 0
  rw [min_eq_left (ht.trans zero_le_one), max_eq_left ht]

theorem clampUnitTime_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnitTime t = unitTimeOne := by
  apply Subtype.ext
  change max 0 (min t 1) = 1
  rw [min_eq_right ht, max_eq_right zero_le_one]

/-- Strict-slope perturbation `G_δ(r) = G(r) - δ * r`, removing endpoint atoms while
staying within `δ * M` of `G` uniformly on `[0, M]`. -/
def strictSlopeProfile (δ : ℝ) (G : ℝ → ℝ) (r : ℝ) : ℝ := G r - δ * r

/-- Elementary cube-vs-square comparison on `[0, M]`:
`s - r ≤ (3 / 2) * L^(1/2) * (s^(2/3) - r^(2/3))` for `0 ≤ r ≤ s ≤ L^(3/2)`. -/
private theorem sub_le_rpow_two_thirds_diff {L r s : ℝ}
    (hL : 1 ≤ L) (hr0 : 0 ≤ r) (hrs : r ≤ s) (hsM : s ≤ L ^ (3 / 2 : ℝ)) :
    s - r ≤ (3 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
  have hs0 : 0 ≤ s := hr0.trans hrs
  have hL0 : 0 ≤ L := by linarith
  let a : ℝ := r ^ (1 / 3 : ℝ)
  let b : ℝ := s ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hr0 _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hs0 _
  have hab : a ≤ b := Real.rpow_le_rpow hr0 hrs (by norm_num)
  have ha3 : a ^ 3 = r := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have hb3 : b ^ 3 = s := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have ha2 : a ^ 2 = r ^ (2 / 3 : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have hb2 : b ^ 2 = s ^ (2 / 3 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have hbL : b ≤ L ^ (1 / 2 : ℝ) := by
    calc b = s ^ (1 / 3 : ℝ) := rfl
      _ ≤ (L ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hs0 hsM (by norm_num)
      _ = L ^ ((3 / 2 : ℝ) * (1 / 3 : ℝ)) := (Real.rpow_mul hL0 _ _).symm
      _ = L ^ (1 / 2 : ℝ) := by norm_num
  have hPoly : b ^ 3 - a ^ 3 ≤ (3 / 2 : ℝ) * b * (b ^ 2 - a ^ 2) := by
    have hFac : (3 / 2 : ℝ) * b * (b ^ 2 - a ^ 2) - (b ^ 3 - a ^ 3) =
        (1 / 2 : ℝ) * (b - a) ^ 2 * (b + 2 * a) := by ring
    have hNN : 0 ≤ (1 / 2 : ℝ) * (b - a) ^ 2 * (b + 2 * a) := by positivity
    linarith only [hFac, hNN]
  have hSqNN : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ha0 hab 2)
  rw [← ha2, ← hb2, ← ha3, ← hb3]
  calc b ^ 3 - a ^ 3
      ≤ (3 / 2 : ℝ) * b * (b ^ 2 - a ^ 2) := hPoly
    _ ≤ (3 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * (b ^ 2 - a ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbL (by norm_num)) hSqNN

/-- `strictSlopeProfile δ G` remains in `TallRectangleEndpointProfile L (U + 2 * δ * L^(1/2))`. -/
theorem tallRectangleEndpointProfile_strictSlope {L U δ : ℝ} {G : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hG : TallRectangleEndpointProfile L U G) :
    TallRectangleEndpointProfile L (U + 2 * δ * L ^ (1 / 2 : ℝ)) (strictSlopeProfile δ G) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  let U' : ℝ := U + 2 * δ * L ^ (1 / 2 : ℝ)
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hLhalf : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  have hUle : U ≤ U' := by dsimp only [U']; nlinarith [hδ, hLhalf]
  have hML : M = L ^ (1 / 2 : ℝ) * L := by
    dsimp only [M]
    calc L ^ (3 / 2 : ℝ) = L ^ ((1 / 2 : ℝ) + 1) := by norm_num
      _ = L ^ (1 / 2 : ℝ) * L ^ (1 : ℝ) := Real.rpow_add hL0 _ _
      _ = L ^ (1 / 2 : ℝ) * L := by rw [Real.rpow_one]
  have hCont : ContinuousOn (strictSlopeProfile δ G) (Icc 0 M) :=
    hG.1.sub (continuousOn_const.mul continuousOn_id)
  have hAnti : AntitoneOn (strictSlopeProfile δ G) (Icc 0 M) := by
    intro r hr s hs hrs
    dsimp only [strictSlopeProfile]
    have h1 := hG.2.1 hr hs hrs
    nlinarith [hδ, hrs, h1]
  have hRange : ∀ r ∈ Icc 0 M, strictSlopeProfile δ G r ∈ Icc (-U' * L) U' := by
    intro r hr
    have hGr := hG.2.2.1 r hr
    dsimp only [strictSlopeProfile]
    constructor
    · have h1 : δ * r ≤ δ * M := mul_le_mul_of_nonneg_left hr.2 hδ.le
      dsimp only [U']
      rw [hML] at h1
      nlinarith [hGr.1, h1, hL0, hδ, hLhalf]
    · have h1 : 0 ≤ δ * r := mul_nonneg hδ.le hr.1
      linarith only [hGr.2, h1, hUle]
  have hGap : ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, r ≤ s →
      strictSlopeProfile δ G r - strictSlopeProfile δ G s ≤ U' * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
    intro r hr s hs hrs
    have hGgap := hG.2.2.2.1 r hr s hs hrs
    have hSub := sub_le_rpow_two_thirds_diff hL hr.1 hrs hs.2
    have hDiffNN : 0 ≤ s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hr.1 hrs (by norm_num))
    dsimp only [strictSlopeProfile, U']
    have h1 : δ * (s - r) ≤ (3 / 2 : ℝ) * δ * L ^ (1 / 2 : ℝ) * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hSub hδ.le
      linarith only [this]
    have h2 : (3 / 2 : ℝ) * δ * L ^ (1 / 2 : ℝ) * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) ≤
        2 * δ * L ^ (1 / 2 : ℝ) * (s ^ (2 / 3 : ℝ) - r ^ (2 / 3 : ℝ)) := by
      nlinarith [hδ, hLhalf, hDiffNN]
    linarith only [hGgap, h1, h2]
  have hMeasG := measurable_tallRankProfile_of_continuousOn hM0.le hG.1
  have hMeasGd := measurable_tallRankProfile_of_continuousOn hM0.le hCont
  refine ⟨hCont, hAnti, hRange, hGap, ?_⟩
  refine ⟨tallRankProfileMeasure_total hM0.le hMeasGd,
    tallRankProfileMeasure_supported hMeasGd hRange, ?_, ?_⟩
  · intro x hx
    have hTailLe : (tallRankProfileMeasure (strictSlopeProfile δ G) M).real (Ici x) ≤
        (tallRankProfileMeasure G M).real (Ici x) := by
      rw [tallRankProfileMeasure_tail hMeasGd, tallRankProfileMeasure_tail hMeasG]
      refine measureReal_mono (fun r hr => ⟨hr.1, ?_⟩) ?_
      · have h1 : strictSlopeProfile δ G r ≤ G r := by
          dsimp only [strictSlopeProfile]; linarith [mul_nonneg hδ.le hr.1.1.le]
        exact hr.2.trans h1
      · have hSub : {r : ℝ | r ∈ Ioc 0 M ∧ x ≤ G r} ⊆ Ioc 0 M :=
          fun _ hr => hr.1
        exact ne_of_lt ((measure_mono hSub).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
    have hTailG := hG.2.2.2.2.2.2.1 x hx
    have hPowNN : 0 ≤ |x| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
    exact hTailLe.trans (hTailG.trans (mul_le_mul_of_nonneg_right hUle hPowNN))
  · intro r s hr0 hrs hsM
    rw [invertedHeight_tallRankProfileMeasure hM0 hCont hAnti ⟨hr0, hrs.trans hsM⟩,
      invertedHeight_tallRankProfileMeasure hM0 hCont hAnti ⟨hr0.trans hrs, hsM⟩, add_zero]
    exact hGap r ⟨hr0, hrs.trans hsM⟩ s ⟨hr0.trans hrs, hsM⟩ hrs

/-- The rank measure of `strictSlopeProfile δ G` has a bounded compactly supported density `≤ 1 / δ`. -/
theorem tallRankProfileMeasure_density_of_strictSlope {L U δ : ℝ} {G : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hG : TallRectangleEndpointProfile L U G) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let R : ℝ := (U + 2 * δ * L ^ (1 / 2 : ℝ)) * L + (U + 2 * δ * L ^ (1 / 2 : ℝ)) + 1
    ∃ ρ : ℝ → ℝ, Integrable ρ volume ∧
      tallRankProfileMeasure (strictSlopeProfile δ G) M =
        volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      (∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ 1 / δ) ∧
      (∀ x : ℝ, R < |x| → ρ x = 0) := by
  intro M R
  let U' : ℝ := U + 2 * δ * L ^ (1 / 2 : ℝ)
  have hGd := tallRectangleEndpointProfile_strictSlope hL hU hδ hG
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hU'0 : 0 ≤ U' := by dsimp only [U']; positivity
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hMeasGd := measurable_tallRankProfile_of_continuousOn hM0.le hGd.1
  let μ := tallRankProfileMeasure (strictSlopeProfile δ G) M
  have hμTot : μ univ = ENNReal.ofReal M := by
    have hFin : μ univ ≠ ∞ := by
      unfold μ tallRankProfileMeasure
      rw [Measure.map_apply hMeasGd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hFin]
    exact congrArg ENNReal.ofReal (tallRankProfileMeasure_total hM0.le hMeasGd)
  haveI : IsFiniteMeasure μ := ⟨by rw [hμTot]; exact ENNReal.ofReal_lt_top⟩
  let T (z : ℝ) : ℝ := μ.real (Ici z)
  have hAnti : Antitone T := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
  have hLip : ∀ x y : ℝ, x ≤ y → T x - T y ≤ (1 / δ) * (y - x) := by
    intro x y hxy
    have hPre : T x - T y =
        volume.real {r : ℝ | r ∈ Ioc 0 M ∧ x ≤ strictSlopeProfile δ G r ∧ strictSlopeProfile δ G r < y} := by
      dsimp only [T, μ]
      rw [tallRankProfileMeasure_tail hMeasGd, tallRankProfileMeasure_tail hMeasGd]
      let Sx : Set ℝ := {r : ℝ | r ∈ Ioc 0 M ∧ x ≤ strictSlopeProfile δ G r}
      let Sy : Set ℝ := {r : ℝ | r ∈ Ioc 0 M ∧ y ≤ strictSlopeProfile δ G r}
      let Sxy : Set ℝ := {r : ℝ | r ∈ Ioc 0 M ∧ x ≤ strictSlopeProfile δ G r ∧ strictSlopeProfile δ G r < y}
      have hDisj : Disjoint Sxy Sy := Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h2.2 h1.2.2
      have hUn : Sxy ∪ Sy = Sx := by
        ext r; simp only [mem_union, Sxy, Sy, Sx, mem_setOf_eq]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2⟩
          · exact ⟨h1, hxy.trans h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hlt : strictSlopeProfile δ G r < y
          · exact Or.inl ⟨h1, h2, hlt⟩
          · exact Or.inr ⟨h1, le_of_not_gt hlt⟩
      have hSyMeas : MeasurableSet Sy := by
        have hEq : Sy = Ioc 0 M ∩ (fun r => strictSlopeProfile δ G (max 0 (min r M))) ⁻¹' Ici y := by
          ext r; simp only [Sy, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici]
          constructor
          · rintro ⟨hr, hy⟩
            have hC : max 0 (min r M) = r := by rw [min_eq_left hr.2, max_eq_right hr.1.le]
            exact ⟨hr, by rwa [hC]⟩
          · rintro ⟨hr, hy⟩
            have hC : max 0 (min r M) = r := by rw [min_eq_left hr.2, max_eq_right hr.1.le]
            exact ⟨hr, by rwa [hC] at hy⟩
        rw [hEq]
        exact measurableSet_Ioc.inter (hMeasGd measurableSet_Ici)
      have hSxySub : Sxy ⊆ Ioc 0 M := fun _ hr => hr.1
      have hSySub : Sy ⊆ Ioc 0 M := fun _ hr => hr.1
      have hIocFin : volume (Ioc 0 M) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hSxyFin : volume Sxy ≠ ∞ := ne_of_lt ((measure_mono hSxySub).trans_lt hIocFin)
      have hSyFin : volume Sy ≠ ∞ := ne_of_lt ((measure_mono hSySub).trans_lt hIocFin)
      have hAdd := measureReal_union (μ := volume) hDisj hSyMeas hSxyFin hSyFin
      rw [hUn] at hAdd
      linarith only [hAdd]
    rw [hPre]
    let S : Set ℝ := {r : ℝ | r ∈ Ioc 0 M ∧ x ≤ strictSlopeProfile δ G r ∧ strictSlopeProfile δ G r < y}
    change volume.real S ≤ (1 / δ) * (y - x)
    by_cases hNe : S.Nonempty
    · have hBddBelow : BddBelow S := ⟨0, fun r hr => hr.1.1.le⟩
      have hBddAbove : BddAbove S := ⟨M, fun r hr => hr.1.2⟩
      have hSub : S ⊆ Icc (sInf S) (sSup S) := fun r hr => ⟨csInf_le hBddBelow hr, le_csSup hBddAbove hr⟩
      have hInfLeSup : sInf S ≤ sSup S := by
        obtain ⟨r0, hr0⟩ := hNe
        exact (csInf_le hBddBelow hr0).trans (le_csSup hBddAbove hr0)
      have hDiam : sSup S - sInf S ≤ (1 / δ) * (y - x) := by
        have hPair (r s : ℝ) (hr : r ∈ S) (hs : s ∈ S) : s - r ≤ (1 / δ) * (y - x) := by
          by_cases hrs : r ≤ s
          · have hGmono : G s ≤ G r := hG.2.1 (Ioc_subset_Icc_self hr.1) (Ioc_subset_Icc_self hs.1) hrs
            have h1 : strictSlopeProfile δ G r - strictSlopeProfile δ G s ≥ δ * (s - r) := by
              dsimp only [strictSlopeProfile]; linarith only [hGmono]
            have h2 : strictSlopeProfile δ G r - strictSlopeProfile δ G s ≤ y - x := by
              linarith only [hr.2.2, hs.2.1]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
            linarith only [h1, h2]
          · have h1 : 0 ≤ (1 / δ) * (y - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
            linarith only [hrs, h1]
        have hUpper (s : ℝ) (hs : s ∈ S) : s - (1 / δ) * (y - x) ≤ sInf S :=
          le_csInf hNe fun r hr => by linarith only [hPair r s hr hs]
        have hSup : sSup S ≤ sInf S + (1 / δ) * (y - x) :=
          csSup_le hNe fun s hs => by linarith only [hUpper s hs]
        linarith only [hSup]
      calc volume.real S ≤ volume.real (Icc (sInf S) (sSup S)) :=
            measureReal_mono hSub measure_Icc_lt_top.ne
        _ = sSup S - sInf S := by
            rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hInfLeSup)]
        _ ≤ (1 / δ) * (y - x) := hDiam
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, measureReal_empty]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
  have hSuppR : μ (Icc (-R) R)ᶜ = 0 := by
    refine measure_mono_null (fun z hz => ?_) hGd.2.2.2.2.2.1
    intro hIn
    apply hz
    refine ⟨?_, ?_⟩
    · dsimp only [R]; nlinarith [hIn.1, hU'0, hL]
    · dsimp only [R]; nlinarith [hIn.2, hU'0, hL]
  have hLeft : ∀ x : ℝ, x ≤ -R → T x = M := by
    intro x hx
    dsimp only [T]
    have hComp : (Ici x)ᶜ ⊆ (Icc (-R) R)ᶜ := fun z hz hIn => hz (hx.trans hIn.1)
    have hZero : μ (Ici x)ᶜ = 0 := measure_mono_null hComp hSuppR
    have hEq := measure_add_measure_compl (s := Ici x) (μ := μ) measurableSet_Ici
    rw [hZero, add_zero, hμTot] at hEq
    rw [measureReal_def, hEq, ENNReal.toReal_ofReal hM0.le]
  have hRight : ∀ x : ℝ, R ≤ x → T x = 0 := by
    intro x hx
    dsimp only [T]
    have hSub : Ici x ⊆ {R} ∪ (Icc (-R) R)ᶜ := by
      intro z hz
      by_cases hEq : z = R
      · exact Or.inl hEq
      · exact Or.inr fun hIn => hEq (le_antisymm hIn.2 (hx.trans hz))
    -- Because `T` is continuous (Lipschitz) and vanishes on `Ioi R`, `T R = 0`!
    have hGt (w : ℝ) (hw : R < w) : T w = 0 := by
      dsimp only [T]
      have hSubW : Ici w ⊆ (Icc (-R) R)ᶜ := fun z (hz : w ≤ z) (hIn : -R ≤ z ∧ z ≤ R) => by
        linarith only [hw, hz, hIn.2]
      rw [measureReal_def, measure_mono_null hSubW hSuppR, ENNReal.toReal_zero]
    by_cases hEq : x = R
    · subst hEq
      apply le_antisymm _ ENNReal.toReal_nonneg
      by_contra! hPos
      let h : ℝ := δ * T R / 2
      have hhPos : 0 < h := div_pos (mul_pos hδ hPos) (by norm_num)
      have h1 := hLip R (R + h) (by linarith)
      rw [hGt (R + h) (by linarith), sub_zero, add_sub_cancel_left] at h1
      have h2 : (1 / δ) * h = T R / 2 := by dsimp only [h]; field_simp [hδ.ne']
      dsimp only [T] at h1 h2
      rw [measureReal_def] at h1 h2
      linarith only [h1, h2, hPos]
    · exact hGt x (lt_of_le_of_ne hx (Ne.symm hEq))
  obtain ⟨μ', ρ', _, hUniv', hTail', _, hρInt, hρWD, hρBnd⟩ :=
    measure_of_lipschitz_antitone_tail hM0.le hR0 (by positivity : (0 : ℝ) ≤ 1 / δ)
      hAnti hLip hLeft hRight
  have hEqμ : μ = μ' := measure_eq_of_tallTailApprox (by rw [hμTot]; exact ENNReal.ofReal_ne_top)
    (by rw [hUniv']; exact ENNReal.ofReal_ne_top) fun ε hε z => by
      dsimp only
      rw [hTail' (z + ε), hTail' (z - ε)]
      exact ⟨(sub_le_self _ hε.le).trans (hAnti (by linarith only [hε])),
        (hAnti (by linarith only [hε])).trans (le_add_of_nonneg_right hε.le)⟩
  let ρ : ℝ → ℝ := (Icc (-R) R).indicator ρ'
  refine ⟨ρ, hρInt.indicator measurableSet_Icc, ?_, ?_, ?_⟩
  · change μ = _
    rw [hEqμ, hρWD]
    refine withDensity_congr_ae ?_
    have hZeroAE : ∀ᵐ x ∂volume, x ∈ (Icc (-R) R)ᶜ → ENNReal.ofReal (ρ' x) = 0 := by
      have h0 : (volume.withDensity fun x => ENNReal.ofReal (ρ' x)) (Icc (-R) R)ᶜ = 0 := by
        rw [← hρWD, ← hEqμ]; exact hSuppR
      rw [withDensity_apply _ measurableSet_Icc.compl,
        lintegral_eq_zero_iff' (hρInt.aemeasurable.ennreal_ofReal.restrict)] at h0
      change ∀ᵐ x ∂volume.restrict (Icc (-R) R)ᶜ, ENNReal.ofReal (ρ' x) = 0 at h0
      rw [ae_restrict_iff' measurableSet_Icc.compl] at h0
      exact h0
    filter_upwards [hZeroAE] with x hx
    by_cases hIn : x ∈ Icc (-R) R
    · dsimp only [ρ]; rw [indicator_of_mem hIn]
    · dsimp only [ρ]; rw [indicator_of_notMem hIn, ENNReal.ofReal_zero, hx hIn]
  · intro x
    dsimp only [ρ]
    by_cases hIn : x ∈ Icc (-R) R
    · rw [indicator_of_mem hIn]; exact hρBnd x
    · rw [indicator_of_notMem hIn]; exact ⟨le_rfl, by positivity⟩
  · intro x hx
    dsimp only [ρ]
    refine indicator_of_notMem (fun hIn => ?_) _
    have hAbs : |x| ≤ R := abs_le.mpr hIn
    linarith only [hx, hAbs]

/-- Helper: indicator of a function `ContinuousOn` an open set is Borel measurable. -/
private theorem measurable_indicator_of_continuousOn_open {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {U : Set α} {f : α → ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  classical
  refine measurable_of_isOpen fun V hV => ?_
  have hPre : U.indicator f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx, indicator_of_mem]
    · by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0, indicator_of_notMem]
  rw [hPre]
  refine MeasurableSet.union ?_ ?_
  · exact (hf.isOpen_inter_preimage hU hV).measurableSet
  · split_ifs
    · exact hU.measurableSet.compl
    · exact MeasurableSet.empty

/-- Canonical jointly Borel-measurable density of a `TallBridgeRegularLimit`, obtained
as the right Lebesgue derivative of its tail function on `(0, 1) × ℝ`. -/
def regularLimitDensity (ν : UnitTime → Measure ℝ) (t x : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then
    (limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
      ((ν (clampUnitTime t)).real (Ici x) -
       (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1)))))) atTop).toReal
  else 0

/-- Complete properties of `regularLimitDensity ν` for any `TallBridgeRegularLimit L G H ν`. -/
theorem regularLimitDensity_props {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) :
    let ρ := regularLimitDensity ν
    Measurable (Function.uncurry ρ) ∧
    (∀ t x, 0 ≤ ρ t x) ∧
    (∃ R_s > (0 : ℝ), ∀ t x, (t ∉ Ioo (0 : ℝ) 1 ∨ R_s < |x|) → ρ t x = 0) ∧
    (∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C_δ > (0 : ℝ),
      ∀ t ∈ Icc δ (1 - δ), ∀ x : ℝ, ρ t x ≤ C_δ) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      Integrable (ρ t) volume ∧
      ν (clampUnitTime t) = volume.withDensity (fun x => ENNReal.ofReal (ρ t x))) := by
  intro ρ
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  obtain ⟨C_h, hChPos, hHolder⟩ := hReg.holder
  -- Helper: Lipschitz constant for `x ↦ (ν (clampUnitTime t)).real (Ici x)` on `t ∈ [δ, 1 - δ]`
  have hTailLip : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C_δ > (0 : ℝ),
      ∀ t ∈ Icc δ (1 - δ), ∀ x y : ℝ, x ≤ y →
        (ν (clampUnitTime t)).real (Ici x) - (ν (clampUnitTime t)).real (Ici y) ≤ C_δ * (y - x) := by
    intro δ hδ
    obtain ⟨C_δ, hCδPos, hIntD⟩ := hReg.interiorDensity δ hδ
    refine ⟨C_δ, hCδPos, fun t ht x y hxy => ?_⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le.trans ht.1, ht.2.trans (by linarith [hδ.1])⟩
    have htc := clampUnitTime_eq ht01
    obtain ⟨ρt, hρtInt, hρtWD, hρtBnd⟩ :=
      hIntD (clampUnitTime t) (by rw [htc]; exact ht.1) (by rw [htc]; exact ht.2)
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) :=
      ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hSub : (ν (clampUnitTime t)).real (Ici x) - (ν (clampUnitTime t)).real (Ici y) =
        (ν (clampUnitTime t)).real (Ico x y) := by
      have hDisj : Disjoint (Ico x y) (Ici y) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
      have hAdd := measureReal_union (μ := ν (clampUnitTime t)) hDisj measurableSet_Ici
      rw [Ico_union_Ici_eq_Ici hxy] at hAdd
      linarith only [hAdd]
    rw [hSub, measureReal_def, hρtWD, withDensity_apply _ measurableSet_Ico]
    have hLe : (∫⁻ u in Ico x y, ENNReal.ofReal (ρt u)) ≤ ENNReal.ofReal (C_δ * (y - x)) := by
      calc (∫⁻ u in Ico x y, ENNReal.ofReal (ρt u))
          ≤ ∫⁻ _ in Ico x y, ENNReal.ofReal C_δ :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hρtBnd u).2
        _ = ENNReal.ofReal C_δ * volume (Ico x y) := setLIntegral_const (Ico x y) (ENNReal.ofReal C_δ)
        _ = ENNReal.ofReal C_δ * ENNReal.ofReal (y - x) := by rw [Real.volume_Ico]
        _ = ENNReal.ofReal (C_δ * (y - x)) := (ENNReal.ofReal_mul hCδPos.le).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCδPos.le (sub_nonneg.mpr hxy)))
  -- Joint continuity of `(t, x) ↦ (ν (clampUnitTime t)).real (Ici x)` on the open set `Ioo 0 1 ×ˢ univ`
  have hTailContOn : ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    intro ⟨t₀, x₀⟩ hp0
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := hp0.1
    let δ : ℝ := min t₀ (1 - t₀) / 2
    have hδPos : 0 < δ := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
    have hδLt : δ < 1 / 2 := by
      have : min t₀ (1 - t₀) ≤ 1 / 2 := by
        by_cases h : t₀ ≤ 1 / 2
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      dsimp only [δ]; linarith
    obtain ⟨C_δ, hCδPos, hLip⟩ := hTailLip δ ⟨hδPos, hδLt⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let r₁ : ℝ := min (δ / 2) (ε / (4 * (C_δ + 1)))
    let r₂ : ℝ := (ε / (4 * (C_δ + 1) * C_h)) ^ (3 : ℝ)
    let r : ℝ := min r₁ r₂
    have hrPos : 0 < r := lt_min (lt_min (half_pos hδPos) (by positivity))
      (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨r, hrPos, fun ⟨t, x⟩ _ hDist => ?_⟩
    have hDistT : |t - t₀| < r := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hDist)
    have hDistX : |x - x₀| < r := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hDist)
    have ht₀Icc : t₀ ∈ Icc δ (1 - δ) := by
      have hMin1 : min t₀ (1 - t₀) ≤ t₀ := min_le_left _ _
      have hMin2 : min t₀ (1 - t₀) ≤ 1 - t₀ := min_le_right _ _
      have h1 : δ ≤ t₀ := by dsimp only [δ]; linarith only [hMin1, ht₀.1]
      have h2 : t₀ ≤ 1 - δ := by dsimp only [δ]; linarith only [hMin2, ht₀.2]
      exact ⟨h1, h2⟩
    have htIcc : t ∈ Icc δ (1 - δ) := by
      have hTd : |t - t₀| < δ / 2 := hDistT.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hAbs := abs_lt.mp hTd
      have h1 : 2 * δ ≤ t₀ := by dsimp only [δ]; linarith [min_le_left t₀ (1 - t₀)]
      have h2 : 2 * δ ≤ 1 - t₀ := by dsimp only [δ]; linarith [min_le_right t₀ (1 - t₀)]
      exact ⟨by linarith, by linarith⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδPos.le.trans htIcc.1, htIcc.2.trans (by linarith)⟩
    have ht₀01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hδPos.le.trans ht₀Icc.1, ht₀Icc.2.trans (by linarith)⟩
    have hXDiff : |(ν (clampUnitTime t)).real (Ici x) - (ν (clampUnitTime t)).real (Ici x₀)| ≤
        C_δ * |x - x₀| := by
      haveI : IsFiniteMeasure (ν (clampUnitTime t)) :=
        ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
      have hAntiT : Antitone (fun z => (ν (clampUnitTime t)).real (Ici z)) :=
        fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
      by_cases hle : x ≤ x₀
      · rw [abs_of_nonneg (sub_nonneg.mpr (hAntiT hle)), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hLip t htIcc x x₀ hle
      · push_neg at hle
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hAntiT hle.le)),
          abs_of_nonneg (sub_nonneg.mpr hle.le)]
        exact hLip t htIcc x₀ x hle.le
    have hTDiff : |(ν (clampUnitTime t)).real (Ici x₀) - (ν (clampUnitTime t₀)).real (Ici x₀)| ≤
        (C_δ + 1) * (C_h * |t - t₀| ^ (1 / 3 : ℝ)) := by
      have hApp := hHolder (clampUnitTime t) (clampUnitTime t₀)
      rw [clampUnitTime_eq ht01, clampUnitTime_eq ht₀01, abs_sub_comm t₀ t] at hApp
      let η := C_h * |t - t₀| ^ (1 / 3 : ℝ)
      have hη0 : 0 ≤ η := mul_nonneg hChPos.le (Real.rpow_nonneg (abs_nonneg _) _)
      have h1 := (hApp x₀).1
      have h2 := (hApp x₀).2
      dsimp only at h1 h2
      have hL1 : (ν (clampUnitTime t₀)).real (Ici x₀) - (ν (clampUnitTime t₀)).real (Ici (x₀ + η)) ≤
          C_δ * η := by
        have := hLip t₀ ht₀Icc x₀ (x₀ + η) (by linarith)
        linarith only [this]
      have hL2 : (ν (clampUnitTime t₀)).real (Ici (x₀ - η)) - (ν (clampUnitTime t₀)).real (Ici x₀) ≤
          C_δ * η := by
        have := hLip t₀ ht₀Icc (x₀ - η) x₀ (by linarith)
        linarith only [this]
      dsimp only [η] at hL1 hL2
      rw [abs_le]
      exact ⟨by linarith only [h1, hL1], by linarith only [h2, hL2]⟩
    have hXSmall : C_δ * |x - x₀| < ε / 2 := by
      have hx1 : |x - x₀| < ε / (4 * (C_δ + 1)) :=
        hDistX.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h1 : C_δ * |x - x₀| < (C_δ + 1) * (ε / (4 * (C_δ + 1))) :=
        mul_lt_mul' (by linarith) hx1 (abs_nonneg _) (by positivity)
      have h2 : (C_δ + 1) * (ε / (4 * (C_δ + 1))) = ε / 4 := by
        field_simp [(by positivity : C_δ + 1 ≠ 0)]
      linarith only [h1, h2, hε]
    have hTSmall : (C_δ + 1) * (C_h * |t - t₀| ^ (1 / 3 : ℝ)) < ε / 2 := by
      have ht1 : |t - t₀| < r₂ := hDistT.trans_le (min_le_right _ _)
      have hPow : |t - t₀| ^ (1 / 3 : ℝ) < ε / (4 * (C_δ + 1) * C_h) := by
        calc |t - t₀| ^ (1 / 3 : ℝ)
            < r₂ ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (abs_nonneg _) ht1 (by norm_num)
          _ = (ε / (4 * (C_δ + 1) * C_h)) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by
              dsimp only [r₂]; rw [← Real.rpow_mul (by positivity)]
          _ = ε / (4 * (C_δ + 1) * C_h) := by norm_num
      have h1 : (C_δ + 1) * (C_h * |t - t₀| ^ (1 / 3 : ℝ)) <
          (C_δ + 1) * (C_h * (ε / (4 * (C_δ + 1) * C_h))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hPow hChPos) (by positivity)
      have h2 : (C_δ + 1) * (C_h * (ε / (4 * (C_δ + 1) * C_h))) = ε / 4 := by
        field_simp [(by positivity : C_δ + 1 ≠ 0), hChPos.ne']
      linarith only [h1, h2, hε]
    rw [Real.dist_eq]
    have hTri := abs_sub_le ((ν (clampUnitTime t)).real (Ici x))
      ((ν (clampUnitTime t)).real (Ici x₀)) ((ν (clampUnitTime t₀)).real (Ici x₀))
    linarith only [hTri, hXDiff, hTDiff, hXSmall, hTSmall]
  -- 1. Joint Borel measurability of `Function.uncurry ρ`
  have hMeas : Measurable (Function.uncurry ρ) := by
    let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
    have hUOpen : IsOpen U := isOpen_Ioo.prod isOpen_univ
    let qm (m : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (U.indicator (fun p : ℝ × ℝ =>
        ((m : ℝ) + 1) * ((ν (clampUnitTime p.1)).real (Ici p.2) -
          (ν (clampUnitTime p.1)).real (Ici (p.2 + 1 / ((m : ℝ) + 1))))) p)
    have hqmMeas (m : ℕ) : Measurable (qm m) := by
      refine (measurable_indicator_of_continuousOn_open hUOpen ?_).ennreal_ofReal
      refine continuousOn_const.mul (hTailContOn.sub ?_)
      refine hTailContOn.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn ?_
      intro p hp; exact ⟨hp.1, mem_univ _⟩
    have hLimMeas : Measurable (fun p : ℝ × ℝ => (limsup (fun m => qm m p) atTop).toReal) :=
      (Measurable.limsup hqmMeas).ennreal_toReal
    have hEq : Function.uncurry ρ = fun p => (limsup (fun m => qm m p) atTop).toReal := by
      funext ⟨t, x⟩
      change ρ t x = _
      dsimp only [ρ, regularLimitDensity, qm, U]
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [if_pos ht]
        congr 2; funext m
        rw [indicator_of_mem (show (t, x) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨ht, mem_univ _⟩)]
      · rw [if_neg ht]
        have hZero : (fun m : ℕ => ENNReal.ofReal ((Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator
            (fun p : ℝ × ℝ => ((m : ℝ) + 1) * ((ν (clampUnitTime p.1)).real (Ici p.2) -
              (ν (clampUnitTime p.1)).real (Ici (p.2 + 1 / ((m : ℝ) + 1))))) (t, x))) =
            fun _ => (0 : ℝ≥0∞) := by
          funext m
          have hOut : (t, x) ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun h => ht h.1
          rw [indicator_of_notMem hOut, ENNReal.ofReal_zero]
        rw [hZero, limsup_const, ENNReal.toReal_zero]
    rw [hEq]; exact hLimMeas
  -- 2. Nonnegativity
  have hNN : ∀ t x, 0 ≤ ρ t x := fun t x => by
    dsimp only [ρ, regularLimitDensity]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  -- 3. Compact support in `Ioo 0 1 × [-R_s, R_s]`
  have hSuppρ : ∀ t x, (t ∉ Ioo (0 : ℝ) 1 ∨ R_s < |x|) → ρ t x = 0 := by
    intro t x hOut
    dsimp only [ρ, regularLimitDensity]
    rcases hOut with ht | hx
    · rw [if_neg ht]
    · split_ifs with ht
      · have hEvZero : ∀ᶠ m : ℕ in atTop,
            ENNReal.ofReal (((m : ℝ) + 1) *
              ((ν (clampUnitTime t)).real (Ici x) -
               (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) = 0 := by
          rcases lt_abs.mp hx with hxHi | hxLo
          · refine Eventually.of_forall fun m => ?_
            have h1 : (ν (clampUnitTime t)).real (Ici x) = 0 := by
              have hSub : Ici x ⊆ (Icc (-R_s) R_s)ᶜ := fun z (hz : x ≤ z) (hIn : -R_s ≤ z ∧ z ≤ R_s) => by
                linarith only [hxHi, hz, hIn.2]
              rw [measureReal_def, measure_mono_null hSub (hSupp _), ENNReal.toReal_zero]
            have h2 : (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))) = 0 := by
              have hPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
              have hSub : Ici (x + 1 / ((m : ℝ) + 1)) ⊆ (Icc (-R_s) R_s)ᶜ :=
                fun z (hz : x + 1 / ((m : ℝ) + 1) ≤ z) (hIn : -R_s ≤ z ∧ z ≤ R_s) => by
                  linarith only [hxHi, hz, hIn.2, hPos]
              rw [measureReal_def, measure_mono_null hSub (hSupp _), ENNReal.toReal_zero]
            rw [h1, h2, sub_self, mul_zero, ENNReal.ofReal_zero]
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-R_s - x))
            filter_upwards [eventually_ge_atTop N] with m hm
            have hGap : 0 < -R_s - x := by linarith only [hxLo]
            have hSmall : 1 / ((m : ℝ) + 1) < -R_s - x := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
              have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hNlt : 1 / (-R_s - x) < (m : ℝ) + 1 := by linarith only [hN, hmN]
              have h1 := (div_lt_iff₀ hGap).mp hNlt
              linarith only [h1]
            have hTotAt (w : ℝ) (hw : w < -R_s) : (ν (clampUnitTime t)).real (Ici w) = M := by
              have hSub : (Ici w)ᶜ ⊆ (Icc (-R_s) R_s)ᶜ :=
                fun z hz (hIn : -R_s ≤ z ∧ z ≤ R_s) => hz (show w ≤ z by linarith only [hw, hIn.1])
              have hZero : ν (clampUnitTime t) (Ici w)ᶜ = 0 :=
                measure_mono_null hSub (hSupp _)
              have hAdd := measure_add_measure_compl (s := Ici w) (μ := ν (clampUnitTime t)) measurableSet_Ici
              rw [hZero, add_zero, hReg.total] at hAdd
              rw [measureReal_def, hAdd, ENNReal.toReal_ofReal hM0.le]
            rw [hTotAt x (by linarith), hTotAt (x + 1 / ((m : ℝ) + 1)) (by linarith),
              sub_self, mul_zero, ENNReal.ofReal_zero]
        have hLim0 : limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
            ((ν (clampUnitTime t)).real (Ici x) -
             (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1)))))) atTop = 0 := by
          rw [limsup_congr hEvZero, limsup_const]
        rw [hLim0, ENNReal.toReal_zero]
      · rfl
  -- 4. Uniform `L^∞` bound on `[δ, 1 - δ]`
  have hUnifBnd : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C_δ > (0 : ℝ),
      ∀ t ∈ Icc δ (1 - δ), ∀ x : ℝ, ρ t x ≤ C_δ := by
    intro δ hδ
    obtain ⟨C_δ, hCδPos, hLip⟩ := hTailLip δ hδ
    refine ⟨C_δ, hCδPos, fun t ht x => ?_⟩
    dsimp only [ρ, regularLimitDensity]
    split_ifs with htIoo
    · have hTermLe (m : ℕ) : ENNReal.ofReal (((m : ℝ) + 1) *
          ((ν (clampUnitTime t)).real (Ici x) -
           (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) ≤ ENNReal.ofReal C_δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hInvPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have h1 := hLip t ht x (x + 1 / ((m : ℝ) + 1)) (by linarith)
        rw [add_sub_cancel_left] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hPos.le
        refine h2.trans_eq ?_
        field_simp [hPos.ne']
      have hLimLe : limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
          ((ν (clampUnitTime t)).real (Ici x) -
           (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1)))))) atTop ≤ ENNReal.ofReal C_δ :=
        limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hTermLe)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLimLe).trans_eq (ENNReal.toReal_ofReal hCδPos.le)
    · exact hCδPos.le
  -- 5. Agreement `ν (clampUnitTime t) = volume.withDensity (ofReal ∘ ρ t)` for every `t ∈ (0, 1)`
  have hWD : ∀ t ∈ Ioo (0 : ℝ) 1,
      Integrable (ρ t) volume ∧
      ν (clampUnitTime t) = volume.withDensity (fun x => ENNReal.ofReal (ρ t x)) := by
    intro t ht
    let δ : ℝ := min t (1 - t) / 2
    have hδPos : 0 < δ := half_pos (lt_min ht.1 (sub_pos.mpr ht.2))
    have hδLt : δ < 1 / 2 := by
      have : min t (1 - t) ≤ 1 / 2 := by
        by_cases h : t ≤ 1 / 2
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      dsimp only [δ]; linarith
    have htIcc : t ∈ Icc δ (1 - δ) := by
      have hMin1 : min t (1 - t) ≤ t := min_le_left _ _
      have hMin2 : min t (1 - t) ≤ 1 - t := min_le_right _ _
      exact ⟨by dsimp only [δ]; linarith only [hMin1, ht.1],
        by dsimp only [δ]; linarith only [hMin2, ht.2]⟩
    have htc := clampUnitTime_eq ⟨ht.1.le, ht.2.le⟩
    obtain ⟨C_δ, _, hIntD⟩ := hReg.interiorDensity δ ⟨hδPos, hδLt⟩
    obtain ⟨ρt, hρtInt, hρtWD, hρtBnd⟩ :=
      hIntD (clampUnitTime t) (by rw [htc]; exact htIcc.1) (by rw [htc]; exact htIcc.2)
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) :=
      ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    -- Lebesgue differentiation via `Real.tendsto_Icc_vitaliFamily_right` + `VitaliFamily.ae_tendsto_average`
    have hAE : ρ t =ᵐ[volume] ρt := by
      have hDiff := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
        hρtInt.locallyIntegrable
      filter_upwards [hDiff] with x hx
      have hSeqRight : Tendsto (fun m : ℕ => x + 1 / ((m : ℝ) + 1)) atTop (𝓝[>] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun m => ?_⟩
        · have hInv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [one_div, Function.comp_def] using! tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [add_zero] using tendsto_const_nhds.add hInv
        · show x < x + 1 / ((m : ℝ) + 1)
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
      have hAvg := (hx.comp (Real.tendsto_Icc_vitaliFamily_right x)).comp hSeqRight
      have hAvgEq (m : ℕ) : (⨍ y in Icc x (x + 1 / ((m : ℝ) + 1)), ρt y ∂volume) =
          ((m : ℝ) + 1) * ((ν (clampUnitTime t)).real (Ici x) -
            (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1)))) := by
        have hmPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hLen : 0 < 1 / ((m : ℝ) + 1) := by positivity
        rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
          one_div, inv_inv, smul_eq_mul]
        congr 1
        have hSub : (ν (clampUnitTime t)).real (Ici x) -
            (ν (clampUnitTime t)).real (Ici (x + ((m : ℝ) + 1)⁻¹)) =
            (ν (clampUnitTime t)).real (Ico x (x + ((m : ℝ) + 1)⁻¹)) := by
          have hDisj : Disjoint (Ico x (x + ((m : ℝ) + 1)⁻¹)) (Ici (x + ((m : ℝ) + 1)⁻¹)) :=
            Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
          have hAdd := measureReal_union (μ := ν (clampUnitTime t)) hDisj measurableSet_Ici
          have hInvPos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
          rw [Ico_union_Ici_eq_Ici (by linarith)] at hAdd
          linarith only [hAdd]
        rw [hSub, measureReal_def, hρtWD, withDensity_apply _ measurableSet_Ico,
          ← ofReal_integral_eq_lintegral_ofReal hρtInt.integrableOn (ae_of_all _ fun y => (hρtBnd y).1),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun y _ => (hρtBnd y).1),
          setIntegral_congr_set Ico_ae_eq_Icc]
      have hTend : Tendsto (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
          ((ν (clampUnitTime t)).real (Ici x) -
           (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1)))))) atTop
          (𝓝 (ENNReal.ofReal (ρt x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hAvg.congr hAvgEq)
      dsimp only [ρ, regularLimitDensity]
      rw [if_pos ht, hTend.limsup_eq, ENNReal.toReal_ofReal (hρtBnd x).1]
    refine ⟨hρtInt.congr hAE.symm, ?_⟩
    rw [hρtWD]
    exact withDensity_congr_ae (hAE.symm.mono fun x hx => by dsimp only; rw [hx])
  exact ⟨hMeas, hNN, ⟨R_s, hRsPos, hSuppρ⟩, hUnifBnd, hWD⟩

/-! ### Part 2: Log-Energy, Regularized Triple-Kernel Convergence on `L^∞`, and Duality -/

/-- Logarithmic interaction energy `E[f] = -(1 / 2) ∬ log |x - y| f(x) f(y) dx dy`. -/
def logEnergy (f : ℝ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * f x * f y

/-- `ε`-regularized logarithmic energy `E_ε[f] = -(1 / 4) ∬ log ((x - y)² + ε²) f(x) f(y) dx dy`. -/
def regLogEnergy (ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * f x * f y

/-- `u ↦ |Real.log (|u|)|` is integrable on every compact symmetric interval `[-R, R]`. -/
theorem integrableOn_abs_log_abs_Icc {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun u : ℝ => |Real.log (|u|)|) (Icc (-R) R) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ => Real.log u) volume 0 R :=
    intervalIntegral.intervalIntegrable_log'
  have h2 : IntervalIntegrable (fun u : ℝ => Real.log u) volume (-R) 0 :=
    intervalIntegral.intervalIntegrable_log'
  have h3 : IntervalIntegrable (fun u : ℝ => Real.log u) volume (-R) R := h2.trans h1
  have hAbs : IntervalIntegrable (fun u : ℝ => |Real.log (|u|)|) volume (-R) R := by
    have hEq : (fun u : ℝ => |Real.log (|u|)|) = fun u : ℝ => |Real.log u| := by
      funext u; rw [Real.log_abs]
    rw [hEq]; exact h3.norm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -R ≤ R)] at hAbs
  exact hAbs.congr_set_ae Ioc_ae_eq_Icc.symm

/-- Helper: shifted `|log|x - y||` is integrable on `[-R, R]` with integral `≤ ∫_{-2R}^{2R} |log|u||`. -/
private theorem integrable_shift_abs_log_Icc {R x : ℝ} (hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    IntegrableOn (fun y : ℝ => |Real.log (|x - y|)|) (Icc (-R) R) volume ∧
    (∫ y in Icc (-R) R, |Real.log (|x - y|)|) ≤ ∫ u in Icc (-(2 * R)) (2 * R), |Real.log (|u|)| := by
  have hBase : Integrable ((Icc (-(2 * R)) (2 * R)).indicator (fun u : ℝ => |Real.log (|u|)|)) volume :=
    (integrableOn_abs_log_abs_Icc (by linarith)).integrable_indicator measurableSet_Icc
  have hShift : Integrable (fun y : ℝ => (Icc (-(2 * R)) (2 * R)).indicator (fun u : ℝ => |Real.log (|u|)|) (x - y)) volume :=
    hBase.comp_sub_left x
  have hIntOn : IntegrableOn (fun y : ℝ => |Real.log (|x - y|)|) (Icc (-R) R) volume := by
    refine hShift.integrableOn.mono'
      (Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_const.sub measurable_id))).abs.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_
    have hMem : x - y ∈ Icc (-(2 * R)) (2 * R) := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    rw [indicator_of_mem hMem, Real.norm_eq_abs, abs_abs]
  refine ⟨hIntOn, ?_⟩
  calc (∫ y in Icc (-R) R, |Real.log (|x - y|)|)
      = ∫ y : ℝ, (Icc (-R) R).indicator (fun y => |Real.log (|x - y|)|) y :=
        (integral_indicator measurableSet_Icc).symm
    _ ≤ ∫ y : ℝ, (Icc (-(2 * R)) (2 * R)).indicator (fun u : ℝ => |Real.log (|u|)|) (x - y) := by
        refine integral_mono (hIntOn.integrable_indicator measurableSet_Icc) hShift fun y => ?_
        by_cases hy : y ∈ Icc (-R) R
        · have hMem : x - y ∈ Icc (-(2 * R)) (2 * R) := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
          rw [indicator_of_mem hy, indicator_of_mem hMem]
        · rw [indicator_of_notMem hy]
          exact indicator_nonneg (fun _ _ => abs_nonneg _) _
    _ = ∫ u : ℝ, (Icc (-(2 * R)) (2 * R)).indicator (fun u : ℝ => |Real.log (|u|)|) u :=
        integral_sub_left_eq_self _ volume x
    _ = ∫ u in Icc (-(2 * R)) (2 * R), |Real.log (|u|)| := integral_indicator measurableSet_Icc

/-- `L¹` stability of `logEnergy` on bounded compactly supported measurable functions. -/
theorem logEnergy_sub_abs_le {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {f g : ℝ → ℝ} (hfM : Measurable f) (hgM : Measurable g)
    (hfSupp : ∀ x, R < |x| → f x = 0) (hgSupp : ∀ x, R < |x| → g x = 0)
    (hfBnd : ∀ x, |f x| ≤ B) (hgBnd : ∀ x, |g x| ≤ B) :
    |logEnergy f - logEnergy g| ≤
      B * (∫ u in Icc (-(2 * R)) (2 * R), |Real.log (|u|)|) * ∫ x : ℝ, |f x - g x| := by
  let L_log : ℝ := ∫ u in Icc (-(2 * R)) (2 * R), |Real.log (|u|)|
  have hLlogInt : IntegrableOn (fun u : ℝ => |Real.log (|u|)|) (Icc (-(2 * R)) (2 * R)) volume :=
    integrableOn_abs_log_abs_Icc (by linarith)
  have hLlog0 : 0 ≤ L_log := setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
  -- Helper: for any bounded compactly supported `a, b`, `∬ log|x - y| a(x) b(y)` is integrable on `ℝ × ℝ`
  have hProdInt {a b : ℝ → ℝ} (haM : Measurable a) (hbM : Measurable b)
      (haSupp : ∀ x, R < |x| → a x = 0) (hbSupp : ∀ x, R < |x| → b x = 0)
      (haB : ∀ x, |a x| ≤ B) (hbB : ∀ x, |b x| ≤ B) :
      Integrable (fun p : ℝ × ℝ => Real.log |p.1 - p.2| * a p.1 * b p.2) (volume.prod volume) := by
    have hMeasP : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2| * a p.1 * b p.2)
        (volume.prod volume) :=
      (((Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).mul
        (haM.comp measurable_fst)).mul (hbM.comp measurable_snd)).aestronglyMeasurable
    refine (integrable_prod_iff hMeasP).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
    · dsimp only
      by_cases hx : x ∈ Icc (-R) R
      · have hDom : Integrable (fun y : ℝ => (Icc (-R) R).indicator (fun y => B * B * |Real.log (|x - y|)|) y) volume :=
          IntegrableOn.integrable_indicator ((integrable_shift_abs_log_Icc hR hx).1.const_mul (B * B)) measurableSet_Icc
        refine hDom.mono' (((Real.measurable_log.comp (continuous_abs.measurable.comp
          (measurable_const.sub measurable_id))).mul measurable_const).mul hbM).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ Icc (-R) R
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |a x| * |b y| ≤ B * B := mul_le_mul (haB x) (hbB y) (abs_nonneg _) hB
          calc |Real.log (|x - y|)| * |a x| * |b y|
              = |a x| * |b y| * |Real.log (|x - y|)| := by ring
            _ ≤ B * B * |Real.log (|x - y|)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        · rw [indicator_of_notMem hy, Real.norm_eq_abs]
          have hy0 : b y = 0 := hbSupp y (by
            rw [mem_Icc, not_and_or, not_le, not_le] at hy
            rw [lt_abs]; rcases hy with h | h
            · exact Or.inr (by linarith)
            · exact Or.inl h)
          rw [hy0, mul_zero, abs_zero]
      · have hx0 : a x = 0 := haSupp x (by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rw [lt_abs]; rcases hx with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl h)
        simp [hx0]
    · have hDomX : Integrable (fun x : ℝ => (Icc (-R) R).indicator (fun _ => B * B * L_log) x) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine hDomX.mono' hMeasP.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        have hShiftInt : Integrable (fun y : ℝ => (Icc (-R) R).indicator (fun y => |Real.log (|x - y|)|) y) volume :=
          (integrable_shift_abs_log_Icc hR hx).1.integrable_indicator measurableSet_Icc
        have hYInt : Integrable (fun y : ℝ => ‖Real.log |x - y| * a x * b y‖) volume := by
          refine (hShiftInt.const_mul (B * B)).mono'
            ((((Real.measurable_log.comp (continuous_abs.measurable.comp
              (measurable_const.sub measurable_id))).mul measurable_const).mul hbM).norm).aestronglyMeasurable
            (ae_of_all _ fun y => ?_)
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul]
          by_cases hy : y ∈ Icc (-R) R
          · rw [indicator_of_mem hy]
            calc |Real.log (|x - y|)| * |a x| * |b y|
                = |a x| * |b y| * |Real.log (|x - y|)| := by ring
              _ ≤ B * B * |Real.log (|x - y|)| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (haB x) (hbB y) (abs_nonneg _) hB) (abs_nonneg _)
          · rw [indicator_of_notMem hy, mul_zero]
            have hy0 : b y = 0 := hbSupp y (by
              rw [mem_Icc, not_and_or, not_le, not_le] at hy
              rw [lt_abs]; rcases hy with h | h
              · exact Or.inr (by linarith)
              · exact Or.inl h)
            rw [hy0, abs_zero, mul_zero]
        calc (∫ y : ℝ, ‖Real.log |x - y| * a x * b y‖)
            ≤ ∫ y : ℝ, B * B * (Icc (-R) R).indicator (fun y => |Real.log (|x - y|)|) y := by
              refine integral_mono hYInt (hShiftInt.const_mul (B * B)) fun y => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              by_cases hy : y ∈ Icc (-R) R
              · rw [indicator_of_mem hy]
                calc |Real.log (|x - y|)| * |a x| * |b y|
                    = |a x| * |b y| * |Real.log (|x - y|)| := by ring
                  _ ≤ B * B * |Real.log (|x - y|)| :=
                      mul_le_mul_of_nonneg_right (mul_le_mul (haB x) (hbB y) (abs_nonneg _) hB) (abs_nonneg _)
              · rw [indicator_of_notMem hy, mul_zero]
                have hy0 : b y = 0 := hbSupp y (by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hy
                  rw [lt_abs]; rcases hy with h | h
                  · exact Or.inr (by linarith)
                  · exact Or.inl h)
                rw [hy0, abs_zero, mul_zero]
          _ = B * B * ∫ y in Icc (-R) R, |Real.log (|x - y|)| := by
              rw [integral_const_mul, integral_indicator measurableSet_Icc]
          _ ≤ B * B * L_log := mul_le_mul_of_nonneg_left (integrable_shift_abs_log_Icc hR hx).2 (by positivity)
      · rw [indicator_of_notMem hx]
        have hx0 : a x = 0 := haSupp x (by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rw [lt_abs]; rcases hx with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl h)
        simp [hx0]
  have hIntFF := hProdInt hfM hfM hfSupp hfSupp hfBnd hfBnd
  have hIntGG := hProdInt hgM hgM hgSupp hgSupp hgBnd hgBnd
  have hIntFG := hProdInt hfM hgM hfSupp hgSupp hfBnd hgBnd
  have hIntGF := hProdInt hgM hfM hgSupp hfSupp hgBnd hfBnd
  -- Symmetry `∬ log|x - y| f(x) g(y) = ∬ log|x - y| g(x) f(y)`
  have hSymm : (∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * f x * g y) =
      ∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * g x * f y := by
    rw [integral_integral_swap hIntFG]
    congr 1; funext y; congr 1; funext x
    rw [abs_sub_comm]; ring
  -- Difference identity: `logEnergy f - logEnergy g = -(1/2) ∫ x, (f x - g x) * ∫ y, log|x - y| * (f y + g y)`
  have hDiffEq : logEnergy f - logEnergy g =
      -(1 / 2 : ℝ) * ∫ x : ℝ, (f x - g x) * ∫ y : ℝ, Real.log |x - y| * (f y + g y) := by
    have h1 : (∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * f x * f y) -
        (∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * g x * g y) =
        ((∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * f x * f y) -
         (∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * g x * f y)) +
        ((∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * f x * g y) -
         (∫ x : ℝ, ∫ y : ℝ, Real.log |x - y| * g x * g y)) := by linarith only [hSymm]
    unfold logEnergy
    rw [← mul_sub, h1]
    congr 1
    have hFFL : Integrable (fun x : ℝ => ∫ y : ℝ, Real.log |x - y| * f x * f y) volume := hIntFF.integral_prod_left
    have hGFL : Integrable (fun x : ℝ => ∫ y : ℝ, Real.log |x - y| * g x * f y) volume := hIntGF.integral_prod_left
    have hFGL : Integrable (fun x : ℝ => ∫ y : ℝ, Real.log |x - y| * f x * g y) volume := hIntFG.integral_prod_left
    have hGGL : Integrable (fun x : ℝ => ∫ y : ℝ, Real.log |x - y| * g x * g y) volume := hIntGG.integral_prod_left
    have hSub1 : Integrable (fun a : ℝ => (∫ y : ℝ, Real.log |a - y| * f a * f y) -
        (∫ y : ℝ, Real.log |a - y| * g a * f y)) volume := hFFL.sub hGFL
    have hSub2 : Integrable (fun a : ℝ => (∫ y : ℝ, Real.log |a - y| * f a * g y) -
        (∫ y : ℝ, Real.log |a - y| * g a * g y)) volume := hFGL.sub hGGL
    rw [← integral_sub hFFL hGFL, ← integral_sub hFGL hGGL, ← integral_add hSub1 hSub2]
    refine integral_congr_ae ?_
    filter_upwards [hIntFF.prod_right_ae, hIntGF.prod_right_ae,
      hIntFG.prod_right_ae, hIntGG.prod_right_ae] with x hff hgf hfg hgg
    have hff' : Integrable (fun y : ℝ => Real.log |x - y| * f x * f y) volume := hff
    have hgf' : Integrable (fun y : ℝ => Real.log |x - y| * g x * f y) volume := hgf
    have hfg' : Integrable (fun y : ℝ => Real.log |x - y| * f x * g y) volume := hfg
    have hgg' : Integrable (fun y : ℝ => Real.log |x - y| * g x * g y) volume := hgg
    have hs1 : Integrable (fun y : ℝ => Real.log |x - y| * f x * f y - Real.log |x - y| * g x * f y) volume := hff'.sub hgf'
    have hs2 : Integrable (fun y : ℝ => Real.log |x - y| * f x * g y - Real.log |x - y| * g x * g y) volume := hfg'.sub hgg'
    rw [← integral_sub hff' hgf', ← integral_sub hfg' hgg', ← integral_add hs1 hs2, ← integral_const_mul]
    congr 1; funext y; ring
  -- Bound the inner integral `|∫ y, log|x - y| * (f y + g y)| ≤ 2 * B * L_log` for `x ∈ [-R, R]`
  have hInnerBnd (x : ℝ) (hx : x ∈ Icc (-R) R) :
      |∫ y : ℝ, Real.log |x - y| * (f y + g y)| ≤ 2 * B * L_log := by
    have hShiftInt : Integrable (fun y : ℝ => (Icc (-R) R).indicator (fun y => |Real.log (|x - y|)|) y) volume :=
      (integrable_shift_abs_log_Icc hR hx).1.integrable_indicator measurableSet_Icc
    have hYInt : Integrable (fun y : ℝ => Real.log |x - y| * (f y + g y)) volume := by
      refine (hShiftInt.const_mul (2 * B)).mono'
        ((Real.measurable_log.comp (continuous_abs.measurable.comp
          (measurable_const.sub measurable_id))).mul (hfM.add hgM)).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Icc (-R) R
      · rw [indicator_of_mem hy]
        have hfg : |f y + g y| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [hfBnd y, hgBnd y])
        calc |Real.log (|x - y|)| * |f y + g y|
            = |f y + g y| * |Real.log (|x - y|)| := mul_comm _ _
          _ ≤ (2 * B) * |Real.log (|x - y|)| := mul_le_mul_of_nonneg_right hfg (abs_nonneg _)
      · rw [indicator_of_notMem hy, mul_zero]
        have hyOut : R < |y| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rw [lt_abs]; rcases hy with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl h
        rw [hfSupp y hyOut, hgSupp y hyOut, add_zero, abs_zero, mul_zero]
    calc |∫ y : ℝ, Real.log |x - y| * (f y + g y)|
        = ‖∫ y : ℝ, Real.log |x - y| * (f y + g y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : ℝ, ‖Real.log |x - y| * (f y + g y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, 2 * B * (Icc (-R) R).indicator (fun y => |Real.log (|x - y|)|) y := by
          refine integral_mono hYInt.norm (hShiftInt.const_mul (2 * B)) fun y => ?_
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hy : y ∈ Icc (-R) R
          · rw [indicator_of_mem hy]
            have hfg : |f y + g y| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [hfBnd y, hgBnd y])
            calc |Real.log (|x - y|)| * |f y + g y|
                = |f y + g y| * |Real.log (|x - y|)| := mul_comm _ _
              _ ≤ (2 * B) * |Real.log (|x - y|)| := mul_le_mul_of_nonneg_right hfg (abs_nonneg _)
          · rw [indicator_of_notMem hy, mul_zero]
            have hyOut : R < |y| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hy
              rw [lt_abs]; rcases hy with h | h
              · exact Or.inr (by linarith)
              · exact Or.inl h
            rw [hfSupp y hyOut, hgSupp y hyOut, add_zero, abs_zero, mul_zero]
      _ = 2 * B * ∫ y in Icc (-R) R, |Real.log (|x - y|)| := by
          rw [integral_const_mul, integral_indicator measurableSet_Icc]
      _ ≤ 2 * B * L_log := mul_le_mul_of_nonneg_left (integrable_shift_abs_log_Icc hR hx).2 (by positivity)
  have hDiffInt : Integrable (fun x : ℝ => |f x - g x|) volume := by
    have hDom : Integrable (fun x : ℝ => (Icc (-R) R).indicator (fun _ => 2 * B) x) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hDom.mono' (hfM.sub hgM).abs.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]; exact (abs_sub _ _).trans (by linarith [hfBnd x, hgBnd x])
    · rw [indicator_of_notMem hx]
      have hxOut : R < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rw [lt_abs]; rcases hx with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
      rw [hfSupp x hxOut, hgSupp x hxOut, sub_self, abs_zero]
  have hOutInt : Integrable (fun x : ℝ => (f x - g x) * ∫ y : ℝ, Real.log |x - y| * (f y + g y)) volume := by
    have hEqAE : (fun x : ℝ => (f x - g x) * ∫ y : ℝ, Real.log |x - y| * (f y + g y)) =ᵐ[volume]
        fun x => ((∫ y : ℝ, Real.log |x - y| * f x * f y) - (∫ y : ℝ, Real.log |x - y| * g x * f y)) +
          ((∫ y : ℝ, Real.log |x - y| * f x * g y) - (∫ y : ℝ, Real.log |x - y| * g x * g y)) := by
      filter_upwards [hIntFF.prod_right_ae, hIntGF.prod_right_ae,
        hIntFG.prod_right_ae, hIntGG.prod_right_ae] with x hff hgf hfg hgg
      have hff' : Integrable (fun y : ℝ => Real.log |x - y| * f x * f y) volume := hff
      have hgf' : Integrable (fun y : ℝ => Real.log |x - y| * g x * f y) volume := hgf
      have hfg' : Integrable (fun y : ℝ => Real.log |x - y| * f x * g y) volume := hfg
      have hgg' : Integrable (fun y : ℝ => Real.log |x - y| * g x * g y) volume := hgg
      have hs1 : Integrable (fun y : ℝ => Real.log |x - y| * f x * f y - Real.log |x - y| * g x * f y) volume := hff'.sub hgf'
      have hs2 : Integrable (fun y : ℝ => Real.log |x - y| * f x * g y - Real.log |x - y| * g x * g y) volume := hfg'.sub hgg'
      rw [← integral_sub hff' hgf', ← integral_sub hfg' hgg', ← integral_add hs1 hs2, ← integral_const_mul]
      congr 1; funext y; ring
    exact ((hIntFF.integral_prod_left.sub hIntGF.integral_prod_left).add
      (hIntFG.integral_prod_left.sub hIntGG.integral_prod_left)).congr hEqAE.symm
  rw [hDiffEq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ x : ℝ, (f x - g x) * ∫ y : ℝ, Real.log |x - y| * (f y + g y)|
      ≤ (1 / 2 : ℝ) * ∫ x : ℝ, |(f x - g x) * ∫ y : ℝ, Real.log |x - y| * (f y + g y)| :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : ℝ => (f x - g x) * ∫ y : ℝ, Real.log |x - y| * (f y + g y))) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ x : ℝ, (2 * B * L_log) * |f x - g x| := by
        refine mul_le_mul_of_nonneg_left (integral_mono hOutInt.abs (hDiffInt.const_mul _) fun x => ?_) (by norm_num)
        rw [abs_mul]
        by_cases hx : x ∈ Icc (-R) R
        · calc |f x - g x| * |∫ y : ℝ, Real.log |x - y| * (f y + g y)|
              ≤ |f x - g x| * (2 * B * L_log) := mul_le_mul_of_nonneg_left (hInnerBnd x hx) (abs_nonneg _)
            _ = (2 * B * L_log) * |f x - g x| := mul_comm _ _
        · have hxOut : R < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx
            rw [lt_abs]; rcases hx with h | h
            · exact Or.inr (by linarith)
            · exact Or.inl h
          rw [hfSupp x hxOut, hgSupp x hxOut, sub_self, abs_zero, zero_mul, mul_zero]
    _ = B * L_log * ∫ x : ℝ, |f x - g x| := by rw [integral_const_mul]; ring

/-- Regularized log-energy `regLogEnergy ε f` converges to `logEnergy f` as `ε → 0⁺`
for any bounded compactly supported measurable function `f`. -/
theorem tendsto_regLogEnergy {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hfM : Measurable f)
    (hfSupp : ∀ x, R < |x| → f x = 0) (hfBnd : ∀ x, |f x| ≤ B) :
    Tendsto (fun ε : ℝ => regLogEnergy ε f) (𝓝[>] 0) (𝓝 (logEnergy f)) := by
  let L_log : ℝ := ∫ u in Icc (-(2 * R)) (2 * R), |Real.log (|u|)|
  have hLlogInt : IntegrableOn (fun u : ℝ => |Real.log (|u|)|) (Icc (-(2 * R)) (2 * R)) volume :=
    integrableOn_abs_log_abs_Icc (by linarith)
  -- Rewrite both `regLogEnergy ε f` and `logEnergy f` as integrals over `ℝ × ℝ`
  have hLogDom (x y : ℝ) (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (hxy : x ≠ y)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      |(1 / 2 : ℝ) * Real.log ((x - y) ^ 2 + ε ^ 2)| ≤
        |Real.log (|x - y|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1) := by
    have hDiffPos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hDiffLe : |x - y| ≤ 2 * R := by
      rw [abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hLo : |x - y| ^ 2 ≤ (x - y) ^ 2 + ε ^ 2 := by rw [sq_abs]; linarith [sq_nonneg ε]
    have hHi : (x - y) ^ 2 + ε ^ 2 ≤ (2 * R) ^ 2 + 1 := by
      have h1 : (x - y) ^ 2 ≤ (2 * R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDiffLe 2
      have h2 : ε ^ 2 ≤ 1 := by nlinarith
      linarith
    have hLogLo : 2 * Real.log |x - y| ≤ Real.log ((x - y) ^ 2 + ε ^ 2) := by
      calc 2 * Real.log |x - y| = Real.log (|x - y| ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((x - y) ^ 2 + ε ^ 2) := Real.log_le_log (sq_pos_of_pos hDiffPos) hLo
    have hLogHi : Real.log ((x - y) ^ 2 + ε ^ 2) ≤ Real.log ((2 * R) ^ 2 + 1) :=
      Real.log_le_log (by positivity) hHi
    have hC0 : 0 ≤ Real.log ((2 * R) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
    have hNegAbs := neg_abs_le (Real.log |x - y|)
    have hAbsLog : |Real.log ((x - y) ^ 2 + ε ^ 2)| ≤ 2 * |Real.log (|x - y|)| + Real.log ((2 * R) ^ 2 + 1) :=
      abs_le.mpr ⟨by linarith only [hLogLo, hNegAbs, hC0], by linarith only [hLogHi, abs_nonneg (Real.log |x - y|)]⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hAbsLog]
  let dom (p : ℝ × ℝ) : ℝ :=
    (Icc (-R) R ×ˢ Icc (-R) R).indicator
      (fun p => B ^ 2 * (|Real.log (|p.1 - p.2|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1))) p
  have hDomInt : Integrable dom (volume.prod volume) := by
    have hMeasD : AEStronglyMeasurable dom (volume.prod volume) := by
      refine ((measurable_const.mul ((Real.measurable_log.comp
        (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).abs.add
        measurable_const)).indicator (measurableSet_Icc.prod measurableSet_Icc)).aestronglyMeasurable
    refine (integrable_prod_iff hMeasD).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
    · by_cases hx : x ∈ Icc (-R) R
      · have hShift : IntegrableOn (fun y : ℝ => |Real.log (|x - y|)|) (Icc (-R) R) volume :=
          (integrable_shift_abs_log_Icc hR hx).1
        have hEqY : (fun y => dom (x, y)) =
            (Icc (-R) R).indicator (fun y => B ^ 2 * (|Real.log (|x - y|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1))) := by
          funext y; dsimp only [dom]
          by_cases hy : y ∈ Icc (-R) R
          · rw [indicator_of_mem (show (x, y) ∈ Icc (-R) R ×ˢ Icc (-R) R from ⟨hx, hy⟩), indicator_of_mem hy]
          · rw [indicator_of_notMem (show (x, y) ∉ Icc (-R) R ×ˢ Icc (-R) R from fun h => hy h.2), indicator_of_notMem hy]
        rw [hEqY]
        exact IntegrableOn.integrable_indicator
          ((hShift.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul (B ^ 2))
          measurableSet_Icc
      · have hEqY : (fun y => dom (x, y)) = fun _ => (0 : ℝ) := by
          funext y; dsimp only [dom]; rw [indicator_of_notMem (show (x, y) ∉ Icc (-R) R ×ˢ Icc (-R) R from fun h => hx h.1)]
        rw [hEqY]; exact integrable_zero _ _ _
    · have hDomX : Integrable (fun x : ℝ => (Icc (-R) R).indicator
          (fun _ => B ^ 2 * (L_log + (2 * R) * ((1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1)))) x) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine hDomX.mono' hMeasD.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        have hShift := integrable_shift_abs_log_Icc hR hx
        have hC0 : 0 ≤ Real.log ((2 * R) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
        have hEqN : (fun y => ‖dom (x, y)‖) =
            (Icc (-R) R).indicator (fun y => B ^ 2 * (|Real.log (|x - y|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1))) := by
          funext y; dsimp only [dom]
          by_cases hy : y ∈ Icc (-R) R
          · rw [indicator_of_mem (show (x, y) ∈ Icc (-R) R ×ˢ Icc (-R) R from ⟨hx, hy⟩), indicator_of_mem hy,
              Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [indicator_of_notMem (show (x, y) ∉ Icc (-R) R ×ˢ Icc (-R) R from fun h => hy h.2), indicator_of_notMem hy, norm_zero]
        rw [hEqN, integral_indicator measurableSet_Icc, integral_const_mul,
          integral_add hShift.1 (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -R ≤ R),
          show R - -R = 2 * R by ring]
        exact mul_le_mul_of_nonneg_left (add_le_add_left hShift.2 _) (sq_nonneg B)
      · rw [indicator_of_notMem hx]
        have hEqN : (fun y => ‖dom (x, y)‖) = fun _ => (0 : ℝ) := by
          funext y; dsimp only [dom]; rw [indicator_of_notMem (show (x, y) ∉ Icc (-R) R ×ˢ Icc (-R) R from fun h => hx h.1), norm_zero]
        rw [hEqN, integral_zero]
  have hDiagNull : (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hDiagMeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [Measure.prod_apply hDiagMeas]
    have hZero (x : ℝ) : volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      have hPre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hPre, Real.volume_singleton]
    simp_rw [hZero, lintegral_zero]
  have hLimProd : Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ,
        (1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * f p.1 * f p.2 ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ p : ℝ × ℝ, Real.log |p.1 - p.2| * f p.1 * f p.2 ∂volume.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hDomInt ?_
    · refine Eventually.of_forall fun ε => ?_
      exact (((measurable_const.mul (Real.measurable_log.comp
        (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const))).mul
        (hfM.comp measurable_fst)).mul (hfM.comp measurable_snd)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      have hAE : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.1 ≠ p.2 := by
        rw [ae_iff]; simpa only [Classical.not_not] using hDiagNull
      filter_upwards [hAE] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hMem : p ∈ Icc (-R) R ×ˢ Icc (-R) R
      · dsimp only [dom]; rw [indicator_of_mem hMem]
        have h1 := hLogDom p.1 p.2 hMem.1 hMem.2 hp hε.1 hε.2
        have h2 : |f p.1| * |f p.2| ≤ B ^ 2 := by
          rw [sq]; exact mul_le_mul (hfBnd p.1) (hfBnd p.2) (abs_nonneg _) hB
        calc |(1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2 + ε ^ 2)| * |f p.1| * |f p.2|
            = (|f p.1| * |f p.2|) * |(1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2 + ε ^ 2)| := by ring
          _ ≤ B ^ 2 * (|Real.log (|p.1 - p.2|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1)) :=
              mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg B)
      · dsimp only [dom]; rw [indicator_of_notMem hMem]
        have hOut : R < |p.1| ∨ R < |p.2| := by
          rw [mem_prod, not_and_or] at hMem
          rcases hMem with h1 | h2
          · left; rw [mem_Icc, not_and_or, not_le, not_le] at h1
            rw [lt_abs]; rcases h1 with h | h; exact Or.inr (by linarith); exact Or.inl h
          · right; rw [mem_Icc, not_and_or, not_le, not_le] at h2
            rw [lt_abs]; rcases h2 with h | h; exact Or.inr (by linarith); exact Or.inl h
        rcases hOut with h1 | h2
        · rw [hfSupp p.1 h1, abs_zero, mul_zero, zero_mul]
        · rw [hfSupp p.2 h2, abs_zero, mul_zero]
    · have hAE : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.1 ≠ p.2 := by
        rw [ae_iff]; simpa only [Classical.not_not] using hDiagNull
      filter_upwards [hAE] with p hp
      have hPos : 0 < (p.1 - p.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
      have hArg : Tendsto (fun ε : ℝ => (p.1 - p.2) ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 ((p.1 - p.2) ^ 2)) := by
        have h0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 2
        simpa only [add_zero] using tendsto_const_nhds.add h0
      have hLog := (Real.continuousAt_log hPos.ne').tendsto.comp hArg
      have hEqLog : (1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2) = Real.log |p.1 - p.2| := by
        rw [← sq_abs, Real.log_pow]; push_cast; ring
      have hLim := ((hLog.const_mul (1 / 2 : ℝ)).mul_const (f p.1)).mul_const (f p.2)
      rwa [hEqLog] at hLim
  -- Rewrite Fubini on both sides
  have hIntLim : Integrable (fun p : ℝ × ℝ => Real.log |p.1 - p.2| * f p.1 * f p.2) (volume.prod volume) := by
    refine hDomInt.mono' (((Real.measurable_log.comp (continuous_abs.measurable.comp
      (measurable_fst.sub measurable_snd))).mul (hfM.comp measurable_fst)).mul
      (hfM.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hMem : p ∈ Icc (-R) R ×ˢ Icc (-R) R
    · dsimp only [dom]; rw [indicator_of_mem hMem]
      have hC0 : 0 ≤ Real.log ((2 * R) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
      have h2 : |f p.1| * |f p.2| ≤ B ^ 2 := by
        rw [sq]; exact mul_le_mul (hfBnd p.1) (hfBnd p.2) (abs_nonneg _) hB
      calc |Real.log (|p.1 - p.2|)| * |f p.1| * |f p.2|
          = (|f p.1| * |f p.2|) * |Real.log (|p.1 - p.2|)| := by ring
        _ ≤ B ^ 2 * (|Real.log (|p.1 - p.2|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1)) :=
            mul_le_mul h2 (by linarith) (abs_nonneg _) (sq_nonneg B)
    · dsimp only [dom]; rw [indicator_of_notMem hMem]
      have hOut : R < |p.1| ∨ R < |p.2| := by
        rw [mem_prod, not_and_or] at hMem
        rcases hMem with h1 | h2
        · left; rw [mem_Icc, not_and_or, not_le, not_le] at h1
          rw [lt_abs]; rcases h1 with h | h; exact Or.inr (by linarith); exact Or.inl h
        · right; rw [mem_Icc, not_and_or, not_le, not_le] at h2
          rw [lt_abs]; rcases h2 with h | h; exact Or.inr (by linarith); exact Or.inl h
      rcases hOut with h1 | h2
      · rw [hfSupp p.1 h1, abs_zero, mul_zero, zero_mul]
      · rw [hfSupp p.2 h2, abs_zero, mul_zero]
  rw [integral_prod _ hIntLim] at hLimProd
  refine (hLimProd.const_mul (-(1 / 2 : ℝ))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have hIntε : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * f p.1 * f p.2)
      (volume.prod volume) := by
    have hAE : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.1 ≠ p.2 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hDiagNull
    refine hDomInt.mono' (((measurable_const.mul (Real.measurable_log.comp
      (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const))).mul
      (hfM.comp measurable_fst)).mul (hfM.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [hAE] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hMem : p ∈ Icc (-R) R ×ˢ Icc (-R) R
    · dsimp only [dom]; rw [indicator_of_mem hMem]
      have h1 := hLogDom p.1 p.2 hMem.1 hMem.2 hp hε.1 hε.2
      have h2 : |f p.1| * |f p.2| ≤ B ^ 2 := by
        rw [sq]; exact mul_le_mul (hfBnd p.1) (hfBnd p.2) (abs_nonneg _) hB
      calc |(1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2 + ε ^ 2)| * |f p.1| * |f p.2|
          = (|f p.1| * |f p.2|) * |(1 / 2 : ℝ) * Real.log ((p.1 - p.2) ^ 2 + ε ^ 2)| := by ring
        _ ≤ B ^ 2 * (|Real.log (|p.1 - p.2|)| + (1 / 2 : ℝ) * Real.log ((2 * R) ^ 2 + 1)) :=
            mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg B)
    · dsimp only [dom]; rw [indicator_of_notMem hMem]
      have hOut : R < |p.1| ∨ R < |p.2| := by
        rw [mem_prod, not_and_or] at hMem
        rcases hMem with h1 | h2
        · left; rw [mem_Icc, not_and_or, not_le, not_le] at h1
          rw [lt_abs]; rcases h1 with h | h; exact Or.inr (by linarith); exact Or.inl h
        · right; rw [mem_Icc, not_and_or, not_le, not_le] at h2
          rw [lt_abs]; rcases h2 with h | h; exact Or.inr (by linarith); exact Or.inl h
      rcases hOut with h1 | h2
      · rw [hfSupp p.1 h1, abs_zero, mul_zero, zero_mul]
      · rw [hfSupp p.2 h2, abs_zero, mul_zero]
  rw [integral_prod _ hIntε]
  unfold regLogEnergy
  have hPull : ∀ x : ℝ, (∫ y : ℝ, (1 / 2 : ℝ) * Real.log ((x - y) ^ 2 + ε ^ 2) * f x * f y) =
      (1 / 2 : ℝ) * ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * f x * f y := fun x => by
    rw [← integral_const_mul]; congr 1; funext y; ring
  simp_rw [hPull, integral_const_mul]
  ring

/-- Regularized triple-kernel integral for a density `ρ`. -/
def regTripleKernelInt (ε : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  (ε ^ 4 / 2) * ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ,
    ρ x * ρ y * ρ z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))

/-- Exact scaled 2D triple-Lorentzian integral: independent of `x` and `ε > 0`, equals `π² / 6`. -/
theorem regTripleKernel_inner_exact {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (ε ^ 4 / 2) * (∫ y : ℝ, ∫ z : ℝ,
      1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) =
      Real.pi ^ 2 / 6 := by
  have hInner (y : ℝ) :
      (∫ z : ℝ, 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) =
        (ε⁻¹ ^ 5) * ∫ u : ℝ,
          1 / ((((y - x) / ε - u) ^ 2 + 1) * (u ^ 2 + 1) * (((y - x) / ε) ^ 2 + 1)) := by
    have hShift := integral_add_left_eq_self (μ := volume)
      (fun z : ℝ => 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) x
    rw [← hShift]
    have hScale := Measure.integral_comp_mul_left (g := fun w : ℝ =>
      1 / (((y - (x + w)) ^ 2 + ε ^ 2) * ((x + w - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) ε
    rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at hScale
    have hEq1 : (∫ w : ℝ, 1 / (((y - (x + w)) ^ 2 + ε ^ 2) * ((x + w - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) =
        ε * ∫ u : ℝ, 1 / (((y - (x + ε * u)) ^ 2 + ε ^ 2) * ((x + ε * u - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
      have := congrArg (ε * ·) hScale
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this
      exact this.symm
    rw [hEq1, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext u
    have h1 : ((y - x) / ε - u) ^ 2 + 1 ≠ 0 := by positivity
    have h2 : u ^ 2 + 1 ≠ 0 := by positivity
    have h3 : ((y - x) / ε) ^ 2 + 1 ≠ 0 := by positivity
    have h4 : (y - (x + ε * u)) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have h5 : (x + ε * u - x) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have h6 : (x - y) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp [hε.ne', h1, h2, h3, h4, h5, h6]
    ring
  simp_rw [hInner]
  rw [integral_const_mul]
  have hShiftY := integral_add_left_eq_self (μ := volume)
    (fun y : ℝ => ∫ u : ℝ, 1 / ((((y - x) / ε - u) ^ 2 + 1) * (u ^ 2 + 1) * (((y - x) / ε) ^ 2 + 1))) x
  rw [← hShiftY]
  have hScaleY := Measure.integral_comp_mul_left (g := fun w : ℝ =>
    ∫ u : ℝ, 1 / ((((x + w - x) / ε - u) ^ 2 + 1) * (u ^ 2 + 1) * (((x + w - x) / ε) ^ 2 + 1))) ε
  rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at hScaleY
  have hEqY : (∫ w : ℝ, ∫ u : ℝ, 1 / ((((x + w - x) / ε - u) ^ 2 + 1) * (u ^ 2 + 1) * (((x + w - x) / ε) ^ 2 + 1))) =
      ε * ∫ v : ℝ, ∫ u : ℝ, 1 / (((u - v) ^ 2 + 1) * (v ^ 2 + 1) * (u ^ 2 + 1)) := by
    have := congrArg (ε * ·) hScaleY
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this
    rw [← this]
    congr 2; funext v; congr 1; funext u
    have hv : (x + ε * v - x) / ε = v := by field_simp [hε.ne']; ring
    rw [hv]
    have hsq : (v - u) ^ 2 = (u - v) ^ 2 := by ring
    rw [hsq]; ring
  rw [hEqY, integral_triple_lorentzian]
  field_simp [hε.ne']
  ring

set_option maxHeartbeats 4200000 in
/-- Uniform `L¹` bound for `regTripleKernelInt ε`: for bounded integrable `f, g` with `|f|, |g| ≤ B`,
`|regTripleKernelInt ε f - regTripleKernelInt ε g| ≤ (π² / 2) * B² * ∫ |f - g|`, independent of `ε > 0`. -/
theorem regTripleKernelInt_sub_abs_le {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {f g : ℝ → ℝ} (hfInt : Integrable f volume) (hgInt : Integrable g volume)
    (hfBnd : ∀ x, |f x| ≤ B) (hgBnd : ∀ x, |g x| ≤ B) :
    |regTripleKernelInt ε f - regTripleKernelInt ε g| ≤
      (Real.pi ^ 2 / 2) * B ^ 2 * ∫ x : ℝ, |f x - g x| := by
  let K (x y z : ℝ) : ℝ :=
    (ε ^ 4 / 2) / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
  have hKCont : Continuous (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) := by
    have hX : Continuous (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) := continuous_fst
    have hY : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
    have hZ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
    have hDen (d : ℝ) : 0 < d ^ 2 + ε ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg d) (sq_pos_of_pos hε)
    exact (continuous_const : Continuous (fun _ : ℝ × (ℝ × ℝ) => ε ^ 4 / 2)).div
      (((((hY.sub hZ).pow 2).add_const (ε ^ 2)).mul
        (((hZ.sub hX).pow 2).add_const (ε ^ 2))).mul (((hX.sub hY).pow 2).add_const (ε ^ 2)))
      (fun p => (mul_pos (mul_pos (hDen (p.2.1 - p.2.2)) (hDen (p.2.2 - p.1)))
        (hDen (p.1 - p.2.1))).ne')
  have hKNN (x y z : ℝ) : 0 ≤ K x y z := by dsimp only [K]; positivity
  have hKLe (x y z : ℝ) : K x y z ≤ 1 / (2 * ε ^ 2) := by
    dsimp only [K]
    have h1 : ε ^ 2 ≤ (y - z) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have h2 : ε ^ 2 ≤ (z - x) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have h3 : ε ^ 2 ≤ (x - y) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have hProd : ε ^ 6 ≤ ((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2) := by
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
      linarith only [h123, show ε ^ 2 * ε ^ 2 * ε ^ 2 = ε ^ 6 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hEq : ε ^ 4 / 2 * (2 * ε ^ 2) = ε ^ 6 := by ring
    linarith only [hProd, hEq]
  have hKInt (x : ℝ) : (∫ y : ℝ, ∫ z : ℝ, K x y z) = Real.pi ^ 2 / 6 := by
    have h1 := regTripleKernel_inner_exact hε x
    have hPull : ∀ y : ℝ, (∫ z : ℝ, K x y z) =
        (ε ^ 4 / 2) * ∫ z : ℝ, 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) :=
      fun y => by rw [← integral_const_mul]; congr 1; funext z; dsimp only [K]; ring
    simp_rw [hPull, integral_const_mul]
    exact h1
  have hKSliceCont (x : ℝ) : Continuous (fun p : ℝ × ℝ => K x p.1 p.2) := by
    have hInsert : Continuous (fun p : ℝ × ℝ => (x, p)) :=
      (continuous_const : Continuous (fun _ : ℝ × ℝ => x)).prodMk continuous_id
    exact Continuous.comp
      (g := fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × ℝ => (x, p)) hKCont hInsert
  have hKIntProd (x : ℝ) : Integrable (fun p : ℝ × ℝ => K x p.1 p.2) (volume.prod volume) := by
    have hCont := hKSliceCont x
    have hInv (c : ℝ) : Integrable (fun u : ℝ => ((u - c) ^ 2 + ε ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 := h1.comp_mul_left' (inv_ne_zero hε.ne')
      have h3 := h2.comp_sub_right c
      refine (h3.const_mul (ε ^ 2)⁻¹).congr (ae_of_all _ fun u => ?_)
      have hNe : (u - c) ^ 2 + ε ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', hNe]; ring
    have hInvFlip : Integrable (fun y : ℝ => ((x - y) ^ 2 + ε ^ 2)⁻¹) volume := by
      refine (hInv x).congr (ae_of_all _ fun y => ?_)
      congr 1; ring
    have hDom : Integrable (fun p : ℝ × ℝ => ((ε ^ 2 / 2) * ((x - p.1) ^ 2 + ε ^ 2)⁻¹) *
        ((p.2 - x) ^ 2 + ε ^ 2)⁻¹) (volume.prod volume) :=
      (hInvFlip.const_mul (ε ^ 2 / 2)).mul_prod (hInv x)
    refine hDom.mono' hCont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hKNN x p.1 p.2)]
    dsimp only [K]
    have h1 : ε ^ 2 ≤ (p.1 - p.2) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have hPos2 : 0 < (p.2 - x) ^ 2 + ε ^ 2 := by positivity
    have hPos3 : 0 < (x - p.1) ^ 2 + ε ^ 2 := by positivity
    have hEqR : (ε ^ 2 / 2) * ((x - p.1) ^ 2 + ε ^ 2)⁻¹ * ((p.2 - x) ^ 2 + ε ^ 2)⁻¹ =
        (ε ^ 2 / 2) / (((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2)) := by
      field_simp [hPos2.ne', hPos3.ne']
    rw [hEqR, div_le_div_iff₀ (by positivity) (by positivity)]
    have hMul := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (ε ^ 2 / 2) * (((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2)) by positivity)
    linarith only [hMul, show ε ^ 4 / 2 * (((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2)) =
      ε ^ 2 * ((ε ^ 2 / 2) * (((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2))) by ring,
      show ((p.1 - p.2) ^ 2 + ε ^ 2) * ((ε ^ 2 / 2) * (((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2))) =
        ε ^ 2 / 2 * (((p.1 - p.2) ^ 2 + ε ^ 2) * ((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2)) by ring]
  -- Helper: triple product `a x * b y * c z * K x y z` is integrable on `ℝ × (ℝ × ℝ)`
  have hTripInt {a b c : ℝ → ℝ} (ha : Integrable a volume) (hb : Integrable b volume) (hc : Integrable c volume)
      (haB : ∀ x, |a x| ≤ B) (hbB : ∀ x, |b x| ≤ B) (hcB : ∀ x, |c x| ≤ B) :
      Integrable (fun p : ℝ × (ℝ × ℝ) => a p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2)
        (volume.prod (volume.prod volume)) := by
    have hMeas : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => a p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2)
        (volume.prod (volume.prod volume)) :=
      (((ha.aestronglyMeasurable.comp_fst).mul
        ((hb.aestronglyMeasurable.comp_fst).comp_snd)).mul
        ((hc.aestronglyMeasurable.comp_snd).comp_snd)).mul hKCont.aestronglyMeasurable
    refine (integrable_prod_iff hMeas).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
    · dsimp only
      refine ((hKIntProd x).const_mul (|a x| * B ^ 2)).mono'
        ((((aestronglyMeasurable_const (b := a x)).mul hb.aestronglyMeasurable.comp_fst).mul
          hc.aestronglyMeasurable.comp_snd).mul
          (hKSliceCont x).aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
      have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
        rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
      have hABC : |a x| * |b q.1| * |c q.2| ≤ |a x| * B ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBC (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hABC (hKNN x q.1 q.2)
    · refine (ha.norm.const_mul (B ^ 2 * (Real.pi ^ 2 / 6))).mono'
        hMeas.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs]
      have hIntX : Integrable (fun q : ℝ × ℝ => ‖a x * b q.1 * c q.2 * K x q.1 q.2‖) (volume.prod volume) := by
        refine ((hKIntProd x).const_mul (|a x| * B ^ 2)).mono'
          ((((aestronglyMeasurable_const.mul hb.aestronglyMeasurable.comp_fst).mul
            hc.aestronglyMeasurable.comp_snd).mul
            (hKCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)).norm
          (ae_of_all _ fun q => ?_)
        rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
        have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
          rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
        have hABC : |a x| * |b q.1| * |c q.2| ≤ |a x| * B ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBC (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right hABC (hKNN x q.1 q.2)
      calc (∫ q : ℝ × ℝ, ‖a x * b q.1 * c q.2 * K x q.1 q.2‖ ∂volume.prod volume)
          ≤ ∫ q : ℝ × ℝ, (|a x| * B ^ 2) * K x q.1 q.2 ∂volume.prod volume := by
            refine integral_mono hIntX ((hKIntProd x).const_mul _) fun q => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
            have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
              rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
            have hABC : |a x| * |b q.1| * |c q.2| ≤ |a x| * B ^ 2 := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBC (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right hABC (hKNN x q.1 q.2)
        _ = (|a x| * B ^ 2) * ∫ q : ℝ × ℝ, K x q.1 q.2 ∂volume.prod volume := integral_const_mul _ _
        _ = (|a x| * B ^ 2) * (Real.pi ^ 2 / 6) := by rw [integral_prod _ (hKIntProd x), hKInt x]
        _ = B ^ 2 * (Real.pi ^ 2 / 6) * |a x| := by ring
  -- Rewrite `regTripleKernelInt ε f` as `∫ p, f p.1 * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2`
  have hTripEq {h : ℝ → ℝ} (hh : Integrable h volume) (hhB : ∀ x, |h x| ≤ B) :
      regTripleKernelInt ε h =
        ∫ p : ℝ × (ℝ × ℝ), h p.1 * h p.2.1 * h p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume) := by
    have hI := hTripInt hh hh hh hhB hhB hhB
    rw [integral_prod _ hI]
    unfold regTripleKernelInt
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hI.prod_right_ae] with x hx
    rw [integral_prod _ hx, ← integral_const_mul]
    congr 1; funext y
    rw [← integral_const_mul]
    congr 1; funext z; dsimp only [K]; ring
  -- Bound each of the 3 telescoping terms by `(π² / 6) * B² * ∫ |f - g|`
  have hOneTerm {d b c : ℝ → ℝ} (hd : Integrable d volume) (hb : Integrable b volume) (hc : Integrable c volume)
      (hdB : ∀ x, |d x| ≤ 2 * B) (hbB : ∀ x, |b x| ≤ B) (hcB : ∀ x, |c x| ≤ B) :
      |∫ p : ℝ × (ℝ × ℝ), d p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)| ≤
        (Real.pi ^ 2 / 6) * B ^ 2 * ∫ x : ℝ, |d x| := by
    have hI : Integrable (fun p : ℝ × (ℝ × ℝ) => d p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2)
        (volume.prod (volume.prod volume)) := by
      have hMeas : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => d p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2)
          (volume.prod (volume.prod volume)) :=
        (((hd.aestronglyMeasurable.comp_fst).mul
          ((hb.aestronglyMeasurable.comp_fst).comp_snd)).mul
          ((hc.aestronglyMeasurable.comp_snd).comp_snd)).mul hKCont.aestronglyMeasurable
      refine (integrable_prod_iff hMeas).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
      · dsimp only
        refine ((hKIntProd x).const_mul (|d x| * B ^ 2)).mono'
          (((aestronglyMeasurable_const (b := d x)).mul hb.aestronglyMeasurable.comp_fst).mul
            hc.aestronglyMeasurable.comp_snd |>.mul
            (hKSliceCont x).aestronglyMeasurable)
          (ae_of_all _ fun q => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
        have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
          rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
        rw [mul_assoc |d x|]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC (abs_nonneg _)) (hKNN x q.1 q.2)
      · refine (hd.norm.const_mul (B ^ 2 * (Real.pi ^ 2 / 6))).mono'
          hMeas.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs]
        have hIntX : Integrable (fun q : ℝ × ℝ => ‖d x * b q.1 * c q.2 * K x q.1 q.2‖) (volume.prod volume) := by
          refine ((hKIntProd x).const_mul (|d x| * B ^ 2)).mono'
            (((aestronglyMeasurable_const.mul hb.aestronglyMeasurable.comp_fst).mul
              hc.aestronglyMeasurable.comp_snd).mul
              (hKCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).norm
            (ae_of_all _ fun q => ?_)
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
          have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
            rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
          rw [mul_assoc |d x|]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC (abs_nonneg _)) (hKNN x q.1 q.2)
        calc (∫ q : ℝ × ℝ, ‖d x * b q.1 * c q.2 * K x q.1 q.2‖ ∂volume.prod volume)
            ≤ ∫ q : ℝ × ℝ, (|d x| * B ^ 2) * K x q.1 q.2 ∂volume.prod volume := by
              refine integral_mono hIntX ((hKIntProd x).const_mul _) fun q => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
              have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
                rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
              rw [mul_assoc |d x|]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC (abs_nonneg _)) (hKNN x q.1 q.2)
          _ = (|d x| * B ^ 2) * ∫ q : ℝ × ℝ, K x q.1 q.2 ∂volume.prod volume := integral_const_mul _ _
          _ = (|d x| * B ^ 2) * (Real.pi ^ 2 / 6) := by rw [integral_prod _ (hKIntProd x), hKInt x]
          _ = B ^ 2 * (Real.pi ^ 2 / 6) * |d x| := by ring
    calc |∫ p : ℝ × (ℝ × ℝ), d p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)|
        = ‖∫ p : ℝ × (ℝ × ℝ), d p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : ℝ × (ℝ × ℝ), ‖d p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2‖ ∂volume.prod (volume.prod volume) :=
          norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ∫ q : ℝ × ℝ, ‖d x * b q.1 * c q.2 * K x q.1 q.2‖ ∂volume.prod volume :=
          integral_prod _ hI.norm
      _ ≤ ∫ x : ℝ, (Real.pi ^ 2 / 6) * B ^ 2 * |d x| := by
          refine integral_mono_ae hI.norm.integral_prod_left (hd.abs.const_mul _) ?_
          filter_upwards [hI.norm.prod_right_ae] with x hx
          calc (∫ q : ℝ × ℝ, ‖d x * b q.1 * c q.2 * K x q.1 q.2‖ ∂volume.prod volume)
              ≤ ∫ q : ℝ × ℝ, (|d x| * B ^ 2) * K x q.1 q.2 ∂volume.prod volume := by
                refine integral_mono hx ((hKIntProd x).const_mul _) fun q => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hKNN x q.1 q.2)]
                have hBC : |b q.1| * |c q.2| ≤ B ^ 2 := by
                  rw [sq]; exact mul_le_mul (hbB q.1) (hcB q.2) (abs_nonneg _) hB
                rw [mul_assoc |d x|]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC (abs_nonneg _)) (hKNN x q.1 q.2)
            _ = (|d x| * B ^ 2) * ∫ q : ℝ × ℝ, K x q.1 q.2 ∂volume.prod volume := integral_const_mul _ _
            _ = (Real.pi ^ 2 / 6) * B ^ 2 * |d x| := by rw [integral_prod _ (hKIntProd x), hKInt x]; ring
      _ = (Real.pi ^ 2 / 6) * B ^ 2 * ∫ x : ℝ, |d x| := integral_const_mul _ _
  -- Symmetry of `K` under cyclic permutation `(x, y, z) ↦ (y, z, x)`
  have hKCylic (x y z : ℝ) : K y z x = K x y z := by
    dsimp only [K]; congr 1; ring
  have hSymmTrip {a b c : ℝ → ℝ} (ha : Integrable a volume) (hb : Integrable b volume) (hc : Integrable c volume)
      (haB : ∀ x, |a x| ≤ B) (hbB : ∀ x, |b x| ≤ B) (hcB : ∀ x, |c x| ≤ B) :
      (∫ p : ℝ × (ℝ × ℝ), a p.1 * b p.2.1 * c p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        ∫ p : ℝ × (ℝ × ℝ), b p.1 * c p.2.1 * a p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume) := by
    have hI1 := hTripInt ha hb hc haB hbB hcB
    have hI2 := hTripInt hb hc ha hbB hcB haB
    rw [integral_prod _ hI1, integral_prod _ hI2]
    have h1 : (∫ x : ℝ, ∫ q : ℝ × ℝ, a x * b q.1 * c q.2 * K x q.1 q.2 ∂volume.prod volume) =
        ∫ q : ℝ × ℝ, (∫ x : ℝ, a x * b q.1 * c q.2 * K x q.1 q.2) ∂volume.prod volume := integral_integral_swap hI1
    rw [h1]
    have hSwapInt : Integrable (fun q : ℝ × ℝ => ∫ x : ℝ, a x * b q.1 * c q.2 * K x q.1 q.2) (volume.prod volume) :=
      hI1.swap.integral_prod_left
    rw [integral_prod _ hSwapInt]
    refine integral_congr_ae (hI2.prod_right_ae.mono fun y hy => ?_)
    dsimp only
    rw [integral_prod _ hy]
    congr 1; funext z; congr 1; funext x
    rw [hKCylic]; ring
  have hDiffBnd (x : ℝ) : |f x - g x| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hfBnd x, hgBnd x])
  have hT1 := hOneTerm (hfInt.sub hgInt) hfInt hfInt hDiffBnd hfBnd hfBnd
  have hT2 := hOneTerm (hfInt.sub hgInt) hfInt hgInt hDiffBnd hfBnd hgBnd
  have hT3 := hOneTerm (hfInt.sub hgInt) hgInt hgInt hDiffBnd hgBnd hgBnd
  simp only [Pi.sub_apply] at hT1 hT2 hT3
  have hFFF := hTripInt hfInt hfInt hfInt hfBnd hfBnd hfBnd
  have hGFF := hTripInt hgInt hfInt hfInt hgBnd hfBnd hfBnd
  have hGGF := hTripInt hgInt hgInt hfInt hgBnd hgBnd hfBnd
  have hGGG := hTripInt hgInt hgInt hgInt hgBnd hgBnd hgBnd
  have hFGF := hTripInt hfInt hgInt hfInt hfBnd hgBnd hfBnd
  have hFFG := hTripInt hfInt hfInt hgInt hfBnd hfBnd hgBnd
  have hGFG := hTripInt hgInt hfInt hgInt hgBnd hfBnd hgBnd
  have hFGG := hTripInt hfInt hgInt hgInt hfBnd hgBnd hgBnd
  have hSubEq : regTripleKernelInt ε f - regTripleKernelInt ε g =
      (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) +
      (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) +
      (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * g p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) := by
    rw [hTripEq hfInt hfBnd, hTripEq hgInt hgBnd]
    have hStep1 : (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        (∫ p, f p.1 * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) -
        (∫ p, g p.1 * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) := by
      rw [← integral_sub hFFF hGFF]; congr 1; funext p; ring
    have hStep2 : (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        (∫ p, f p.1 * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) -
        (∫ p, g p.1 * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) := by
      rw [← integral_sub hFFG hGFG]; congr 1; funext p; ring
    have hStep3 : (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * g p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        (∫ p, f p.1 * g p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) -
        (∫ p, g p.1 * g p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) := by
      rw [← integral_sub hFGG hGGG]; congr 1; funext p; ring
    have hEq1 : (∫ p, g p.1 * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        ∫ p, f p.1 * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume) :=
      hSymmTrip hgInt hfInt hfInt hgBnd hfBnd hfBnd
    have hEq2 : (∫ p, g p.1 * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        ∫ p, f p.1 * g p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume) :=
      hSymmTrip hgInt hfInt hgInt hgBnd hfBnd hgBnd
    rw [hStep1, hStep2, hStep3, hEq1, hEq2]; ring
  rw [hSubEq]
  have hTri1 := abs_add_le
    ((∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) +
     (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)))
    (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * g p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume))
  have hTri2 := abs_add_le
    (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * f p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume))
    (∫ p : ℝ × (ℝ × ℝ), (f p.1 - g p.1) * f p.2.1 * g p.2.2 * K p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume))
  linarith only [hTri1, hTri2, hT1, hT2, hT3]

/-- Extension of `tendsto_triple_kernel_cube_of_continuous` to any bounded, nonnegative,
integrable density `ρ` via `L¹` approximation by continuous compactly supported functions. -/
theorem tendsto_triple_kernel_cube_of_bounded {B : ℝ} (hB : 0 ≤ B)
    {ρ : ℝ → ℝ} (hInt : Integrable ρ volume) (hBnd : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ B) :
    Tendsto (fun ε : ℝ => regTripleKernelInt ε ρ) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 / 6) * ∫ x : ℝ, (ρ x) ^ 3)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hMem1 : MemLp ρ 1 volume := memLp_one_iff_integrable.mpr hInt
  let δ : ℝ := η / (4 * (Real.pi ^ 2 * B ^ 2 + 1))
  have hδPos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨g₀, hg₀Comp, hg₀Dist, hg₀Cont, _⟩ :=
    hMem1.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ENNReal.ofReal_pos.mpr hδPos).ne'
  -- Clamp `g₀` to `[0, B]` so `0 ≤ g ≤ B`, `HasCompactSupport g`, and `‖ρ - g‖₁ ≤ ‖ρ - g₀‖₁`!
  let g (x : ℝ) : ℝ := max 0 (min (g₀ x) B)
  have hgCont : Continuous g := continuous_const.max (hg₀Cont.min continuous_const)
  have hgComp : HasCompactSupport g := by
    refine hg₀Comp.mono fun x hx => ?_
    contrapose! hx
    simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
    dsimp only [g]; rw [hx, min_eq_left hB, max_self]
  have hgBnd (x : ℝ) : 0 ≤ g x ∧ g x ≤ B := ⟨le_max_left _ _, max_le hB (min_le_right _ _)⟩
  have hgInt : Integrable g volume := hgCont.integrable_of_hasCompactSupport hgComp
  have hPtLe (x : ℝ) : |ρ x - g x| ≤ |ρ x - g₀ x| := by
    have hρ := hBnd x
    dsimp only [g]
    by_cases h1 : g₀ x ≤ 0
    · rw [min_eq_left (h1.trans hB), max_eq_left h1]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · push_neg at h1
      by_cases h2 : g₀ x ≤ B
      · rw [min_eq_left h2, max_eq_right h1.le]
      · push_neg at h2
        rw [min_eq_right h2.le, max_eq_right hB]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hL1Close : (∫ x : ℝ, |ρ x - g x|) ≤ δ := by
    have hIntDiff0 : Integrable (ρ - g₀) volume := hInt.sub (hg₀Cont.integrable_of_hasCompactSupport hg₀Comp)
    have hNormEq : eLpNorm (ρ - g₀) 1 volume = ENNReal.ofReal (∫ x : ℝ, |ρ x - g₀ x|) := by
      rw [eLpNorm_one_eq_lintegral_enorm hIntDiff0.aestronglyMeasurable]
      simp_rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal hIntDiff0.abs (ae_of_all _ fun _ => abs_nonneg _)).symm
    rw [hNormEq] at hg₀Dist
    have hL10 : (∫ x : ℝ, |ρ x - g₀ x|) ≤ δ :=
      (ENNReal.ofReal_le_ofReal_iff hδPos.le).mp hg₀Dist
    exact (integral_mono (hInt.sub hgInt).abs hIntDiff0.abs hPtLe).trans hL10
  have hCubeClose : |(Real.pi ^ 2 / 6) * (∫ x : ℝ, (ρ x) ^ 3) - (Real.pi ^ 2 / 6) * (∫ x : ℝ, (g x) ^ 3)| ≤
      (Real.pi ^ 2 / 2) * B ^ 2 * δ := by
    have hρ3 : Integrable (fun x => (ρ x) ^ 3) volume :=
      (hInt.norm.const_mul (B ^ 2)).mono' (hInt.aestronglyMeasurable.pow 3) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hBnd x).1, Real.norm_eq_abs, abs_of_nonneg (hBnd x).1]
        have hSq : (ρ x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hBnd x).1 (hBnd x).2 2
        calc (ρ x) ^ 3 = (ρ x) ^ 2 * ρ x := by ring
          _ ≤ B ^ 2 * ρ x := mul_le_mul_of_nonneg_right hSq (hBnd x).1)
    have hg3 : Integrable (fun x => (g x) ^ 3) volume :=
      (hgInt.norm.const_mul (B ^ 2)).mono' (hgInt.aestronglyMeasurable.pow 3) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hgBnd x).1, Real.norm_eq_abs, abs_of_nonneg (hgBnd x).1]
        have hSq : (g x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hgBnd x).1 (hgBnd x).2 2
        calc (g x) ^ 3 = (g x) ^ 2 * g x := by ring
          _ ≤ B ^ 2 * g x := mul_le_mul_of_nonneg_right hSq (hgBnd x).1)
    rw [← mul_sub, ← integral_sub hρ3 hg3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 2 / 6)]
    have hPtCube (x : ℝ) : |(ρ x) ^ 3 - (g x) ^ 3| ≤ 3 * B ^ 2 * |ρ x - g x| := by
      have hFac : (ρ x) ^ 3 - (g x) ^ 3 = (ρ x - g x) * ((ρ x) ^ 2 + ρ x * g x + (g x) ^ 2) := by ring
      rw [hFac, abs_mul]
      have hQuad : |(ρ x) ^ 2 + ρ x * g x + (g x) ^ 2| ≤ 3 * B ^ 2 := by
        rw [abs_of_nonneg (by nlinarith [(hBnd x).1, (hgBnd x).1])]
        have h1 : (ρ x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hBnd x).1 (hBnd x).2 2
        have h2 : ρ x * g x ≤ B ^ 2 := by rw [sq]; exact mul_le_mul (hBnd x).2 (hgBnd x).2 (hgBnd x).1 hB
        have h3 : (g x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hgBnd x).1 (hgBnd x).2 2
        linarith only [h1, h2, h3]
      calc |ρ x - g x| * |(ρ x) ^ 2 + ρ x * g x + (g x) ^ 2|
          ≤ |ρ x - g x| * (3 * B ^ 2) := mul_le_mul_of_nonneg_left hQuad (abs_nonneg _)
        _ = 3 * B ^ 2 * |ρ x - g x| := mul_comm _ _
    have hIntBound : |∫ x : ℝ, ((ρ x) ^ 3 - (g x) ^ 3)| ≤ 3 * B ^ 2 * δ := by
      calc |∫ x : ℝ, ((ρ x) ^ 3 - (g x) ^ 3)|
          = ‖∫ x : ℝ, ((ρ x) ^ 3 - (g x) ^ 3)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : ℝ, |(ρ x) ^ 3 - (g x) ^ 3| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ => (ρ x) ^ 3 - (g x) ^ 3)
        _ ≤ ∫ x : ℝ, 3 * B ^ 2 * |ρ x - g x| :=
            integral_mono (hρ3.sub hg3).abs ((hInt.sub hgInt).abs.const_mul _) hPtCube
        _ = 3 * B ^ 2 * ∫ x : ℝ, |ρ x - g x| := integral_const_mul _ _
        _ ≤ 3 * B ^ 2 * δ := mul_le_mul_of_nonneg_left hL1Close (by positivity)
    calc (Real.pi ^ 2 / 6) * |∫ x : ℝ, ((ρ x) ^ 3 - (g x) ^ 3)|
        ≤ (Real.pi ^ 2 / 6) * (3 * B ^ 2 * δ) := mul_le_mul_of_nonneg_left hIntBound (by positivity)
      _ = (Real.pi ^ 2 / 2) * B ^ 2 * δ := by ring
  have hContTend := Metric.tendsto_nhds.mp (tendsto_triple_kernel_cube_of_continuous hgCont hgComp)
    (η / 2) (half_pos hη)
  filter_upwards [self_mem_nhdsWithin, hContTend] with ε hε hCloseG
  have hStep : |regTripleKernelInt ε ρ - regTripleKernelInt ε g| ≤ (Real.pi ^ 2 / 2) * B ^ 2 * δ :=
    (regTripleKernelInt_sub_abs_le hε hB hInt hgInt
      (fun x => by rw [abs_of_nonneg (hBnd x).1]; exact (hBnd x).2)
      (fun x => by rw [abs_of_nonneg (hgBnd x).1]; exact (hgBnd x).2)).trans
      (mul_le_mul_of_nonneg_left hL1Close (by positivity))
  have hSmall : Real.pi ^ 2 * B ^ 2 * δ < η / 2 := by
    dsimp only [δ]
    have hFrac : Real.pi ^ 2 * B ^ 2 / (Real.pi ^ 2 * B ^ 2 + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_one _)
    calc Real.pi ^ 2 * B ^ 2 * (η / (4 * (Real.pi ^ 2 * B ^ 2 + 1)))
        = (Real.pi ^ 2 * B ^ 2 / (Real.pi ^ 2 * B ^ 2 + 1)) * (η / 4) := by
          field_simp [(by positivity : Real.pi ^ 2 * B ^ 2 + 1 ≠ 0)]
      _ < 1 * (η / 4) := mul_lt_mul_of_pos_right hFrac (by positivity)
      _ < η / 2 := by linarith only [hη]
  rw [Real.dist_eq] at hCloseG ⊢
  change |regTripleKernelInt ε g - (Real.pi ^ 2 / 6) * ∫ x : ℝ, (g x) ^ 3| < η / 2 at hCloseG
  have hTri1 := abs_sub_le (regTripleKernelInt ε ρ) (regTripleKernelInt ε g) ((Real.pi ^ 2 / 6) * ∫ x, (ρ x) ^ 3)
  have hTri2 := abs_sub_le (regTripleKernelInt ε g) ((Real.pi ^ 2 / 6) * ∫ x, (g x) ^ 3) ((Real.pi ^ 2 / 6) * ∫ x, (ρ x) ^ 3)
  rw [abs_sub_comm ((Real.pi ^ 2 / 6) * ∫ x, (g x) ^ 3)] at hTri2
  linarith only [hTri1, hTri2, hStep, hCloseG, hCubeClose, hSmall]

end

end AggarwalHuang

