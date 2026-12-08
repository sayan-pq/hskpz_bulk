import SixVertexJams.TangentRoots
import SixVertexJams.SampledRowGradient

/-!
# The bijection between sampled-row parameters and the large-deviation region
-/

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- The open region between the arctic graph and the right side of the square. -/
def largeDeviationDomain (P : Parameters) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ arcticHeightRange P ∧ arcticGraph P z.2 < z.1 ∧ z.1 < 1}

/-- The two coordinates of the gradient in (4.4). -/
def jointGradientPoint (P : Parameters) (z : ℝ × ℝ) : ℝ × ℝ :=
  (jointRowGradientAbscissa P z.1 z.2, jointRowGradientHeight P z.1 z.2)

/-- The source of the gradient map in (4.4). -/
def jointGradientDomain : Set (ℝ × ℝ) := Ioi 0 ×ˢ Iio 0

/-- The smaller tangent parameter selected by a point in the open region. -/
def leftTangentTilt (P : Parameters) (z : ℝ × ℝ) : ℝ :=
  open Classical in
  if hz : z ∈ largeDeviationDomain P then
    (existsUnique_left_tangentTilt P hz.1 hz.2.1).exists.choose
  else 0

/-- The larger tangent parameter selected by a point in the open region. -/
def rightTangentTilt (P : Parameters) (z : ℝ × ℝ) : ℝ :=
  open Classical in
  if hz : z ∈ largeDeviationDomain P then
    (existsUnique_right_tangentTilt P hz.1 hz.2.1 hz.2.2).exists.choose
  else 0

theorem leftTangentTilt_spec (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    leftTangentTilt P z ∈ Ioo 0 (curveTiltAtHeight P z.2) ∧
      tangentAtTilt P z.2 (leftTangentTilt P z) = z.1 := by
  rw [leftTangentTilt, dif_pos hz]
  exact (existsUnique_left_tangentTilt P hz.1 hz.2.1).exists.choose_spec

theorem rightTangentTilt_spec (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    rightTangentTilt P z ∈ Ioi (curveTiltAtHeight P z.2) ∧
      tangentAtTilt P z.2 (rightTangentTilt P z) = z.1 := by
  rw [rightTangentTilt, dif_pos hz]
  exact (existsUnique_right_tangentTilt P hz.1 hz.2.1 hz.2.2).exists.choose_spec

theorem tangentAtTilt_lt_one (P : Parameters) {y l : ℝ}
    (hy : y ∈ arcticHeightRange P) (hl : curveTiltAtHeight P y ≤ l) :
    tangentAtTilt P y l < 1 := by
  let b := l + 1
  have hlb : l < b := lt_add_of_pos_right _ zero_lt_one
  have hb : curveTiltAtHeight P y ≤ b := hl.trans hlb.le
  have hMono := tangentAtTilt_strictMonoOn_right P hy
  have hLE : tangentAtTilt P y b ≤ 1 := by
    apply ge_of_tendsto (tendsto_tangentAtTilt_atTop P y)
    filter_upwards [eventually_ge_atTop b] with t ht
    exact hMono.monotoneOn hb (hb.trans ht) ht
  exact (hMono hl hb hlb).trans_le hLE

/-- Two positive tilts with the same tangent value bracket the point of tangency at that height. -/
theorem tangentAtTilt_eq_mem_largeDeviationDomain (P : Parameters) {a b x y : ℝ}
    (ha : 0 < a) (hab : a < b) (hA : tangentAtTilt P y a = x) (hB : tangentAtTilt P y b = x) :
    (x, y) ∈ largeDeviationDomain P ∧ a < curveTiltAtHeight P y ∧ curveTiltAtHeight P y < b := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let f := tangentAtTilt P y
  let d (l : ℝ) := rowVariance q l * (curveHeightAtTilt P l - y)
  have hC : ContinuousOn f (Icc a b) :=
    (continuousOn_tangentAtTilt P y).mono fun _ h => ha.trans_le h.1
  have hD : ∀ l ∈ Ioo a b, HasDerivAt f (d l) l :=
    fun _ hl => hasDerivAt_tangentAtTilt P y (ha.trans hl.1)
  obtain ⟨l, hl, h⟩ := exists_hasDerivAt_eq_slope f d hab hC hD
  have hl0 := ha.trans hl.1
  have h0 : d l = 0 := by
    change d l = (tangentAtTilt P y b - tangentAtTilt P y a) / (b - a) at h
    simpa only [hA, hB, sub_self, zero_div] using h
  have hEq : curveHeightAtTilt P l = y :=
    sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (rowVariance_pos hq hl0).ne')
  have hy : y ∈ arcticHeightRange P := hEq ▸ curveHeightAtTilt_mem_range P hl0
  have hL : curveTiltAtHeight P y = l := hEq ▸ curveTiltAtHeight_curveHeightAtTilt P hl0
  have hXA : arcticGraph P y < x := by
    rw [← hA]
    exact arcticGraph_lt_tangentLine P hy ha (by rw [hL]; exact hl.1.ne')
  have hXB : x < 1 := hB ▸ tangentAtTilt_lt_one P hy (hL ▸ hl.2.le)
  exact ⟨⟨hy, hXA, hXB⟩, hL ▸ hl.1, hL ▸ hl.2⟩

private theorem jointGradientPoint_tangent_spec (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ jointGradientDomain) :
    let lam := sampledRowTilt ((P.weights.c / P.weights.b) ^ 2) z.1 z.2
    let p := jointGradientPoint P z
    p ∈ largeDeviationDomain P ∧
      (lam ∈ Ioo 0 (curveTiltAtHeight P p.2) ∧ tangentAtTilt P p.2 lam = p.1) ∧
      (lam + z.1 ∈ Ioi (curveTiltAtHeight P p.2) ∧ tangentAtTilt P p.2 (lam + z.1) = p.1) := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let lam := sampledRowTilt q z.1 z.2
  let p := jointGradientPoint P z
  have hl := sampledRowTilt_pos hq hz.1 hz.2
  have hA : tangentAtTilt P p.2 lam = p.1 := (jointRowGradientAbscissa_eq_lower P hz.1 hz.2).symm
  have hB : tangentAtTilt P p.2 (lam + z.1) = p.1 := rfl
  obtain ⟨hp, hlo, hhi⟩ := tangentAtTilt_eq_mem_largeDeviationDomain P hl
    (lt_add_of_pos_right _ hz.1) hA hB
  exact ⟨hp, ⟨⟨hl, hlo⟩, hA⟩, hhi, hB⟩

theorem jointGradientPoint_mapsTo (P : Parameters) :
    MapsTo (jointGradientPoint P) jointGradientDomain (largeDeviationDomain P) :=
  fun _ hz => (jointGradientPoint_tangent_spec P hz).1

/-- The tilt difference and free-energy difference in (4.7). -/
def jointTangentParameters (P : Parameters) (z : ℝ × ℝ) : ℝ × ℝ :=
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  (b - a, rowFreeEnergy P.weights b - rowFreeEnergy P.weights a)

theorem jointTangentParameters_mapsTo (P : Parameters) :
    MapsTo (jointTangentParameters P) (largeDeviationDomain P) jointGradientDomain := by
  intro z hz
  have hA := leftTangentTilt_spec P hz
  have hB := rightTangentTilt_spec P hz
  have hab : leftTangentTilt P z < rightTangentTilt P z := hA.1.2.trans hB.1
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  exact ⟨sub_pos.mpr hab,
    sub_neg.mpr (rowEnergy_strictAntiOn hq hA.1.1 (hA.1.1.trans hab) hab)⟩

theorem jointGradientPoint_jointTangentParameters (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) : jointGradientPoint P (jointTangentParameters P z) = z := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  let p := jointTangentParameters P z
  obtain ⟨⟨ha, haL⟩, hA⟩ := leftTangentTilt_spec P hz
  obtain ⟨hbL, hB⟩ := rightTangentTilt_spec P hz
  have hab : a < b := haL.trans hbL
  have hp := jointTangentParameters_mapsTo P hz
  have hSum : a + p.1 = b := by change a + (b - a) = b; ring
  have hLam : sampledRowTilt q p.1 p.2 = a := by
    apply (samplingEnergyDifference_strictMonoOn hq hp.1).injOn
      (sampledRowTilt_pos hq hp.1 hp.2) ha
    change rowEnergy q (sampledRowTilt q p.1 p.2 + p.1) -
      rowEnergy q (sampledRowTilt q p.1 p.2) = rowEnergy q (a + p.1) - rowEnergy q a
    rw [sampledRowTilt_solves hq hp.1 hp.2, hSum]
    rfl
  have hDen : 0 < stepMean P.weights a - stepMean P.weights b :=
    sub_pos.mpr (rowSlope_strictAntiOn hq ha (ha.trans hab) hab)
  rw [tangentAtTilt_eq_secant_add] at hA hB
  change secantMeanAtTilt P a + stepMean P.weights a * z.2 = z.1 at hA
  change secantMeanAtTilt P b + stepMean P.weights b * z.2 = z.1 at hB
  have hy : jointRowGradientHeight P p.1 p.2 = z.2 := by
    unfold jointRowGradientHeight
    change (secantMeanAtTilt P (sampledRowTilt q p.1 p.2 + p.1) -
      secantMeanAtTilt P (sampledRowTilt q p.1 p.2)) /
      (stepMean P.weights (sampledRowTilt q p.1 p.2) -
        stepMean P.weights (sampledRowTilt q p.1 p.2 + p.1)) = z.2
    rw [hLam, hSum]
    apply (div_eq_iff hDen.ne').mpr
    linear_combination hB - hA
  apply Prod.ext
  · change jointRowGradientAbscissa P p.1 p.2 = z.1
    unfold jointRowGradientAbscissa
    change secantMeanAtTilt P (sampledRowTilt q p.1 p.2 + p.1) +
      stepMean P.weights (sampledRowTilt q p.1 p.2 + p.1) * jointRowGradientHeight P p.1 p.2 = z.1
    rwa [hLam, hSum, hy]
  · exact hy

theorem jointTangentParameters_jointGradientPoint (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ jointGradientDomain) : jointTangentParameters P (jointGradientPoint P z) = z := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let lam := sampledRowTilt q z.1 z.2
  let p := jointGradientPoint P z
  obtain ⟨hp, hA, hB⟩ := jointGradientPoint_tangent_spec P hz
  have hLeft : leftTangentTilt P p = lam :=
    (existsUnique_left_tangentTilt P hp.1 hp.2.1).unique (leftTangentTilt_spec P hp) hA
  have hRight : rightTangentTilt P p = lam + z.1 :=
    (existsUnique_right_tangentTilt P hp.1 hp.2.1 hp.2.2).unique (rightTangentTilt_spec P hp) hB
  change jointTangentParameters P p = z
  unfold jointTangentParameters
  rw [hLeft, hRight]
  exact Prod.ext (by ring) (sampledRowTilt_solves hq hz.1 hz.2)

/-- The gradient in (4.4) is a bijection onto the open large-deviation region. -/
theorem jointGradientPoint_bijOn (P : Parameters) :
    BijOn (jointGradientPoint P) jointGradientDomain (largeDeviationDomain P) := by
  refine ⟨jointGradientPoint_mapsTo P, ?_, ?_⟩
  · intro a ha b hb h
    rw [← jointTangentParameters_jointGradientPoint P ha, h, jointTangentParameters_jointGradientPoint P hb]
  · intro z hz
    exact ⟨jointTangentParameters P z, jointTangentParameters_mapsTo P hz,
      jointGradientPoint_jointTangentParameters P hz⟩

end

end SixVertexJams.Probe
