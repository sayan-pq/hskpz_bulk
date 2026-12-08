import SixVertexJams.DeletionGrid
import SixVertexJams.TraceLaw

/-!
# The weight of a configuration with an inserted path

The corner is permitted to have a signed spectral weight. Positivity is
only used on the two individual shifted strips and on the bulk weights.
-/

namespace SixVertexJams.Deletion

open scoped BigOperators
open Set

noncomputable section

/-- The inhomogeneous occupation weight at spectral shift (z). -/
def spectralWeight (P : Spectral.Parameters) (z : ℝ) (o : Occupation) : ℝ :=
  if o.west = o.east then
    if o.west = o.south then P.aAt z else P.bAt z
  else P.c

@[simp] theorem spectralWeight_empty (P : Spectral.Parameters) (z : ℝ) :
    spectralWeight P z Vertex.empty.occupation = P.aAt z := rfl

@[simp] theorem spectralWeight_turn (P : Spectral.Parameters) (z : ℝ) :
    spectralWeight P z Vertex.westToNorth.occupation = P.c := by
  simp [spectralWeight, Vertex.occupation]

@[simp] theorem spectralWeight_vertical (P : Spectral.Parameters) (z : ℝ) :
    spectralWeight P z Vertex.vertical.occupation = P.bAt z := by
  simp [spectralWeight, Vertex.occupation]

@[simp] theorem spectralWeight_horizontal (P : Spectral.Parameters) (z : ℝ) :
    spectralWeight P z Vertex.horizontal.occupation = P.bAt z := by
  simp [spectralWeight, Vertex.occupation]

@[simp] theorem spectralWeight_zero (P : Spectral.Parameters) (o : Occupation) :
    spectralWeight P 0 o = o.weight P.weights := rfl

theorem spectralWeight_eq_shiftedWeights (P : Spectral.Parameters) (z : ℝ)
    (hz : z ∈ Ioo (-P.gammaPlus) P.gammaMinus) (o : Occupation) :
    spectralWeight P z o = o.weight (BoundaryTransform.shiftedWeights P z hz) := rfl

/-- Weights with one shift on the added bottom row and one on the added
right column, including their sum at the corner. -/
def twoShiftWeight {N : ℕ} (P : Spectral.Parameters) (ξ ζ : ℝ)
    (σ : Configuration (N + 1)) : ℝ :=
  ∏ r : Fin (N + 1), ∏ c : Fin (N + 1),
    spectralWeight P ((if r = 0 then ξ else 0) + if c = Fin.last N then ζ else 0)
      (σ.val.occupation r c)

def twoShiftPartition (N : ℕ) (P : Spectral.Parameters) (ξ ζ : ℝ) : ℝ :=
  ∑ σ : Configuration (N + 1), twoShiftWeight P ξ ζ σ

def cornerFactor {N : ℕ} (P : Spectral.Parameters) (z : ℝ) (σ : Configuration (N + 1)) : ℝ :=
  spectralWeight P z (σ.val.occupation 0 (Fin.last N))

def bottomFactor {N : ℕ} (P : Spectral.Parameters) (z : ℝ) (σ : Configuration (N + 1)) : ℝ :=
  ∏ c : Fin N, spectralWeight P z (σ.val.occupation 0 c.castSucc)

def rightFactor {N : ℕ} (P : Spectral.Parameters) (z : ℝ) (σ : Configuration (N + 1)) : ℝ :=
  ∏ r : Fin N, spectralWeight P z (σ.val.occupation r.succ (Fin.last N))

def bulkFactor {N : ℕ} (W : Weights) (σ : Configuration (N + 1)) : ℝ :=
  ∏ i : Fin N × Fin N, (σ.val.occupation i.1.succ i.2.castSucc).weight W

theorem twoShiftWeight_factor {N : ℕ} (P : Spectral.Parameters) (ξ ζ : ℝ)
    (σ : Configuration (N + 1)) :
    twoShiftWeight P ξ ζ σ =
      cornerFactor P (ξ + ζ) σ * bottomFactor P ξ σ * rightFactor P ζ σ * bulkFactor P.weights σ := by
  unfold twoShiftWeight
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [if_true, Fin.castSucc_ne_last, if_false, add_zero, Fin.succ_ne_zero]
  unfold cornerFactor bottomFactor rightFactor bulkFactor
  rw [Fintype.prod_prod_type]
  have hRight (r : Fin N) :
      (∏ c : Fin (N + 1),
        spectralWeight P (0 + if c = Fin.last N then ζ else 0)
          (σ.val.occupation r.succ c)) =
      (∏ c : Fin N, (σ.val.occupation r.succ c.castSucc).weight P.weights) *
        spectralWeight P ζ (σ.val.occupation r.succ (Fin.last N)) := by
    rw [Fin.prod_univ_castSucc]
    simp
  simp_rw [hRight]
  rw [Finset.prod_mul_distrib]
  ring

namespace Extension

theorem corner_empty_of_startsInside {N : ℕ} (E : Extension N) (h : (E.outer 0).val < N) :
    E.enlarged.val.occupation 0 (Fin.last N) = Vertex.empty.occupation :=
  (emptyCorner_iff E.enlarged).2 (by simpa [enlarged] using h)

theorem corner_turn_of_startsRight {N : ℕ} (E : Extension N) (h : E.outer 0 = Fin.last N) :
    E.enlarged.val.occupation 0 (Fin.last N) = Vertex.westToNorth.occupation := by
  have hc : Probe.outerColumn E.enlarged 0 = Fin.last N := (E.enlarged_outer_eq 0).trans h
  exact hc ▸ BoundaryTransform.occupation_bottom_turn E.enlarged

theorem constant_outer_of_startsRight {N : ℕ} (E : Extension N) (h : E.outer 0 = Fin.last N)
    (k : Fin (N + 1)) : E.outer k = Fin.last N :=
  le_antisymm (Fin.le_last _) (h ▸ E.monotone_outer (Fin.zero_le k))

private theorem bottomFactor_mul_corner {N : ℕ} (P : Spectral.Parameters) (ξ : ℝ)
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (σ : Configuration (N + 1)) :
    bottomFactor P ξ σ * cornerFactor P ξ σ =
      BoundaryTransform.rowProduct (BoundaryTransform.shiftedWeights P ξ hξ) σ 0 := by
  unfold BoundaryTransform.rowProduct bottomFactor cornerFactor
  rw [Fin.prod_univ_castSucc]
  simp_rw [spectralWeight_eq_shiftedWeights P ξ hξ]

theorem bottomFactor_startsRight {N : ℕ} (E : Extension N) (h : E.outer 0 = Fin.last N)
    (P : Spectral.Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    bottomFactor P ξ E.enlarged = (P.bAt ξ) ^ N := by
  have hf := bottomFactor_mul_corner P ξ hξ E.enlarged
  rw [BoundaryTransform.bottom_rowProduct, E.enlarged_bottomExit_eq, h] at hf
  change bottomFactor P ξ E.enlarged * cornerFactor P ξ E.enlarged =
    (P.bAt ξ) ^ (N + 1 - 1) * P.c * (P.aAt ξ) ^ (N + 1 - (N + 1)) at hf
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at hf
  rw [cornerFactor, E.corner_turn_of_startsRight h, spectralWeight_turn] at hf
  exact mul_right_cancel₀ P.c_pos.ne' hf

theorem bottomFactor_startsInside {N : ℕ} (E : Extension N) (h : (E.outer 0).val < N)
    (P : Spectral.Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    bottomFactor P ξ E.enlarged =
      (P.bAt ξ) ^ (E.outer 0).val * P.c * (P.aAt ξ) ^ (E.trace h).offset := by
  have hf := bottomFactor_mul_corner P ξ hξ E.enlarged
  rw [BoundaryTransform.bottom_rowProduct, E.enlarged_bottomExit_eq, cornerFactor,
    E.corner_empty_of_startsInside h, spectralWeight_empty] at hf
  change bottomFactor P ξ E.enlarged * P.aAt ξ =
    (P.bAt ξ) ^ ((E.outer 0).val + 1 - 1) *
      P.c * (P.aAt ξ) ^ (N + 1 - ((E.outer 0).val + 1)) at hf
  have he : N + 1 - ((E.outer 0).val + 1) = (E.trace h).offset + 1 := by
    unfold Trace.offset Extension.trace
    dsimp
    omega
  rw [he, pow_succ, ← mul_assoc] at hf
  exact mul_right_cancel₀ (P.aAt_pos hξ).ne' (by simpa only [Nat.add_sub_cancel] using hf)

theorem rightFactor_startsRight {N : ℕ} (E : Extension N) (h : E.outer 0 = Fin.last N)
    (P : Spectral.Parameters) (ζ : ℝ) : rightFactor P ζ E.enlarged = (P.bAt ζ) ^ N := by
  unfold rightFactor
  simp only [E.occupation_enlarged_right, E.constant_outer_of_startsRight h, if_true,
    spectralWeight_vertical, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem rightFactor_startsInside {N : ℕ} (E : Extension N) (h : (E.outer 0).val < N)
    (P : Spectral.Parameters) (ζ : ℝ) :
    rightFactor P ζ E.enlarged = (P.aAt ζ) ^ (E.trace h).exitRow.val * P.c *
      (P.bAt ζ) ^ (N - 1 - (E.trace h).exitRow.val) := by
  classical
  let T := E.trace h
  have hRow (r : Fin N) : spectralWeight P ζ (E.enlarged.val.occupation r.succ (Fin.last N)) =
      (if r < T.exitRow then P.aAt ζ else 1) * (if r = T.exitRow then P.c else 1) *
        (if T.exitRow < r then P.bAt ζ else 1) := by
    rw [E.occupation_enlarged_right]
    rcases lt_trichotomy r T.exitRow with hr | rfl | hr
    · have hVal := T.after_lt_right_of_before hr
      have hEntry : (E.outer r.castSucc).val < N := lt_of_le_of_lt
        (E.monotone_outer (Nat.le_succ r.val)) hVal
      have hIn : E.outer r.castSucc ≠ Fin.last N := by
        intro he
        rw [he] at hEntry
        exact (Nat.lt_irrefl N) hEntry
      have hOut : E.outer r.succ ≠ Fin.last N := by
        intro he
        change (E.outer r.succ).val < N at hVal
        rw [he] at hVal
        exact (Nat.lt_irrefl N) hVal
      simp [hIn, hOut, hr, hr.ne, not_lt_of_gt hr]
    · have hVal := T.entry_lt_right_at_exit
      have hIn : E.outer T.exitRow.castSucc ≠ Fin.last N := by
        intro he
        change (E.outer T.exitRow.castSucc).val < N at hVal
        rw [he] at hVal
        exact (Nat.lt_irrefl N) hVal
      have hOut : E.outer T.exitRow.succ = Fin.last N := T.exitRow_reachesRight
      simp [hIn, hOut]
    · have hIn : E.outer r.castSucc = Fin.last N := T.entry_at_right_of_after hr
      simp [hIn, hr, hr.ne', not_lt_of_gt hr]
  unfold rightFactor
  simp_rw [hRow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hLeft : (Finset.univ.filter fun r : Fin N => r < T.exitRow) = Finset.Iio T.exitRow := by
    ext r
    simp
  have hRight : (Finset.univ.filter fun r : Fin N => T.exitRow < r) = Finset.Ioi T.exitRow := by
    ext r
    simp
  rw [hLeft, hRight, Finset.prod_const, Finset.prod_const, Fin.card_Iio, Fin.card_Ioi]

theorem bulkFactor_startsRight {N : ℕ} (E : Extension N) (h : E.outer 0 = Fin.last N)
    (W : Weights) : bulkFactor W E.enlarged = Configuration.weight W E.baseConfiguration := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [E.occupation_enlarged_base, E.constant_outer_of_startsRight h, E.constant_outer_of_startsRight h]
  have hn : i.2.castSucc ≠ Fin.last N := Fin.castSucc_ne_last i.2
  simp [oldSegmentVertex, hn, Probe.merge, Vertex.occupation]

/-- The unnormalized bulk product after insertion; the probe part uses
normalized weights because the original bulk already contains its empty
vertex factors. -/
theorem bulkFactor_startsInside {n : ℕ} (E : Extension (n + 1))
    (h : (E.outer 0).val < n + 1) (W : Weights) :
    bulkFactor W E.enlarged = Configuration.weight W E.baseConfiguration *
      (∏ i : Fin (n + 1) × Fin (n + 1),
        ((E.trace h).walk.occupation (E.trace h).offset i.1 i.2).weight W / W.a) *
      W.contactFactor ^ (Probe.contactSites E.baseConfiguration
        (E.trace h).walk (E.trace h).offset).card := by
  have hm := Probe.merged_grid_weight E.baseConfiguration (E.trace h).walk (E.trace h).offset
    (E.trace_admissible h) W
  have he (i : Fin (n + 1) × Fin (n + 1)) :
      Probe.merge (E.baseConfiguration.val.occupation i.1 i.2)
        ((E.trace h).walk.occupation (E.trace h).offset i.1 i.2) =
      E.enlarged.val.occupation i.1.succ i.2.castSucc := by
    rw [E.trace_occupation_eq h, E.occupation_enlarged_base]
  simp_rw [he] at hm
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at hm
  change bulkFactor W E.enlarged / _ = Configuration.weight W E.baseConfiguration / _ * _ * _ at hm
  have hd : (∏ _ : Fin (n + 1) × Fin (n + 1), W.a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => W.a_pos.ne'
  field_simp [hd] at hm
  exact hm

theorem twoShiftWeight_startsRight {N : ℕ} (E : Extension N) (h : E.outer 0 = Fin.last N)
    (P : Spectral.Parameters) {ξ ζ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    twoShiftWeight P ξ ζ E.enlarged =
      P.c * ((P.bAt ξ) * (P.bAt ζ)) ^ N * Configuration.weight P.weights E.baseConfiguration := by
  rw [twoShiftWeight_factor, cornerFactor, E.corner_turn_of_startsRight h, spectralWeight_turn,
    E.bottomFactor_startsRight h P hξ, E.rightFactor_startsRight h P ζ, E.bulkFactor_startsRight h, mul_pow]
  ring

end Extension

end

end SixVertexJams.Deletion
