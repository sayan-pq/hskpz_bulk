import SixVertexJams.JointRowTransform

/-!
# The finite law and change of measure for a sampled row

The law is the configuration measure times the uniform row measure.
The rectangle comparison is the finite step used in (4.6).
-/

namespace SixVertexJams.Probe

open Set
open scoped BigOperators

noncomputable section

/-- A configuration and its independently sampled entry row. -/
abbrev SampledRow (n : ℕ) := Configuration (n + 1) × Fin (n + 1)

def sampledHeight {n : ℕ} (a : SampledRow n) : ℝ :=
  (exitPosition a.1 a.2 : ℝ) / (n + 1 : ℝ)

def sampledTime {n : ℕ} (a : SampledRow n) : ℝ :=
  (a.2.val : ℝ) / (n + 1 : ℝ)

def sampledRowMass {n : ℕ} (W : Weights) (a : SampledRow n) : ℝ :=
  a.1.probability W / (n + 1 : ℝ)

theorem sampledRowMass_pos {n : ℕ} (W : Weights) (a : SampledRow n) :
    0 < sampledRowMass W a :=
  div_pos (a.1.probability_pos W) (by positivity)

theorem sum_sampledRowMass (W : Weights) (n : ℕ) :
    ∑ a : SampledRow n, sampledRowMass W a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sampledRowMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  simp only [mul_div_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0), Configuration.sum_probability]

/-- The linear statistic in the exponential weight of the joint transform. -/
def sampledRowExponent {n : ℕ} (k h : ℝ) (a : SampledRow n) : ℝ :=
  k * (exitPosition a.1 a.2 : ℝ) + h * (a.2.val : ℝ)

theorem sampledRowExponent_eq_scaled {n : ℕ} (k h : ℝ) (a : SampledRow n) :
    sampledRowExponent k h a = (n + 1 : ℝ) * (k * sampledHeight a + h * sampledTime a) := by
  unfold sampledRowExponent sampledHeight sampledTime
  field_simp

theorem sampledRow_moment_eq (W : Weights) (n : ℕ) (k h : ℝ) :
    ∑ a : SampledRow n, sampledRowMass W a * Real.exp (sampledRowExponent k h a) =
      jointRowTransform W n k h / (n + 1 : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold jointRowTransform
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  unfold sampledRowMass sampledRowExponent
  ring

theorem jointRowTransform_pos (W : Weights) (n : ℕ) (k h : ℝ) :
    0 < jointRowTransform W n k h := by
  have hx : 0 < jointRowTransform W n k h / (n + 1 : ℝ) := by
    rw [← sampledRow_moment_eq]
    refine Finset.sum_pos' (fun a _ => mul_nonneg (sampledRowMass_pos W a).le (Real.exp_nonneg _)) ?_
    let σ : Configuration (n + 1) := ⟨Edges.staircase _, Edges.staircase_domainWall _⟩
    exact ⟨(σ, 0), Finset.mem_univ _, mul_pos (sampledRowMass_pos W _) (Real.exp_pos _)⟩
  have hN : (0 : ℝ) < n + 1 := by positivity
  simpa only [zero_mul] using (lt_div_iff₀ hN).mp hx

theorem exp_jointRowLogMoment (W : Weights) (n : ℕ) (k h : ℝ) :
    Real.exp ((n + 1 : ℝ) * jointRowLogMoment W n k h) =
      jointRowTransform W n k h / (n + 1 : ℝ) := by
  unfold jointRowLogMoment
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (n + 1 : ℝ) ≠ 0),
    Real.exp_log (div_pos (jointRowTransform_pos W n k h) (by positivity))]

/-- Exact tilted law of the sampled row. -/
def tiltedSampledRowMass {n : ℕ} (W : Weights) (k h : ℝ) (a : SampledRow n) : ℝ :=
  sampledRowMass W a * Real.exp (sampledRowExponent k h a) /
    (jointRowTransform W n k h / (n + 1 : ℝ))

theorem tiltedSampledRowMass_pos {n : ℕ} (W : Weights) (k h : ℝ) (a : SampledRow n) :
    0 < tiltedSampledRowMass W k h a :=
  div_pos (mul_pos (sampledRowMass_pos W a) (Real.exp_pos _))
    (div_pos (jointRowTransform_pos W n k h) (by positivity))

theorem sum_tiltedSampledRowMass (W : Weights) (n : ℕ) (k h : ℝ) :
    ∑ a : SampledRow n, tiltedSampledRowMass W k h a = 1 := by
  unfold tiltedSampledRowMass
  simp_rw [div_eq_mul_inv _ (jointRowTransform W n k h / (n + 1 : ℝ))]
  rw [← Finset.sum_mul, sampledRow_moment_eq, mul_inv_cancel₀]
  exact (div_pos (jointRowTransform_pos W n k h) (by positivity)).ne'

/-- The mass of a finite event under a sampled-row law. -/
def sampledRowEventMass {n : ℕ} (m : SampledRow n → ℝ) (A : Set (SampledRow n)) : ℝ := by
  classical
  exact ∑ a, if a ∈ A then m a else 0

def sampledRowRectangle (n : ℕ) (x y ε : ℝ) : Set (SampledRow n) :=
  {a | |sampledHeight a - x| < ε ∧ |sampledTime a - y| < ε}

/-- The finite rectangle lower bound obtained by inverting the tilted law. -/
theorem sampledRowRectangle_lower (W : Weights) (n : ℕ) (k h x y ε : ℝ) :
    Real.exp ((n + 1 : ℝ) *
      (jointRowLogMoment W n k h - k * x - h * y - ε * (|k| + |h|))) *
      sampledRowEventMass (tiltedSampledRowMass W k h) (sampledRowRectangle n x y ε) ≤
      sampledRowEventMass (sampledRowMass W) (sampledRowRectangle n x y ε) := by
  classical
  unfold sampledRowEventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ sampledRowRectangle n x y ε
  · simp only [ha, if_true, tiltedSampledRowMass]
    have hRect : |sampledHeight a - x| < ε ∧ |sampledTime a - y| < ε := ha
    have hX : k * (sampledHeight a - x) ≤ |k| * ε := by
      calc
        _ ≤ |k * (sampledHeight a - x)| := le_abs_self _
        _ = |k| * |sampledHeight a - x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hRect.1.le (abs_nonneg k)
    have hT : h * (sampledTime a - y) ≤ |h| * ε := by
      calc
        _ ≤ |h * (sampledTime a - y)| := le_abs_self _
        _ = |h| * |sampledTime a - y| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hRect.2.le (abs_nonneg h)
    let N : ℝ := n + 1
    let J := jointRowLogMoment W n k h
    let b := N * (J - k * x - h * y - ε * (|k| + |h|))
    have hB : b + sampledRowExponent k h a ≤ N * J := by
      rw [sampledRowExponent_eq_scaled]
      change b + N * (k * sampledHeight a + h * sampledTime a) ≤ N * J
      unfold b
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by unfold N; positivity)
      linarith
    have hZ : 0 < jointRowTransform W n k h / N :=
      div_pos (jointRowTransform_pos W n k h) (by unfold N; positivity)
    change Real.exp b * (sampledRowMass W a * Real.exp (sampledRowExponent k h a) /
        (jointRowTransform W n k h / N)) ≤ sampledRowMass W a
    rw [← mul_div_assoc, div_le_iff₀ hZ, mul_left_comm (Real.exp b), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sampledRowMass_pos W a).le
    rw [← exp_jointRowLogMoment]
    exact Real.exp_le_exp.mpr hB
  · simp [ha]

/-- The sampled-row exponential moment under the exact tilt. -/
theorem tiltedSampledRow_moment (W : Weights) (n : ℕ) (k h a b : ℝ) :
    ∑ s : SampledRow n, tiltedSampledRowMass W k h s *
      Real.exp (sampledRowExponent a b s) =
    Real.exp ((n + 1 : ℝ) * (jointRowLogMoment W n (k + a) (h + b) - jointRowLogMoment W n k h)) := by
  have hExp (s : SampledRow n) :
      Real.exp (sampledRowExponent k h s) * Real.exp (sampledRowExponent a b s) =
        Real.exp (sampledRowExponent (k + a) (h + b) s) := by
    rw [← Real.exp_add]
    unfold sampledRowExponent
    congr 1
    ring
  calc
    _ = ∑ s : SampledRow n,
        (sampledRowMass W s * Real.exp (sampledRowExponent (k + a) (h + b) s)) *
        (jointRowTransform W n k h / (n + 1 : ℝ))⁻¹ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [tiltedSampledRowMass, div_eq_mul_inv]
      calc
        _ = sampledRowMass W s *
            (Real.exp (sampledRowExponent k h s) * Real.exp (sampledRowExponent a b s)) *
            (jointRowTransform W n k h / (n + 1 : ℝ))⁻¹ := by ring
        _ = _ := by rw [hExp]
    _ = _ := by
      rw [← Finset.sum_mul, sampledRow_moment_eq, ← div_eq_mul_inv,
        mul_sub, Real.exp_sub, exp_jointRowLogMoment, exp_jointRowLogMoment]

/-- Exponential Markov bound for a directional statistic of the tilted row. -/
theorem tiltedSampledRowEventMass_le (W : Weights) (n : ℕ) (k h a b t : ℝ)
    (E : Set (SampledRow n)) (hE : ∀ s ∈ E, t ≤ a * sampledHeight s + b * sampledTime s) :
    sampledRowEventMass (tiltedSampledRowMass W k h) E ≤
      Real.exp ((n + 1 : ℝ) *
        (jointRowLogMoment W n (k + a) (h + b) - jointRowLogMoment W n k h - t)) := by
  classical
  have hScale := Real.exp_pos ((n + 1 : ℝ) * t)
  apply (mul_le_mul_iff_of_pos_left hScale).mp
  rw [← Real.exp_add]
  have he : (n + 1 : ℝ) * t +
      (n + 1 : ℝ) * (jointRowLogMoment W n (k + a) (h + b) - jointRowLogMoment W n k h - t) =
      (n + 1 : ℝ) * (jointRowLogMoment W n (k + a) (h + b) - jointRowLogMoment W n k h) := by ring
  rw [he, ← tiltedSampledRow_moment, sampledRowEventMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : s ∈ E
  · simp only [hs, if_true]
    rw [mul_comm (Real.exp _), sampledRowExponent_eq_scaled]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hE s hs) (by positivity))) (tiltedSampledRowMass_pos W k h s).le
  · simp [hs, mul_nonneg (tiltedSampledRowMass_pos W k h s).le (Real.exp_nonneg _)]

theorem exitPosition_monotone {N : ℕ} (σ : Configuration N) :
    Monotone (exitPosition σ) := by
  intro r s hrs
  simp only [exitPosition, outerColumn_eq_pathColumn]
  exact add_le_add_right (by exact_mod_cast σ.pathRows.outermostColumn_monotone hrs) _

/-- A sampled rectangle below the fixed row and beyond its column
threshold gives a lower bound for the fixed-row tail. -/
theorem sampledRowRectangle_le_upperTail {n : ℕ} (W : Weights) (r : Fin (n + 1))
    (u x y ε : ℝ) (hX : u / (n + 1 : ℝ) ≤ x - ε) (hT : y + ε ≤ (r.val : ℝ) / (n + 1 : ℝ)) :
    sampledRowEventMass (sampledRowMass W) (sampledRowRectangle n x y ε) ≤
      upperTailProbability W r u := by
  classical
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hImp (σ : Configuration (n + 1)) (s : Fin (n + 1))
      (hs : (σ, s) ∈ sampledRowRectangle n x y ε) :
      u ≤ (exitPosition σ r : ℝ) := by
    have ht : |sampledTime (σ, s) - y| < ε := hs.2
    have hx : |sampledHeight (σ, s) - x| < ε := hs.1
    have hRow : s ≤ r := by
      have h := (abs_lt.mp ht).2
      have hlt : (s.val : ℝ) / (n + 1 : ℝ) < (r.val : ℝ) / (n + 1 : ℝ) := by
        change (s.val : ℝ) / (n + 1 : ℝ) - y < ε at h
        linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hN).mp hlt |>.le
    have hCol : u ≤ (exitPosition σ s : ℝ) := by
      have h := (abs_lt.mp hx).1
      have hle : u / (n + 1 : ℝ) ≤ (exitPosition σ s : ℝ) / (n + 1 : ℝ) := by
        change -ε < (exitPosition σ s : ℝ) / (n + 1 : ℝ) - x at h
        linarith
      exact (div_le_div_iff_of_pos_right hN).mp hle
    exact hCol.trans (by exact_mod_cast exitPosition_monotone σ hRow)
  unfold sampledRowEventMass upperTailProbability
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro σ _
  by_cases h : u ≤ (exitPosition σ r : ℝ)
  · rw [if_pos h]
    calc
      _ ≤ ∑ s : Fin (n + 1), σ.probability W / (n + 1 : ℝ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with hs
        · exact le_rfl
        · exact div_nonneg (σ.probability_pos W).le hN.le
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hN.ne']
  · rw [if_neg h]
    exact le_of_eq (Finset.sum_eq_zero fun s _ => by
      rw [if_neg (fun hs => h (hImp σ s hs))])

/-- The fixed-row exponential upper bound in §4.2. -/
theorem upperTail_le_jointRowTransform {n : ℕ} (W : Weights) {k h : ℝ} (hk : 0 ≤ k)
    (r : Fin (n + 1)) (u : ℝ) :
    upperTailProbability W r u ≤
      Real.exp (-k * u - h * (r.val : ℝ)) * jointRowTransform W n k h := by
  classical
  unfold upperTailProbability jointRowTransform
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  by_cases hu : u ≤ (exitPosition σ r : ℝ)
  · rw [if_pos hu, mul_left_comm]
    let g (j : Fin (n + 1)) := Real.exp (k * (exitPosition σ j : ℝ) + h * (j.val : ℝ))
    have hs : g r ≤ ∑ j, g j :=
      Finset.single_le_sum (f := g) (fun j _ => Real.exp_nonneg _) (Finset.mem_univ r)
    have he : Real.exp (k * u + h * (r.val : ℝ)) ≤
        Real.exp (k * (exitPosition σ r : ℝ) + h * (r.val : ℝ)) :=
      Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hu hk) _)
    have hF := mul_le_mul_of_nonneg_left (he.trans hs)
      (Real.exp_nonneg (-k * u - h * (r.val : ℝ)))
    rw [← Real.exp_add, show -k * u - h * (r.val : ℝ) + (k * u + h * (r.val : ℝ)) = 0 by ring,
      Real.exp_zero] at hF
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hF (σ.probability_pos W).le
  · rw [if_neg hu]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (σ.probability_pos W).le
      (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _))

end

end SixVertexJams.Probe
