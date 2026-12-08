import AggarwalHuang.RecenteringOnePairRegularity

/-!
# From two-time estimates to REG in Section 7.2

The polynomial mesh transfers Lemma 7.3 to a uniform regularity
estimate. The coarse Hölder control of (7.2) controls the error in
replacing the two sample times by mesh times.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def coarseRegularEvent (i : ℕ) (A : ℝ) : Set Ensemble :=
  {L | ∀ t ∈ onScaleInterval (i+1) (2*A), ∀ s ∈ onScaleInterval (i+1) (2*A),
    |L i s - L i t| ≤ 2*((i : ℝ)+1)^5*|s-t|^(1/3 : ℝ)}

/-- The coarse estimate (7.2), after removing the endpoint chord. -/
def HasCoarseRegularity (μ : Measure Ensemble) : Prop :=
  ∀ A ≥ 1, ∀ B ≥ 1, ∃ C > 1, ∃ c > 0, ∀ᶠ i : ℕ in atTop,
    let k := i+1
    μ ((coarseRegularEvent i A)ᶜ ∩ topEvent (onScaleTime k^2) (onScaleEndpoints k (3*A)) ∩
      mediumEvent (i+1) (-B*onScaleTime k^2) (B*onScaleTime k^2) (onScaleInterval k (3*A))) ≤
      ENNReal.ofReal (C*Real.exp (-c*((k : ℝ)^4)))

def regularMeshStep (i : ℕ) : ℝ := ((i : ℝ)+1)^(-(200 : ℝ))

def regularMeshEpsilon (i : ℕ) : ℝ := regularMeshStep i / onScaleTime (i+1)

def regularMeshIndices (i : ℕ) (A : ℝ) : Finset ℤ :=
  meshIndices (regularMeshEpsilon i) (2*A)

def regularMeshPoint (i : ℕ) (j : ℤ) : ℝ :=
  meshPoint (regularMeshEpsilon i) (i+1) j

private theorem regularMeshStep_pos (i : ℕ) : 0 < regularMeshStep i :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem regularMeshEpsilon_pos (i : ℕ) : 0 < regularMeshEpsilon i :=
  div_pos (regularMeshStep_pos i) (onScaleTime_pos (by omega))

private theorem regularMeshEpsilon_mul_time (i : ℕ) :
    regularMeshEpsilon i * onScaleTime (i+1) = regularMeshStep i :=
  div_mul_cancel₀ _ (onScaleTime_pos (by omega)).ne'

private theorem regularMeshPoint_mem {i : ℕ} {A : ℝ} {j : ℤ}
    (hj : j ∈ regularMeshIndices i A) :
    regularMeshPoint i j ∈ onScaleInterval (i+1) (2*A) := by
  have hM : regularMeshPoint i j ∈ parabolicMesh (regularMeshEpsilon i) (2*A) (i+1) :=
    ⟨j,hj,rfl⟩
  have h := (mem_parabolicMesh (regularMeshEpsilon_pos i) (Nat.succ_pos i) _).mp hM
  simpa only [onScaleInterval, mem_Icc, neg_mul] using abs_le.mp h.1

private theorem exists_regularMeshPoint_near {i : ℕ} {A t : ℝ} (hA : 1 ≤ A)
    (ht : t ∈ onScaleInterval (i+1) A) :
    ∃ j ∈ regularMeshIndices i A, |t-regularMeshPoint i j| ≤ regularMeshStep i := by
  have h : |t| ≤ A*onScaleTime (i+1) := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  have h' : |t| ≤ (2*A)*onScaleTime (i+1) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (onScaleTime_pos (by omega)).le)
  obtain ⟨j,hj,hjt⟩ := exists_meshPoint_near (regularMeshEpsilon_pos i) (by omega) h'
  rw [regularMeshEpsilon_mul_time i] at hjt
  exact ⟨j,hj,hjt⟩

set_option maxHeartbeats 1000000 in
private theorem regularMeshIndices_card_le (i : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ((regularMeshIndices i A).card : ℝ) ≤ 5*A*((i : ℝ)+1)^201 := by
  let k := (i : ℝ)+1
  let ε := regularMeshEpsilon i
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hε : 0 < ε := regularMeshEpsilon_pos _
  have hF : -⌊2*A/ε⌋ ≤ ⌊2*A/ε⌋ := by
    have h : 0 ≤ ⌊2*A/ε⌋ := Int.floor_nonneg.mpr (by positivity)
    omega
  have hcard := Int.card_Icc_of_le (a := -⌊2*A/ε⌋) (b := ⌊2*A/ε⌋) (by omega)
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hcard
  push_cast at hcast
  have hCount : ((regularMeshIndices i A).card : ℝ) ≤ 4*A/ε + 1 := by
    change ((Finset.Icc (-⌊2*A/ε⌋) ⌊2*A/ε⌋).card : ℝ) ≤ _
    have hEq : 4*A/ε = 2*(2*A/ε) := by ring
    rw [hEq]
    linarith only [hcast, Int.floor_le (2*A/ε)]
  have hTime : onScaleTime (i+1) ≤ k := by
    unfold onScaleTime
    rw [Nat.cast_add, Nat.cast_one]
    have h := Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num : (1/3 : ℝ) ≤ 1)
    simpa only [Real.rpow_one] using h
  have hE : ε⁻¹ ≤ k ^ (201 : ℕ) := by
    dsimp only [ε,regularMeshEpsilon,regularMeshStep]
    change (k ^ (-(200 : ℝ)) / onScaleTime (i+1))⁻¹ ≤ _
    rw [inv_div, Real.rpow_neg hk.le, div_inv_eq_mul, show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    rw [show k ^ (201 : ℕ) = k * k ^ (200 : ℕ) by rw [pow_succ, mul_comm]]
    exact mul_le_mul_of_nonneg_right hTime (pow_nonneg hk.le _)
  apply hCount.trans
  rw [div_eq_mul_inv]
  have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*A by positivity)
  have hPow : 1 ≤ k ^ (201 : ℕ) := one_le_pow₀ hk₁
  calc
    _ ≤ 4*A*k^201 + 1 := add_le_add_left h _
    _ ≤ 4*A*k^201 + A*k^201 := add_le_add_right
      (hPow.trans (le_mul_of_one_le_left (pow_nonneg hk.le 201) hA)) _
    _ = 5*A*k^201 := by rw [← add_mul, show 4*A+A = 5*A by ring]

def meshRegularEvent (i : ℕ) (A B : ℝ) : Set Ensemble :=
  {L | ∀ p ∈ regularMeshIndices i A, ∀ q ∈ regularMeshIndices i A,
    |L i (regularMeshPoint i q) - L i (regularMeshPoint i p)| ≤
      onePairAllowance i (2*A) B |regularMeshPoint i q - regularMeshPoint i p|}

private theorem onePairAllowance_mono_length (i : ℕ) {A B : ℝ} (h : 0 ≤ A+B) :
    Monotone (onePairAllowance i A B) := by
  intro d e hde
  have hk : 0 ≤ (i : ℝ)+1 := by positivity
  have h0 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hde hk)
  have ht : 0 ≤ onScaleTime (i+1) := (onScaleTime_pos (by omega)).le
  have hc : 0 ≤ 3*(A+B)*onScaleTime (i+1) := mul_nonneg (mul_nonneg (by norm_num) h) ht
  have h1 := mul_le_mul_of_nonneg_left hde hc
  unfold onePairAllowance
  linarith

private def regularRoundingError (i : ℕ) (A B : ℝ) : ℝ :=
  4 * Real.sqrt (2*((i : ℝ)+1)*regularMeshStep i) +
    6*(2*A+B)*onScaleTime (i+1)*regularMeshStep i +
    ((i : ℝ)+1)^(-(50 : ℝ)) +
    4*((i : ℝ)+1)^5*(regularMeshStep i)^(1/3 : ℝ)

set_option maxHeartbeats 1000000 in
private theorem increment_bound_of_mesh_and_coarse {i : ℕ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {L : Ensemble} (hMesh : L ∈ meshRegularEvent i A B) (hCoarse : L ∈ coarseRegularEvent i A)
    {t s : ℝ} (ht : t ∈ onScaleInterval (i+1) A) (hs : s ∈ onScaleInterval (i+1) A) :
    |L i s-L i t| ≤ 4 * Real.sqrt (((i : ℝ)+1)*|s-t|) +
      3*(2*A+B)*onScaleTime (i+1)*|s-t| + regularRoundingError i A B := by
  obtain ⟨p,hp,hpt⟩ := exists_regularMeshPoint_near hA ht
  obtain ⟨q,hq,hqs⟩ := exists_regularMeshPoint_near hA hs
  let x := regularMeshPoint i p
  let y := regularMeshPoint i q
  let k := (i : ℝ)+1
  let H := regularMeshStep i
  have hH : 0 ≤ H := (regularMeshStep_pos i).le
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hS : 0 ≤ onScaleTime (i+1) := (onScaleTime_pos (by omega)).le
  have hSub : onScaleInterval (i+1) A ⊆ onScaleInterval (i+1) (2*A) := by
    intro z hz
    have h := mul_le_mul_of_nonneg_right (show A ≤ 2*A by linarith) hS
    exact ⟨by linarith only [h,hz.1], hz.2.trans h⟩
  have hLength : |y-x| ≤ |s-t| + 2*H := by
    rw [show y-x = (y-s)+(s-t)+(t-x) by ring]
    have h := (abs_add_le ((y-s)+(s-t)) (t-x)).trans
      (add_le_add_left (abs_add_le (y-s) (s-t)) _)
    rw [abs_sub_comm y s] at h
    linarith only [h,hpt,hqs]
  have hC (w w' : ℝ) (hw : w ∈ onScaleInterval (i+1) (2*A))
      (hw' : w' ∈ onScaleInterval (i+1) (2*A)) (hww : |w'-w| ≤ H) :
      |L i w'-L i w| ≤ 2*k^5*H^(1/3 : ℝ) :=
    (hCoarse w hw w' hw').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hww (by norm_num)) (by positivity))
  have hX := hC x t (regularMeshPoint_mem hp) (hSub ht) hpt
  have hY := hC y s (regularMeshPoint_mem hq) (hSub hs) hqs
  have hM := (hMesh p hp q hq).trans
    (onePairAllowance_mono_length i (show 0 ≤ (2*A)+B by linarith) hLength)
  have hSqrt : Real.sqrt (k*(|s-t|+2*H)) ≤
      Real.sqrt (k*|s-t|) + Real.sqrt (2*k*H) := by
    rw [show k*(|s-t|+2*H) = k*|s-t|+2*k*H by ring]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (mul_nonneg hk (abs_nonneg (s-t))),
      Real.sq_sqrt (show 0 ≤ 2*k*H by positivity),
      mul_nonneg (Real.sqrt_nonneg (k*|s-t|)) (Real.sqrt_nonneg (2*k*H))]
  have hDecomp : |L i s - L i t| ≤
      |L i s - L i y| + |L i y - L i x| + |L i t - L i x| := by
    rw [show L i s - L i t = (L i s - L i y) + (L i y-L i x) - (L i t-L i x) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  apply hDecomp.trans
  change |L i y - L i x| ≤ onePairAllowance i (2*A) B (|s-t|+2*H) at hM
  unfold onePairAllowance at hM
  change |L i y-L i x| ≤ 4*Real.sqrt (k*(|s-t|+2*H)) +
    3*(2*A+B)*onScaleTime (i+1)*(|s-t|+2*H) + k^(-(50 : ℝ)) at hM
  unfold regularRoundingError
  change _ ≤ 4*Real.sqrt (k*|s-t|) + 3*(2*A+B)*onScaleTime (i+1)*|s-t| +
    (4*Real.sqrt (2*k*H)+6*(2*A+B)*onScaleTime (i+1)*H+k^(-(50 : ℝ))+
      4*k^5*H^(1/3 : ℝ))
  linarith only [hM,hSqrt,hX,hY]

private theorem regularRoundingError_le (i : ℕ) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    regularRoundingError i A B ≤ (4 * Real.sqrt 2 + 6*(2*A+B) + 5) *
      ((i : ℝ)+1)^(-(50 : ℝ)) := by
  let k := (i : ℝ)+1
  have hk₁ : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hk : 0 < k := zero_lt_one.trans_le hk₁
  have hS : onScaleTime (i+1) = k ^ (1/3 : ℝ) := by simp only [onScaleTime, Nat.cast_add, Nat.cast_one, k]
  have hSqrt : Real.sqrt (2*k*regularMeshStep i) ≤ Real.sqrt 2 * k^(-(50 : ℝ)) := by
    have hX : 2*k*regularMeshStep i = 2*k^(-(199 : ℝ)) := by
      change 2*k*k^(-(200 : ℝ)) = _
      rw [mul_assoc]
      nth_rw 1 [← Real.rpow_one k]
      rw [← Real.rpow_add hk]
      norm_num
    rw [hX, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_eq_rpow (k ^ (-(199 : ℝ))), ← Real.rpow_mul hk.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num))
      (Real.sqrt_nonneg _)
  have hDrift : onScaleTime (i+1)*regularMeshStep i ≤ k^(-(50 : ℝ)) := by
    rw [hS]
    change k ^ (1/3 : ℝ) * k ^ (-(200 : ℝ)) ≤ _
    rw [← Real.rpow_add hk]
    exact Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num)
  have hCoarse : k^5*(regularMeshStep i)^(1/3 : ℝ) ≤ k^(-(50 : ℝ)) := by
    change k ^ (5 : ℕ) * (k ^ (-(200 : ℝ))) ^ (1/3 : ℝ) ≤ _
    rw [← Real.rpow_mul hk.le, ← Real.rpow_natCast, ← Real.rpow_add hk]
    exact Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num)
  have hD := mul_le_mul_of_nonneg_left hDrift (show 0 ≤ 6*(2*A+B) by positivity)
  unfold regularRoundingError
  change 4*Real.sqrt (2*k*regularMeshStep i) + 6*(2*A+B)*onScaleTime (i+1)*regularMeshStep i +
    k^(-(50 : ℝ)) + 4*k^5*(regularMeshStep i)^(1/3 : ℝ) ≤
    (4*Real.sqrt 2+6*(2*A+B)+5)*k^(-(50 : ℝ))
  linarith only [hSqrt,hD,hCoarse]

private theorem eventually_regularRoundingError_le {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∀ᶠ i : ℕ in atTop, regularRoundingError i A B ≤ ((i : ℝ)+1)^(-(25 : ℝ)) := by
  have hPow : Tendsto (fun i : ℕ => ((i : ℝ)+1) ^ (25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hPow.eventually_ge_atTop (4*Real.sqrt 2+6*(2*A+B)+5)] with i hi
  apply (regularRoundingError_le i hA hB).trans
  refine (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem eventually_mesh_and_coarse_imp_regular {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∀ᶠ i : ℕ in atTop, meshRegularEvent i A B ∩ coarseRegularEvent i A ⊆
      onScaleRegularEvent i (onScaleInterval (i+1) A) (3*(2*A+B)) (i+1 : ℕ) := by
  filter_upwards [eventually_regularRoundingError_le hA hB] with i hE L ⟨hM,hC⟩ t ht s hs
  have h := increment_bound_of_mesh_and_coarse hA hB hM hC ht hs
  have hS : onScaleTime (i+1) = ((i : ℝ)+1) ^ (1/3 : ℝ) := by
    simp only [onScaleTime, Nat.cast_add, Nat.cast_one]
  unfold regularAllowance
  push_cast
  rw [← hS]
  exact h.trans (add_le_add_right hE _)

private def regularityExterior (i : ℕ) (A B : ℝ) : Set Ensemble :=
  topEvent (onScaleTime (i+1)^2) (onScaleInterval (i+1) (3*A)) ∩
    mediumEvent (i+1) (-B*onScaleTime (i+1)^2) (B*onScaleTime (i+1)^2)
      (onScaleInterval (i+1) (3*A))

private theorem mediumCurve_of_regularityExterior {i : ℕ} {A B : ℝ} (hB : 1 ≤ B)
    {L : Ensemble} (hO : StrictlyOrdered L) (hE : L ∈ regularityExterior i A B) :
    L ∈ mediumEvent i (-B*onScaleTime (i+1)^2) (B*onScaleTime (i+1)^2)
      (onScaleInterval (i+1) (3*A)) := by
  intro t ht
  have hTop := abs_le.mp ((mem_topEvent.mp hE.1) t ht)
  have hBelow := hE.2 t ht
  have hOrd : StrictAnti (fun j : ℕ => L j t) := strictAnti_nat_of_succ_lt fun j => hO j t
  have hl := hOrd.antitone (Nat.zero_le i)
  have hu := hO i t
  have hP := le_mul_of_one_le_left (sq_nonneg (onScaleTime (i+1))) hB
  change -B*onScaleTime (i+1)^2 ≤ -L i t-t^2/Real.sqrt 2 ∧
    -L i t-t^2/Real.sqrt 2 ≤ B*onScaleTime (i+1)^2
  change -B*onScaleTime (i+1)^2 ≤ -L (i+1) t-t^2/Real.sqrt 2 ∧
    -L (i+1) t-t^2/Real.sqrt 2 ≤ B*onScaleTime (i+1)^2 at hBelow
  simp only [parabolicResidual, zero_mul, sub_zero] at hTop
  exact ⟨by linarith only [hTop.2,hl,hP], by linarith only [hBelow.2,hu]⟩

private def meshPairBad (i : ℕ) (A B : ℝ) (p q : ℤ) : Set Ensemble :=
  {L | onePairAllowance i (2*A) B |regularMeshPoint i q-regularMeshPoint i p| <
    |L i (regularMeshPoint i q)-L i (regularMeshPoint i p)|}

set_option maxHeartbeats 1200000 in
private theorem measure_meshPairBad_le
    {μ : Measure Ensemble} (hOrd : ∀ᵐ L ∂μ, StrictlyOrdered L)
    {C : ℝ} (hPair : ∀ (i : ℕ) (A B : ℝ), 1 ≤ A → 1 ≤ B → ∀ (t s : ℝ),
      t ∈ onScaleInterval (i+1) A → s ∈ onScaleInterval (i+1) A → t ≤ s →
      μ ({L | onePairAllowance i A B (s-t) ≤ |L i s - L i t|} ∩
        mediumEvent i (-B*onScaleTime (i+1)^2) (B*onScaleTime (i+1)^2)
          (Icc (t-onScaleTime (i+1)) (s+onScaleTime (i+1)))) ≤
        ENNReal.ofReal (C * Real.exp (-(Real.log (i+1 : ℕ))^3)))
    (i : ℕ) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {p q : ℤ} (hp : p ∈ regularMeshIndices i A) (hq : q ∈ regularMeshIndices i A) :
    μ (regularityExterior i A B ∩ meshPairBad i A B p q) ≤
      ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
  let x := regularMeshPoint i p
  let y := regularMeshPoint i q
  let t := min x y
  let s := max x y
  let S := onScaleTime (i+1)
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hx : x ∈ onScaleInterval (i+1) (2*A) := regularMeshPoint_mem hp
  have hy : y ∈ onScaleInterval (i+1) (2*A) := regularMeshPoint_mem hq
  have ht : t ∈ onScaleInterval (i+1) (2*A) := ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
  have hs : s ∈ onScaleInterval (i+1) (2*A) := ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩
  have hts : t ≤ s := (min_le_left _ _).trans (le_max_left _ _)
  have hTimeSub : Icc (t-S) (s+S) ⊆ onScaleInterval (i+1) (3*A) := by
    intro r hr
    change -(3*A)*S ≤ r ∧ r ≤ (3*A)*S
    have ht' : -(2*A)*S ≤ t := ht.1
    have hs' : s ≤ (2*A)*S := hs.2
    have hAS : S ≤ A*S := le_mul_of_one_le_left hS.le hA
    exact ⟨by linarith only [ht',hAS,hr.1], by linarith only [hs',hAS,hr.2]⟩
  let Bad := {L : Ensemble | onePairAllowance i (2*A) B (s-t) ≤ |L i s - L i t|} ∩
    mediumEvent i (-B*S^2) (B*S^2) (Icc (t-S) (s+S))
  have hSub : regularityExterior i A B ∩ meshPairBad i A B p q ⊆
      Bad ∪ {L | ¬StrictlyOrdered L} := by
    rintro L ⟨hE,hBad⟩
    by_cases hO : StrictlyOrdered L
    swap
    · exact Or.inr hO
    apply Or.inl
    constructor
    · change onePairAllowance i (2*A) B |y-x| < |L i y-L i x| at hBad
      change onePairAllowance i (2*A) B (s-t) ≤ |L i s-L i t|
      rcases le_total x y with h | h
      · dsimp only [s,t]
        rw [max_eq_right h,min_eq_left h]
        simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hBad.le
      · dsimp only [s,t]
        rw [max_eq_left h,min_eq_right h,abs_sub_comm (L i x)]
        have hh := hBad.le
        rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr h)] at hh
        exact hh
    · exact fun r hr => mediumCurve_of_regularityExterior hB hO hE r (hTimeSub hr)
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ?_
  rw [ae_iff.mp hOrd, add_zero]
  exact hPair i (2*A) B (by linarith) hB t s ht hs hts

set_option maxHeartbeats 1500000 in
private theorem measure_meshRegular_failure_le
    {μ : Measure Ensemble} (hOrd : ∀ᵐ L ∂μ, StrictlyOrdered L)
    (hPair : HasOnePairRegularity μ) :
    ∃ C > 1, ∀ (i : ℕ) {A B : ℝ}, 1 ≤ A → 1 ≤ B →
      μ (regularityExterior i A B ∩ (meshRegularEvent i A B)ᶜ) ≤
        ENNReal.ofReal ((5*A*((i : ℝ)+1)^201)^2*C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
  obtain ⟨C,hC,h⟩ := hPair
  refine ⟨C,hC,fun i A B hA hB => ?_⟩
  classical
  let J := regularMeshIndices i A
  let F (i' : ℤ × ℤ) := regularityExterior i A B ∩ meshPairBad i A B i'.1 i'.2
  have hSub : regularityExterior i A B ∩ (meshRegularEvent i A B)ᶜ ⊆ ⋃ p ∈ J.product J, F p := by
    rintro L ⟨hE,hM⟩
    change ¬ (∀ p ∈ J, ∀ q ∈ J, _) at hM
    push_neg at hM
    obtain ⟨p,hp,q,hq,hBad⟩ := hM
    exact mem_iUnion₂.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,hE,hBad⟩
  have hN (p : ℤ × ℤ) (hp : p ∈ J.product J) :
      μ (F p) ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (i+1 : ℕ))^3)) := by
    exact measure_meshPairBad_le hOrd h i hA hB (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  refine ((measure_mono hSub).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (Finset.sum_le_sum hN).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  have hCount : ((J.product J).card : ℝ) ≤ (5*A*((i : ℝ)+1)^201)^2 := by
    change ((J ×ˢ J).card : ℝ) ≤ _
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (regularMeshIndices_card_le i hA) 2
  have hTail : 0 ≤ C*Real.exp (-(Real.log (i+1 : ℕ))^3) := by positivity
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    have hh := mul_le_mul_of_nonneg_right hCount hTail
    simpa only [mul_assoc] using hh)

private theorem eventually_meshUnion_rate_le (A C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ i : ℕ in atTop, (5*A*((i : ℝ)+1)^201)^2*C*Real.exp (-(Real.log (i+1 : ℕ))^3) ≤
      (5*A)^2*C*Real.exp (-(Real.log (i+1 : ℕ))^2) := by
  have hLog : Tendsto (fun i : ℕ => Real.log ((i : ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hLog.eventually_ge_atTop 403] with i hi
  let k := (i : ℝ)+1
  let l := Real.log k
  have hk : 0 < k := by dsimp [k]; positivity
  have hl : 403 ≤ l := hi
  have hl₀ : 0 ≤ l := by linarith
  have hPower : k ^ (402 : ℕ) = Real.exp ((402 : ℝ)*l) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hk]
    push_cast
    rw [mul_comm]
  have hTail : k^(402 : ℕ)*Real.exp (-l^3) ≤ Real.exp (-l^2) := by
    rw [hPower, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ l by linarith) hl₀
    have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg l)
    nlinarith only [h₁,h₂]
  simp only [Nat.cast_add,Nat.cast_one]
  change (5*A*k^201)^2*C*Real.exp (-l^3) ≤ _
  calc
    _ = (5*A)^2*C*(k^402*Real.exp (-l^3)) := by
      rw [mul_pow, ← pow_mul, show 201 * 2 = 402 by decide]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTail (mul_nonneg (sq_nonneg _) hC)

private theorem eventually_coarse_rate_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i : ℕ in atTop, Real.exp (-c*((↑(i+1) : ℝ)^4)) ≤
      Real.exp (-(Real.log (i+1 : ℕ))^2) := by
  have hPow : Tendsto (fun i : ℕ => ((i : ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hPow.eventually_ge_atTop c⁻¹] with i hi
  let k := (i : ℝ)+1
  have hk₁ : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hk : 0 < k := zero_lt_one.trans_le hk₁
  have hLog : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hk).trans (by linarith)
  have hLogSq : (Real.log k)^2 ≤ k^2 := pow_le_pow_left₀ (Real.log_nonneg hk₁) hLog _
  have hP : 1 ≤ c*k^2 := by
    have h := mul_le_mul_of_nonneg_left hi hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h
  simp only [Nat.cast_add,Nat.cast_one]
  change Real.exp (-c*k^4) ≤ Real.exp (-(Real.log k)^2)
  apply Real.exp_le_exp.mpr
  nlinarith only [hLogSq,mul_le_mul_of_nonneg_right hP (sq_nonneg k)]

private theorem absorb_initial_indices {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ᶠ n : ℕ in atTop, p n ≤ ENNReal.ofReal (B*Real.exp (-(Real.log (n+1 : ℕ))^2))) :
    ∃ C > 1, ∀ n : ℕ, p n ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (n+1 : ℕ))^2)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  let C := B + Real.exp ((Real.log (N+1 : ℕ))^2) + 1
  have hB' : B ≤ C := by dsimp [C]; linarith [Real.exp_pos ((Real.log (N+1 : ℕ))^2)]
  refine ⟨C, by dsimp [C]; linarith [Real.exp_pos ((Real.log (N+1 : ℕ))^2)], fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _)))
  · have hLog : Real.log (n+1 : ℕ) ≤ Real.log (N+1 : ℕ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
    have hLog₀ : 0 ≤ Real.log (n+1 : ℕ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have hLogSq := pow_le_pow_left₀ hLog₀ hLog 2
    have hC : Real.exp ((Real.log (N+1 : ℕ))^2) ≤ C := by dsimp [C]; linarith
    have h1 : 1 ≤ C*Real.exp (-(Real.log (n+1 : ℕ))^2) := by
      calc
        1 = Real.exp ((Real.log (N+1 : ℕ))^2) * Real.exp (-(Real.log (N+1 : ℕ))^2) := by
          rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        _ ≤ _ := mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg hLogSq))
          (Real.exp_nonneg _) (hB.trans hB')
    exact (hp n).trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1)

set_option maxHeartbeats 1200000 in
/-- Proposition 7.1 follows from (7.2) and Lemma 7.3 via the mesh. -/
theorem hasRegularEstimates_of_onePair_and_coarse
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hOrd : ∀ᵐ L ∂μ, StrictlyOrdered L)
    (hPair : HasOnePairRegularity μ) (hCoarse : HasCoarseRegularity μ) :
    HasRegularEstimates μ := by
  intro A hA B hB
  obtain ⟨C₁,hC₁,hM⟩ := measure_meshRegular_failure_le hOrd hPair
  obtain ⟨C₂,hC₂,c,hc,hC⟩ := hCoarse A hA B hB
  let p (i : ℕ) := μ ((onScaleRegularEvent i (onScaleInterval (i+1) A)
      (3*(2*A+B)) (i+1 : ℕ))ᶜ ∩ regularityExterior i A B)
  refine absorb_initial_indices (p := p) (fun _ => prob_le_one)
    (show 0 ≤ (5*A)^2*C₁+C₂ by positivity) ?_ |>.imp fun C h => ⟨h.1, fun i => ?_⟩
  · filter_upwards [eventually_mesh_and_coarse_imp_regular hA hB, hC,
      eventually_meshUnion_rate_le A C₁ (by linarith), eventually_coarse_rate_le hc]
      with i hReg hCoarseBound hMeshRate hCoarseRate
    let T := onScaleTime (i+1)
    let E := regularityExterior i A B
    let F := (coarseRegularEvent i A)ᶜ ∩ topEvent (T^2) (onScaleEndpoints (i+1) (3*A)) ∩
      mediumEvent (i+1) (-B*T^2) (B*T^2) (onScaleInterval (i+1) (3*A))
    have hEnd : onScaleEndpoints (i+1) (3*A) ⊆ onScaleInterval (i+1) (3*A) := by
      intro t ht
      have hT : 0 ≤ T := (onScaleTime_pos (Nat.succ_pos i)).le
      change t ∈ {-((3*A))*T, (3*A)*T} at ht
      rw [mem_insert_iff,mem_singleton_iff] at ht
      have hpos : 0 ≤ (3*A)*T := by positivity
      change -(3*A)*T ≤ t ∧ t ≤ (3*A)*T
      rcases ht with rfl | rfl <;> constructor <;> linarith
    have hBad :
        (onScaleRegularEvent i (onScaleInterval (i+1) A) (3*(2*A+B)) (i+1 : ℕ))ᶜ ∩ E ⊆
          (E ∩ (meshRegularEvent i A B)ᶜ) ∪ F := by
      rintro L ⟨hFailure,hE⟩
      by_cases hmesh : L ∈ meshRegularEvent i A B
      · exact Or.inr ⟨⟨fun h => hFailure (hReg ⟨hmesh,h⟩),
          topEvent_mono le_rfl hEnd hE.1⟩, hE.2⟩
      · exact Or.inl ⟨hE,hmesh⟩
    apply ((measure_mono hBad).trans (measure_union_le _ _)).trans
    have hhM := (hM i hA hB).trans (ENNReal.ofReal_le_ofReal hMeshRate)
    have hhC : μ F ≤ ENNReal.ofReal (C₂*Real.exp (-(Real.log (i+1 : ℕ))^2)) :=
      hCoarseBound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hCoarseRate (by linarith)))
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hhM hhC
  · simpa only [p, regularityExterior, inter_assoc] using h.2 i

end

end AggarwalHuang
