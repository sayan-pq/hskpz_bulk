import SixVertexJams.GeometricMeshLower
import SixVertexJams.GeometricLPPExitMesh

/-! # Dyadic mesh geometry at an enlarged square -/

namespace SixVertexJams.GeometricLPP

open Set Filter
open scoped Topology

noncomputable section

def roundedMeshCount (j : ℕ) : ℕ := 2^j
def roundedMeshFraction (j : ℕ) : ℝ := (roundedMeshCount j : ℝ)⁻¹
def roundedMeshSpacing (T : ℝ) (j : ℕ) : ℝ := T * roundedMeshFraction j

def roundedMeshStep (q T : ℝ) (j n : ℕ) : ℕ :=
  ⌈roundedMeshSpacing T j * geometricEdgeHorizontal q (n+1)⌉₊

def roundedMeshFuture (j n : ℕ) : ℕ := n + ⌊roundedMeshFraction j * (n+1:ℝ)⌋₊
abbrev RoundedMeshLabel (j : ℕ) := Fin (roundedMeshCount j) ⊕ Fin (roundedMeshCount j)

theorem roundedMeshCount_pos (j : ℕ) : 0 < roundedMeshCount j := by
  unfold roundedMeshCount
  positivity

theorem roundedMeshFraction_pos (j : ℕ) : 0 < roundedMeshFraction j :=
  inv_pos.mpr (by exact_mod_cast roundedMeshCount_pos j)

theorem roundedMeshFraction_le_one (j : ℕ) : roundedMeshFraction j ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast roundedMeshCount_pos j

theorem roundedMeshSpacing_pos {T : ℝ} (hT : 0 < T) (j : ℕ) :
    0 < roundedMeshSpacing T j :=
  mul_pos hT (roundedMeshFraction_pos j)

theorem roundedMeshCount_mul_spacing (T : ℝ) (j : ℕ) :
    (roundedMeshCount j:ℝ)*roundedMeshSpacing T j = T := by
  unfold roundedMeshSpacing roundedMeshFraction
  rw [mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast (roundedMeshCount_pos j).ne'), mul_one]

theorem roundedMeshStep_pos {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (j n : ℕ) :
    0 < roundedMeshStep q T j n := by
  apply Nat.ceil_pos.mpr
  exact mul_pos (roundedMeshSpacing_pos hT j) (geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n))

def roundedMeshLabelIndex (q T : ℝ) (j n : ℕ) (a : Fin (n+1)) : Fin (roundedMeshCount j) :=
  ⟨min (roundedMeshCount j - 1) (a.val / roundedMeshStep q T j n), by
    have h := min_le_left (roundedMeshCount j - 1) (a.val / roundedMeshStep q T j n)
    have hp := roundedMeshCount_pos j
    omega⟩

def roundedMeshOldPoint (q T : ℝ) (j n : ℕ) (k : Fin (roundedMeshCount j)) : Fin (n+1) :=
  ⟨min n (k.val * roundedMeshStep q T j n), Nat.lt_succ_of_le (min_le_left _ _)⟩

def roundedMeshOldTarget (q T : ℝ) (j n : ℕ) (i : RoundedMeshLabel j) : AxisEntrance n n :=
  Sum.map (roundedMeshOldPoint q T j n) (roundedMeshOldPoint q T j n) i

def roundedMeshFuturePoint (q T : ℝ) (j n : ℕ) (k : Fin (roundedMeshCount j)) :
    Fin (roundedMeshFuture j n + 1) :=
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right _ _)) (roundedMeshOldPoint q T j n k)

def roundedMeshFutureTarget (q T : ℝ) (j n : ℕ) (i : RoundedMeshLabel j) :
    AxisEntrance (roundedMeshFuture j n) (roundedMeshFuture j n) :=
  Sum.map (roundedMeshFuturePoint q T j n) (roundedMeshFuturePoint q T j n) i

def roundedMeshObservedLabel (q T : ℝ) (j n : ℕ) (a : AxisEntrance n n) : RoundedMeshLabel j :=
  Sum.map (roundedMeshLabelIndex q T j n) (roundedMeshLabelIndex q T j n) a

private theorem roundedMeshPoint_le (q T : ℝ) (j n : ℕ) (a : Fin (n+1)) :
    (roundedMeshFuturePoint q T j n (roundedMeshLabelIndex q T j n a)).val ≤ a.val := by
  let d := roundedMeshStep q T j n
  change min n (min (roundedMeshCount j-1) (a.val/d) * d) ≤ a.val
  exact (min_le_right _ _).trans ((Nat.mul_le_mul_right d (min_le_right _ _)).trans (Nat.div_mul_le_self _ _))

def geometricRoundedExitMesh (q T : ℝ) (j n : ℕ) : RoundedExitMesh n (roundedMeshFuture j n) where
  left := roundedMeshFuturePoint q T j n ∘ roundedMeshLabelIndex q T j n
  right := roundedMeshFuturePoint q T j n ∘ roundedMeshLabelIndex q T j n
  left_le := roundedMeshPoint_le q T j n
  right_le := roundedMeshPoint_le q T j n

theorem geometricRoundedExitMesh_target (q T : ℝ) (j n : ℕ) (a : AxisEntrance n n) :
    (geometricRoundedExitMesh q T j n).target a =
      roundedMeshFutureTarget q T j n (roundedMeshObservedLabel q T j n a) := by
  cases a <;> rfl

private theorem roundedMesh_raw_gap {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    (j n : ℕ) (a : Fin (n+1))
    (ha : ((a.val:ℝ)+1) / geometricEdgeHorizontal q (n+1) ≤ T) :
    a.val - (roundedMeshOldPoint q T j n (roundedMeshLabelIndex q T j n a)).val <
      roundedMeshStep q T j n := by
  let d := roundedMeshStep q T j n
  let P := roundedMeshCount j
  have hd : 0 < d := roundedMeshStep_pos hq hq₁ hT j n
  have hH : 0 < geometricEdgeHorizontal q (n+1) := geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)
  have hL : roundedMeshSpacing T j * geometricEdgeHorizontal q (n+1) ≤ (d:ℝ) := Nat.le_ceil _
  have hPd : ((a.val:ℝ)+1) ≤ (P:ℝ)*(d:ℝ) := by
    have hPt : 0 ≤ (P:ℝ) := Nat.cast_nonneg _
    have h := mul_le_mul_of_nonneg_left hL hPt
    rw [← mul_assoc, roundedMeshCount_mul_spacing T j] at h
    exact ((div_le_iff₀ hH).mp ha).trans h
  have hDiv : a.val/d < P := (Nat.div_lt_iff_lt_mul hd).mpr (by
    have h : (a.val+1:ℕ) ≤ P*d := by exact_mod_cast hPd
    omega)
  have hmin : min (P-1) (a.val/d) = a.val/d := min_eq_right (by omega)
  change a.val - min n (min (P-1) (a.val/d)*d) < d
  rw [hmin, min_eq_right ((Nat.div_mul_le_self _ _).trans (Nat.le_of_lt_succ a.isLt))]
  have hm := Nat.mod_add_div a.val d
  rw [mul_comm] at hm
  exact (by omega : a.val - a.val / d * d = a.val % d) ▸ Nat.mod_lt _ hd

/-- The raw continuation gap is no larger than one old mesh step for
every exit in the observed compact window. -/
theorem roundedMesh_continuationGap_le_step {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    (j n : ℕ) (a : AxisEntrance n n) (ha : |exitTime q n a| ≤ T) :
    (geometricRoundedExitMesh q T j n).continuationGap a ≤ roundedMeshStep q T j n := by
  have hH := geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)
  cases a with
  | inl a =>
    simp only [exitTime, Sum.elim_inl, neg_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤
      ((a.val:ℝ)+1)/geometricEdgeHorizontal q (n+1))] at ha
    have h := roundedMesh_raw_gap hq hq₁ hT j n a ha
    change (a.val+1) - ((roundedMeshOldPoint q T j n (roundedMeshLabelIndex q T j n a)).val+1) + 1 ≤ _
    omega
  | inr a =>
    simp only [exitTime, Sum.elim_inr, abs_of_nonneg (by positivity : (0:ℝ) ≤
      ((a.val:ℝ)+1)/geometricEdgeHorizontal q (n+1))] at ha
    have h := roundedMesh_raw_gap hq hq₁ hT j n a ha
    change (a.val+1) - ((roundedMeshOldPoint q T j n (roundedMeshLabelIndex q T j n a)).val+1) + 1 ≤ _
    omega

theorem roundedMesh_old_time_distance_le_step {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    (j n : ℕ) (a : AxisEntrance n n) (ha : |exitTime q n a| ≤ T) :
    |exitTime q n a - exitTime q n
      (roundedMeshOldTarget q T j n (roundedMeshObservedLabel q T j n a))| ≤
      (roundedMeshStep q T j n:ℝ)/geometricEdgeHorizontal q (n+1) := by
  let H := geometricEdgeHorizontal q (n+1)
  have hH : 0 < H := geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)
  have hLocal (a : Fin (n+1)) (hA : ((a.val:ℝ)+1)/H ≤ T) :
      |((a.val:ℝ)+1)/H - (((roundedMeshOldPoint q T j n (roundedMeshLabelIndex q T j n a)).val:ℝ)+1)/H| ≤
        (roundedMeshStep q T j n:ℝ)/H := by
    let b := (roundedMeshOldPoint q T j n (roundedMeshLabelIndex q T j n a)).val
    have hB : b ≤ a.val := roundedMeshPoint_le q T j n a
    have hg : a.val-b < roundedMeshStep q T j n := roundedMesh_raw_gap hq hq₁ hT j n a hA
    change |((a.val:ℝ)+1)/H - ((b:ℝ)+1)/H| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hH, show (a.val:ℝ)+1-((b:ℝ)+1)=(a.val:ℝ)-b by ring,
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hB)), ← Nat.cast_sub hB]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hg.le) hH.le
  cases a with
  | inl a =>
    have ha' : ((a.val:ℝ)+1)/H ≤ T := by
      simpa only [exitTime, Sum.elim_inl, neg_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ ((a.val:ℝ)+1)/H), H] using ha
    simp only [roundedMeshOldTarget, roundedMeshObservedLabel, Sum.map_inl, exitTime, Sum.elim_inl, neg_div]
    rw [neg_sub_neg, abs_sub_comm]
    exact hLocal a ha'
  | inr a =>
    have ha' : ((a.val:ℝ)+1)/H ≤ T := by
      simpa only [exitTime, Sum.elim_inr,
        abs_of_nonneg (by positivity : 0 ≤ ((a.val:ℝ)+1)/H), H] using ha
    exact hLocal a ha'

theorem tendsto_roundedMeshStep_div_horizontal {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (j : ℕ) :
    Tendsto (fun n : ℕ => (roundedMeshStep q T j n:ℝ)/geometricEdgeHorizontal q (n+1))
      atTop (𝓝 (roundedMeshSpacing T j)) := by
  let H (n : ℕ) := geometricEdgeHorizontal q (n+1)
  let δ := roundedMeshSpacing T j
  have hH (n : ℕ) : 0 < H n := geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)
  have hInv : Tendsto (fun n => 1/H n) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_geometricEdgeHorizontal_succ hq hq₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hInv.const_add δ) ?_ ?_
  · intro n
    apply (le_div_iff₀ (hH n)).mpr
    exact Nat.le_ceil _
  · intro n
    apply (div_le_iff₀ (hH n)).mpr
    rw [add_mul, one_div, inv_mul_cancel₀ (hH n).ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg (roundedMeshSpacing_pos hT j).le (hH n).le)).le

theorem tendsto_roundedMeshFuture_ratio (j : ℕ) :
    Tendsto (fun n => (roundedMeshFuture j n+1:ℝ)/(n+1:ℝ)) atTop
      (𝓝 (1+roundedMeshFraction j)) := by
  let η := roundedMeshFraction j
  have hInv : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hInv) tendsto_const_nhds ?_ ?_
  · intro n
    have hN : 0 < (n+1:ℝ) := by positivity
    have hF := Nat.lt_floor_add_one (η*(n+1:ℝ))
    apply (le_div_iff₀ hN).mpr
    dsimp only [roundedMeshFuture]
    push_cast
    rw [sub_mul, div_mul_cancel₀ 1 hN.ne']
    nlinarith only [hF]
  · intro n
    have hN : 0 < (n+1:ℝ) := by positivity
    have hF := Nat.floor_le (mul_nonneg (roundedMeshFraction_pos j).le hN.le)
    apply (div_le_iff₀ hN).mpr
    dsimp only [roundedMeshFuture]
    push_cast
    nlinarith only [hF]

theorem tendsto_roundedMeshFraction_zero :
    Tendsto roundedMeshFraction atTop (𝓝 0) := by
  unfold roundedMeshFraction roundedMeshCount
  simpa only [roundedMeshFraction, roundedMeshCount, Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

theorem eventually_roundedMeshFuture_gt (j : ℕ) :
    ∀ᶠ n in atTop, n < roundedMeshFuture j n := by
  let η := roundedMeshFraction j
  have h := (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
    (roundedMeshFraction_pos j)
  filter_upwards [h.eventually (eventually_ge_atTop (1:ℝ))] with n hn
  have hind := (Nat.one_le_floor_iff _).mpr (show 1 ≤ η*((n:ℝ)+1) from hn)
  change n < n + ⌊η*((n:ℝ)+1)⌋₊
  exact Nat.lt_add_of_pos_right hind

theorem tendsto_roundedMeshFuture_vertical_ratio {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (j : ℕ) :
    Tendsto (fun n => geometricEdgeVertical q (roundedMeshFuture j n+1) /
      geometricEdgeVertical q (n+1)) atTop (𝓝 ((1+roundedMeshFraction j)^(1/3:ℝ))) := by
  have h := (Real.continuousAt_rpow_const (1+roundedMeshFraction j) (1/3)
    (Or.inr (by norm_num))).tendsto.comp (tendsto_roundedMeshFuture_ratio j)
  apply h.congr
  intro n
  simp only [Function.comp_apply, geometricEdgeVertical, Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow (by positivity) (by positivity),
    mul_div_mul_left _ _ (geometricCubicScale_pos hq hq₁).ne']

theorem tendsto_roundedMeshFuture_horizontal_ratio {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (j : ℕ) :
    Tendsto (fun n => geometricEdgeHorizontal q (roundedMeshFuture j n+1) /
      geometricEdgeHorizontal q (n+1)) atTop (𝓝 ((1+roundedMeshFraction j)^(2/3:ℝ))) := by
  have h := (Real.continuousAt_rpow_const (1+roundedMeshFraction j) (2/3)
    (Or.inr (by norm_num))).tendsto.comp (tendsto_roundedMeshFuture_ratio j)
  apply h.congr
  intro n
  simp only [Function.comp_apply, geometricEdgeHorizontal, Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow (by positivity) (by positivity),
    mul_div_mul_left _ _ (mul_pos (by norm_num) (geometricHorizontalScale_pos hq hq₁)).ne']

def roundedMeshLimitTime (T : ℝ) (j : ℕ) (i : RoundedMeshLabel j) : ℝ :=
  Sum.elim (fun k => -((k.val:ℝ)*roundedMeshSpacing T j))
    (fun k => (k.val:ℝ)*roundedMeshSpacing T j) i

private theorem tendsto_roundedMeshOldPoint_time {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    (j : ℕ) (k : Fin (roundedMeshCount j)) :
    Tendsto (fun n => (((roundedMeshOldPoint q T j n k).val:ℝ)+1) /
      geometricEdgeHorizontal q (n+1)) atTop (𝓝 ((k.val:ℝ)*roundedMeshSpacing T j)) := by
  let H (n : ℕ) := geometricEdgeHorizontal q (n+1)
  let D (n : ℕ) := roundedMeshStep q T j n
  have hH (n : ℕ) : 0 < H n := geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)
  have hD : Tendsto (fun n => (D n:ℝ)/H n) atTop (𝓝 (roundedMeshSpacing T j)) :=
    tendsto_roundedMeshStep_div_horizontal hq hq₁ hT j
  have hRatio : Tendsto (fun n : ℕ => (k.val:ℝ)*(D n:ℝ)/(n+1:ℝ)) atTop (𝓝 0) := by
    have hRaw := ((hD.mul (tendsto_geometricEdgeHorizontal_div_size q)).const_mul (k.val:ℝ))
    rw [mul_zero, mul_zero] at hRaw
    apply hRaw.congr
    intro n
    change (k.val:ℝ)*((D n:ℝ)/H n*(H n/(n+1:ℝ))) = _
    field_simp [(hH n).ne']
  have hNoClamp : ∀ᶠ n in atTop, k.val*D n ≤ n := by
    filter_upwards [hRatio.eventually_lt_const (show (0:ℝ)<1/2 by norm_num), eventually_ge_atTop 1] with n hn h1
    have hreal : 1 ≤ (n:ℝ) := by exact_mod_cast h1
    have hI := (div_lt_iff₀ (by positivity : 0<(n+1:ℝ))).mp hn
    have h' : ((k.val:ℝ)*(D n:ℝ)) ≤ n := by linarith only [hI,hreal]
    exact_mod_cast h'
  have hInv : Tendsto (fun n => 1/H n) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_geometricEdgeHorizontal_succ hq hq₁)
  have h := (hD.const_mul (k.val:ℝ)).add hInv
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hNoClamp] with n hn
  simp only [roundedMeshOldPoint]
  rw [min_eq_right hn, Nat.cast_mul, add_div, mul_div_assoc]

theorem tendsto_roundedMeshOldTarget_time {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    (j : ℕ) (i : RoundedMeshLabel j) :
    Tendsto (fun n => exitTime q n (roundedMeshOldTarget q T j n i)) atTop
      (𝓝 (roundedMeshLimitTime T j i)) := by
  cases i with
  | inl k =>
    simpa only [roundedMeshOldTarget, Sum.map_inl, exitTime, Sum.elim_inl, roundedMeshLimitTime,
      neg_div] using (tendsto_roundedMeshOldPoint_time hq hq₁ hT j k).neg
  | inr k =>
    exact tendsto_roundedMeshOldPoint_time hq hq₁ hT j k

theorem tendsto_roundedMeshFutureTarget_time {q T : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hT : 0 < T)
    (j : ℕ) (i : RoundedMeshLabel j) :
    Tendsto (fun n => exitTime q (roundedMeshFuture j n) (roundedMeshFutureTarget q T j n i))
      atTop (𝓝 (roundedMeshLimitTime T j i / (1+roundedMeshFraction j)^(2/3:ℝ))) := by
  have hScale : 0 < (1+roundedMeshFraction j)^(2/3:ℝ) := by
    exact Real.rpow_pos_of_pos (by linarith only [roundedMeshFraction_pos j]) _
  have h := (tendsto_roundedMeshOldTarget_time hq hq₁ hT j i).div
    (tendsto_roundedMeshFuture_horizontal_ratio hq hq₁ j) hScale.ne'
  apply h.congr
  intro n
  have hH₁ := (geometricEdgeHorizontal_pos hq hq₁ (Nat.succ_pos n)).ne'
  cases i <;> simp only [Pi.div_apply, roundedMeshOldTarget, roundedMeshFutureTarget,
    Sum.map_inl, Sum.map_inr, exitTime, Sum.elim_inl, Sum.elim_inr, roundedMeshFuturePoint,
    Fin.coe_castLE, div_div_div_cancel_right₀ hH₁]

end

end SixVertexJams.GeometricLPP
