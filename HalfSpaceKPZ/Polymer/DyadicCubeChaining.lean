module

public import HalfSpaceKPZ.Polymer.DyadicPathBounds

/-! # Chaining nearby dyadic pairs on a unit cube -/

noncomputable section

public section

open Filter Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

abbrev UnitCube (ι : Type*) := ι → Icc (0:ℝ) 1
abbrev DyadicCubeGrid (ι : Type*) (n : ℕ) := ι → Fin (2^n+1)

/-- Convert a finite dyadic grid index to a point of the unit cube. -/
@[expose] def dyadicCubePoint {ι : Type*} (n : ℕ) (i : DyadicCubeGrid ι n) : UnitCube ι :=
  fun j => ⟨dyadicPathPoint n (i j).val,dyadicPathPoint_mem_unitInterval (Nat.le_of_lt_succ (i j).isLt)⟩

/-- Each coordinate offset is `-1`, `0` or `1`, clipped at the boundary. -/
@[expose] def dyadicCubeNeighbor {ι : Type*} {n : ℕ} (i : DyadicCubeGrid ι n) (c : ι → Fin 3) :
    DyadicCubeGrid ι n :=
  fun j => ⟨min (2^n) ((i j).val+(c j).val-1),Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem dyadicCubeNeighbor_close {ι : Type*} {n : ℕ} (i : DyadicCubeGrid ι n) (c : ι → Fin 3)
    (j : ι) :
    |(dyadicCubePoint n (dyadicCubeNeighbor i c) j:ℝ)-(dyadicCubePoint n i j:ℝ)| ≤ 1/(2:ℝ)^n := by
  have hi := (i j).isLt
  have hc := (c j).isLt
  have h₁ : (min (2^n) ((i j).val+(c j).val-1)) ≤ (i j).val+1 := by omega
  have h₂ : (i j).val ≤ (min (2^n) ((i j).val+(c j).val-1))+1 := by omega
  have h₁' : (min (2^n) ((i j).val+(c j).val-1):ℕ) ≤ (i j).val+1 := h₁
  have h₁r : (↑(min (2^n) ((i j).val+(c j).val-1)) : ℝ) ≤ ((i j).val:ℝ)+1 := by
    exact_mod_cast h₁'
  have h₂r : ((i j).val:ℝ) ≤ (↑(min (2^n) ((i j).val+(c j).val-1)) : ℝ)+1 := by
    exact_mod_cast h₂
  change |(↑(min (2^n) ((i j).val+(c j).val-1)) : ℝ)/(2:ℝ)^n - ((i j).val:ℝ)/(2:ℝ)^n| ≤ _
  have hN : 0 < (2:ℝ)^n := by positivity
  rw [← sub_div,abs_div,abs_of_pos hN,div_le_div_iff_of_pos_right hN]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem exists_dyadicCubeNeighbor_eq {ι : Type*} {n : ℕ} (i k : DyadicCubeGrid ι n)
    (h : ∀ j, (i j).val ≤ (k j).val+1 ∧ (k j).val ≤ (i j).val+1) :
    ∃ c : ι → Fin 3, dyadicCubeNeighbor i c = k := by
  classical
  let c (j : ι) : Fin 3 := if (k j).val < (i j).val then 0 else if k j = i j then 1 else 2
  refine ⟨c,?_⟩
  funext j
  apply Fin.ext
  change min (2^n) ((i j).val+(c j).val-1) = (k j).val
  have hk := (k j).isLt
  obtain ⟨h₁,h₂⟩ := h j
  unfold c
  split
  · change min (2^n) ((i j).val+0-1) = _
    omega
  · split
    · rename_i hEq
      rw [hEq]
      change min (2^n) ((i j).val+1-1) = _
      have hi := (i j).isLt
      omega
    · rename_i hn he
      have he' : (k j).val ≠ (i j).val := fun h => he (Fin.ext h)
      change min (2^n) ((i j).val+2-1) = _
      omega

private def dyadicCubeRound {ι : Type*} (n : ℕ) (x : UnitCube ι) : DyadicCubeGrid ι n :=
  fun j => ⟨⌊(x j:ℝ)*(2:ℝ)^n⌋₊,by
    apply Nat.lt_succ_of_le
    have hN : 0 ≤ (2:ℝ)^n := by positivity
    have h : (↑⌊(x j:ℝ)*(2:ℝ)^n⌋₊:ℝ) ≤ (2:ℝ)^n :=
      (Nat.floor_le (mul_nonneg (x j).property.1 hN)).trans
        (mul_le_of_le_one_left hN (x j).property.2)
    exact_mod_cast h⟩

/-- Every cube point is within one mesh interval of a dyadic grid point
in each coordinate. -/
theorem exists_dyadicCubePoint_close {ι : Type*} (n : ℕ) (x : UnitCube ι) :
    ∃ i : DyadicCubeGrid ι n, ∀ j, |(x j:ℝ)-(dyadicCubePoint n i j:ℝ)| ≤ 1/(2:ℝ)^n := by
  refine ⟨dyadicCubeRound n x,?_⟩
  intro j
  let k := ⌊(x j:ℝ)*(2:ℝ)^n⌋₊
  have hN : 0 < (2:ℝ)^n := by positivity
  have hlo : (k:ℝ) ≤ (x j:ℝ)*(2:ℝ)^n := Nat.floor_le (mul_nonneg (x j).property.1 hN.le)
  have hhi : (x j:ℝ)*(2:ℝ)^n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : (k:ℝ)/(2:ℝ)^n ≤ (x j:ℝ) := (div_le_iff₀ hN).2 hlo
  change |(x j:ℝ)-(k:ℝ)/(2:ℝ)^n| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  apply (le_div_iff₀ hN).2
  rw [sub_mul,div_mul_cancel₀ _ hN.ne']
  linarith

private theorem dyadicCubeRound_tendsto {ι : Type*} (x : UnitCube ι) :
    Tendsto (fun n => dyadicCubePoint n (dyadicCubeRound n x)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hG : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hG
  let k := ⌊(x j:ℝ)*(2:ℝ)^n⌋₊
  have hN : 0 < (2:ℝ)^n := by positivity
  have hlo : (k:ℝ) ≤ (x j:ℝ)*(2:ℝ)^n := Nat.floor_le (mul_nonneg (x j).property.1 hN.le)
  have hhi : (x j:ℝ)*(2:ℝ)^n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : (k:ℝ)/(2:ℝ)^n ≤ (x j:ℝ) := (div_le_iff₀ hN).2 hlo
  change ‖(k:ℝ)/(2:ℝ)^n-(x j:ℝ)‖ ≤ _
  rw [Real.norm_of_nonpos (sub_nonpos.mpr h₁),neg_sub,← one_div]
  have he : (x j:ℝ)-(k:ℝ)/(2:ℝ)^n = ((x j:ℝ)*(2:ℝ)^n-(k:ℝ))/(2:ℝ)^n := by
    rw [sub_div,mul_div_cancel_right₀ _ hN.ne']
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) hN.le

private def dyadicCubeDouble {ι : Type*} {n : ℕ} (i : DyadicCubeGrid ι n) :
    DyadicCubeGrid ι (n+1) := fun j => ⟨2*(i j).val,by
  rw [pow_succ]
  have h := (i j).isLt
  omega⟩

private theorem dyadicCubePoint_double {ι : Type*} {n : ℕ} (i : DyadicCubeGrid ι n) :
    dyadicCubePoint (n+1) (dyadicCubeDouble i) = dyadicCubePoint n i := by
  funext j
  apply Subtype.ext
  change dyadicPathPoint (n+1) (2*(i j).val) = dyadicPathPoint n (i j).val
  unfold dyadicPathPoint
  push_cast
  rw [pow_succ]
  field_simp

private theorem dyadicCubeRound_double_near {ι : Type*} (x : UnitCube ι) (n : ℕ) (j : ι) :
    (dyadicCubeDouble (dyadicCubeRound n x) j).val ≤ (dyadicCubeRound (n+1) x j).val+1 ∧
    (dyadicCubeRound (n+1) x j).val ≤ (dyadicCubeDouble (dyadicCubeRound n x) j).val+1 := by
  let v := (x j:ℝ)*(2:ℝ)^n
  let k := ⌊v⌋₊
  have hv : 0 ≤ v := mul_nonneg (x j).property.1 (by positivity)
  have h₁ : (k:ℝ) ≤ v := Nat.floor_le hv
  have h₂ : v < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : (x j:ℝ)*(2:ℝ)^(n+1) = 2*v := by rw [pow_succ]; unfold v; ring
  change 2*k ≤ ⌊(x j:ℝ)*(2:ℝ)^(n+1)⌋₊+1 ∧ ⌊(x j:ℝ)*(2:ℝ)^(n+1)⌋₊ ≤ 2*k+1
  rw [hm]
  have hlo : 2*k ≤ ⌊2*v⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hhi : ⌊2*v⌋₊ < 2*k+2 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  omega

private theorem dyadicCubeRound_near {ι : Type*} (x y : UnitCube ι) (n : ℕ)
    (h : ∀ j, |(x j:ℝ)-(y j:ℝ)| ≤ 1/(2:ℝ)^n) (j : ι) :
    (dyadicCubeRound n x j).val ≤ (dyadicCubeRound n y j).val+1 ∧
    (dyadicCubeRound n y j).val ≤ (dyadicCubeRound n x j).val+1 := by
  let a := (x j:ℝ)*(2:ℝ)^n
  let b := (y j:ℝ)*(2:ℝ)^n
  have ha : 0 ≤ a := mul_nonneg (x j).property.1 (by positivity)
  have hb : 0 ≤ b := mul_nonneg (y j).property.1 (by positivity)
  have hN : 0 < (2:ℝ)^n := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h j)
  have h₃ := mul_le_mul_of_nonneg_right h₁ hN.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hN.le
  rw [neg_mul,div_mul_cancel₀ _ hN.ne'] at h₃
  rw [div_mul_cancel₀ _ hN.ne'] at h₄
  have h₅ : a-b ≤ 1 := by unfold a b; linarith
  have h₆ : b-a ≤ 1 := by unfold a b; linarith
  change ⌊a⌋₊ ≤ ⌊b⌋₊+1 ∧ ⌊b⌋₊ ≤ ⌊a⌋₊+1
  constructor
  · have hlt : a < (⌊b⌋₊:ℝ)+2 := by linarith [Nat.lt_floor_add_one b]
    have hNat : ⌊a⌋₊ < ⌊b⌋₊+2 := (Nat.floor_lt ha).2 (by push_cast; exact hlt)
    omega
  · have hlt : b < (⌊a⌋₊:ℝ)+2 := by linarith [Nat.lt_floor_add_one a]
    have hNat : ⌊b⌋₊ < ⌊a⌋₊+2 := (Nat.floor_lt hb).2 (by push_cast; exact hlt)
    omega

/-- Bounds for simultaneous adjacent moves on every fine dyadic grid give
a continuous modulus on the entire cube. -/
theorem norm_cube_sub_le_of_dyadic_neighbors {ι : Type*} (f : UnitCube ι → ℝ)
    (hf : Continuous f) (N : ℕ) {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ n ≥ N, ∀ (i : DyadicCubeGrid ι n) (c : ι → Fin 3),
      ‖f (dyadicCubePoint n (dyadicCubeNeighbor i c))-f (dyadicCubePoint n i)‖ ≤ M*q^n)
    (x y : UnitCube ι) (hxy : ∀ j, |(x j:ℝ)-(y j:ℝ)| ≤ 1/(2:ℝ)^N) :
    ‖f x-f y‖ ≤ M*q^N + 2*(M*q^(N+1)/(1-q)) := by
  let F (n : ℕ) (x : UnitCube ι) := f (dyadicCubePoint n (dyadicCubeRound n x))
  have hStep (n : ℕ) (hn : N ≤ n) (z : UnitCube ι) : ‖F (n+1) z-F n z‖ ≤ M*q^(n+1) := by
    obtain ⟨c,hc⟩ := exists_dyadicCubeNeighbor_eq _ _ (dyadicCubeRound_double_near z n)
    have hh := h (n+1) (by omega) (dyadicCubeDouble (dyadicCubeRound n z)) c
    rw [hc,dyadicCubePoint_double] at hh
    exact hh
  have hLimit (z : UnitCube ι) : ‖f z-F N z‖ ≤ M*q^(N+1)/(1-q) := by
    have hSum (j : ℕ) : ‖F (N+j) z-F N z‖ ≤
        ∑ k ∈ Finset.range j, (M*q^(N+1))*q^k := by
      induction j with
      | zero => simp [F]
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have h' := hStep (N+j) (by omega) z
        have hEq : M*q^(N+j+1) = (M*q^(N+1))*q^j := by
          rw [show N+j+1 = N+1+j by omega,pow_add,mul_assoc]
        rw [hEq] at h'
        exact (norm_sub_le_norm_sub_add_norm_sub _ (F (N+j) z) _).trans
          ((add_le_add h' ih).trans_eq (add_comm _ _))
    have hT := ((hf.tendsto z).comp ((dyadicCubeRound_tendsto z).comp
      (tendsto_add_atTop_nat N))).sub (tendsto_const_nhds (x := F N z))
    have hT' : Tendsto (fun j : ℕ => ‖F (N+j) z-F N z‖) atTop (𝓝 ‖f z-F N z‖) := by
      simpa only [Function.comp_def,Nat.add_comm] using hT.norm
    apply le_of_tendsto' hT'
    intro j
    have hs := (summable_geometric_of_lt_one hq hq₁).mul_left (M*q^(N+1))
    refine (hSum j).trans ((hs.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ?_)
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq₁,div_eq_mul_inv]
  obtain ⟨c,hc⟩ := exists_dyadicCubeNeighbor_eq _ _ (dyadicCubeRound_near x y N hxy)
  have hc₁ := h N le_rfl (dyadicCubeRound N x) c
  rw [hc] at hc₁
  have hC : ‖F N x-F N y‖ ≤ M*q^N := (norm_sub_rev _ _).trans_le hc₁
  have hY : ‖F N y-f y‖ ≤ M*q^(N+1)/(1-q) := (norm_sub_rev _ _).trans_le (hLimit y)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f x) (F N x) (f y)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (F N x) (F N y) (f y)
  linarith [hLimit x]

end HalfSpaceKPZ.Polymer
