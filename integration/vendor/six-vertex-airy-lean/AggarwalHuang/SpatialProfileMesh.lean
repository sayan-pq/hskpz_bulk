import AggarwalHuang.CriticalSpatialProfiles
import SixVertexJams.OrderedHeatMesh

/-!
# Spatial profiles on a finite time mesh

The rank profile test is a distance to a fixed set of smooth profiles.
Its tolerance grows by at most the sup norm of the change in the row.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped ENNReal Topology

noncomputable section

def spatialProfileRow {m : ℕ} (Z : Block m) (t : UnitTime) : Fin (m+1) → ℝ :=
  fun i => ((m:ℝ)+1)^(-(2/3:ℝ)) * Z i t

theorem exists_heatMeshTime_close {M : ℕ} (hM : 0 < M) (t : UnitTime) :
    ∃ j : Fin (M+1), |(heatMeshTime M j:ℝ) - t| ≤ (M:ℝ)⁻¹ := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  let w := (M:ℝ)*(t:ℝ)
  have h₀ := Nat.floor_le (show 0 ≤ w from mul_nonneg hM'.le t.property.1)
  have h₁ := Nat.lt_floor_add_one w
  have hw : w ≤ (M:ℝ) := mul_le_of_le_one_right hM'.le t.property.2
  have hj : ⌊w⌋₊ ≤ M := by exact_mod_cast h₀.trans hw
  refine ⟨⟨⌊w⌋₊,Nat.lt_succ_of_le hj⟩,?_⟩
  change |(⌊w⌋₊:ℝ)/(M:ℝ) - t| ≤ (M:ℝ)⁻¹
  rw [div_sub' hM'.ne',abs_div,abs_of_pos hM',← one_div]
  apply div_le_div_of_nonneg_right _ hM'.le
  rw [abs_le]
  exact ⟨by linarith only [h₁],by linarith only [h₀]⟩

theorem spatialBridgeProfileEvent_of_mesh {m M : ℕ} {B e δ : ℝ} (hM : 0 < M)
    (hδ : 0 ≤ δ) {Z : Block m}
    (hGrid : ∀ j : Fin (M+1), spatialProfileRow Z (heatMeshTime M j) ∈ spatialProfileEvent m B e)
    (hVar : ∀ s t : UnitTime, |(s:ℝ)-t| ≤ (M:ℝ)⁻¹ →
      ∀ i : Fin (m+1), |spatialProfileRow Z s i-spatialProfileRow Z t i| ≤ δ) :
    Z ∈ spatialBridgeProfileEvent m B (e+δ) := by
  intro t
  obtain ⟨j,hj⟩ := exists_heatMeshTime_close hM t
  have hD : dist (spatialProfileRow Z t) (spatialProfileRow Z (heatMeshTime M j)) ≤ δ := by
    apply (dist_pi_le_iff hδ).mpr
    intro i
    rw [Real.dist_eq]
    exact hVar t (heatMeshTime M j) (by rwa [abs_sub_comm]) i
  exact Metric.infDist_le_infDist_add_dist.trans (add_le_add (hGrid j) hD)

def spatialProfileMeshSize (n : ℕ) : ℕ := n^10

private theorem physicalTime_sub_abs_le {a b : ℝ} (hab : a ≤ b)
    {M : ℕ} {s t : UnitTime} (h : |(s:ℝ)-t| ≤ (M:ℝ)⁻¹) :
    |physicalTime a b s-physicalTime a b t| ≤ (b-a)*(M:ℝ)⁻¹ := by
  have he : physicalTime a b s-physicalTime a b t = (b-a)*((s:ℝ)-t) := by
    simp only [physicalTime_apply]
    ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)

private theorem regularAllowance_le_of_mesh {i n : ℕ} {B D d : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hB : 0 ≤ B) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hi : n ≤ i+1) (hii : i+1 ≤ 2*n) (hd' : d ≤ D/(n:ℝ)^9) :
    regularAllowance i B (2*n) d ≤ (4*Real.sqrt (2*D)+2*B*D+1)/(n:ℝ)^4 := by
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hr : (n:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hi
  have hr' : (i:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast hii
  have hR : 1 ≤ (i:ℝ)+1 := hn.trans hr
  have hRad : (2*(n:ℝ))*d ≤ (2*D)/(n:ℝ)^8 := by
    refine (mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq ?_
    field_simp [hn'.ne']
  have hSqrt : Real.sqrt ((2*(n:ℝ))*d) ≤ Real.sqrt (2*D)/(n:ℝ)^4 := by
    refine (Real.sqrt_le_sqrt hRad).trans_eq ?_
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [show (n:ℝ)^8 = ((n:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hRpow : ((i:ℝ)+1)^(1/3:ℝ) ≤ 2*(n:ℝ) := by
    refine (le_trans ?_ hr')
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
      (show (1/3:ℝ) ≤ 1 by norm_num)
  have hDrift : B*((i:ℝ)+1)^(1/3:ℝ)*d ≤ (2*B*D)/(n:ℝ)^4 := by
    calc
      _ ≤ (B*(2*(n:ℝ)))*(D/(n:ℝ)^9) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRpow hB) hd' hd (by positivity)
      _ = (2*B*D)/(n:ℝ)^8 := by field_simp [hn'.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hn (by decide))
  have hSmall : ((i:ℝ)+1)^(-(25:ℝ)) ≤ 1/(n:ℝ)^4 := by
    refine (Real.rpow_le_rpow_of_nonpos hn' hr (by norm_num)).trans ?_
    simpa [Real.rpow_neg hn'.le,Real.rpow_natCast,one_div] using
      (inv_le_inv₀ (show 0 < (n:ℝ)^25 by positivity) (show 0 < (n:ℝ)^4 by positivity)).mpr
        (pow_le_pow_right₀ hn (show (4:ℕ) ≤ 25 by decide))
  unfold regularAllowance
  linarith only [mul_le_mul_of_nonneg_left hSqrt (by norm_num : (0:ℝ) ≤ 4),hDrift,hSmall,
    show (4*Real.sqrt (2*D)+2*B*D+1)/(n:ℝ)^4 =
      4*(Real.sqrt (2*D)/(n:ℝ)^4)+(2*B*D)/(n:ℝ)^4+1/(n:ℝ)^4 by ring]

def spatialProfileTolerance (n : ℕ) : ℝ := (n:ℝ)⁻¹ * (Real.log n)^7

private theorem eventually_profileMesh_error_le (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C/((m:ℝ)+1)^4 ≤ spatialProfileTolerance (m+1)/2 := by
  have hN : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hBig := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hN).eventually_ge_atTop (2*C)
  have hLog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  filter_upwards [hBig,hLog] with m hm hLog
  let n := (m:ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hm' : 2*C ≤ n^3 := hm
  have hl : 1 ≤ (Real.log n)^7 := one_le_pow₀ hLog
  have he : C/n^4 ≤ n⁻¹/2 := by
    apply (div_le_iff₀ (pow_pos hn 4)).mpr
    have h : n⁻¹/2*n^4 = n^3/2 := by field_simp [hn.ne']
    rw [h]
    linarith only [hm']
  exact he.trans (by
    simpa only [spatialProfileTolerance,Nat.cast_add,Nat.cast_one,n] using
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr hn.le) hl)
        (by norm_num : (0:ℝ)≤2)))

/-- The quantitative on-scale modulus suffices for the mesh step in
Proposition 15.4, with ten powers of the rank in the mesh size. -/
theorem eventually_spatialBridgeProfileEvent_of_onScale_mesh
    {A A' R : ℝ} (hA : 0 ≤ A) (hA' : A ≤ A') :
    ∀ᶠ m : ℕ in atTop, ∀ L ∈ onScaleEvent (m+1) A' 2 R, ∀ B : ℝ,
      let n := m+1
      let T := A*onScaleTime n
      let Z := extractBlock (-T) T n m L
      (∀ j : Fin (spatialProfileMeshSize n+1),
        spatialProfileRow Z (heatMeshTime (spatialProfileMeshSize n) j) ∈
          spatialProfileEvent m B (spatialProfileTolerance n/2)) →
      Z ∈ spatialBridgeProfileEvent m B (spatialProfileTolerance n) := by
  have hA₀ : 0 ≤ A' := hA.trans hA'
  filter_upwards [eventually_profileMesh_error_le (4*Real.sqrt (2*(2*A))+2*(1000*A'*2)*(2*A)+1)] with m hm
  intro L hL B n T Z hMesh
  have hn : 0 < n := Nat.succ_pos m
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hT : 0 ≤ T := mul_nonneg hA (onScaleTime_pos hn).le
  have hTime : onScaleTime n ≤ (n:ℝ) := by
    unfold onScaleTime
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/3:ℝ) ≤ 1)
  have hδ : 0 ≤ spatialProfileTolerance n/2 := by
    unfold spatialProfileTolerance
    exact div_nonneg
      (mul_nonneg (inv_nonneg.mpr hn'.le) (pow_nonneg (Real.log_nonneg hn₁) _)) (by norm_num)
  have hVar (s t : UnitTime) (h : |(s:ℝ)-t| ≤ ((spatialProfileMeshSize n:ℕ):ℝ)⁻¹)
      (i : Fin (m+1)) : |spatialProfileRow Z s i-spatialProfileRow Z t i| ≤ spatialProfileTolerance n/2 := by
    let d := |physicalTime (-T) T s-physicalTime (-T) T t|
    have hd : 0 ≤ d := abs_nonneg _
    have hd' : d ≤ (2*A)/(n:ℝ)^9 := by
      refine (physicalTime_sub_abs_le (neg_le_self hT) h).trans ?_
      simp only [spatialProfileMeshSize,Nat.cast_pow,sub_neg_eq_add]
      calc
        _ ≤ ((2*A)*(n:ℝ))*((n:ℝ)^10)⁻¹ :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [T]
            linarith only [mul_le_mul_of_nonneg_left hTime (show 0 ≤ 2*A by positivity)]) (by positivity)
        _ = _ := by field_simp [hn'.ne']
    let j := n+i.val
    have hi : n ≤ j+1 := by dsimp [j]; omega
    have hii : j+1 ≤ 2*n := by have := i.isLt; dsimp [j,n] at *; omega
    have hRank : j+1 ∈ Icc ⌈(n:ℝ)/2⌉₊ ⌊2*(n:ℝ)⌋₊ := by
      constructor
      · apply Nat.ceil_le.mpr
        have hh : (n:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast hi
        linarith only [hh,hn'.le]
      · apply (Nat.le_floor_iff (by positivity : 0 ≤ 2*(n:ℝ))).mpr
        exact_mod_cast hii
    have hReg := mem_iInter.mp hL.1 j
    rw [if_pos hRank] at hReg
    have hMem (u : UnitTime) : physicalTime (-T) T u ∈ onScaleInterval n A' := by
      have hd₀ : 0 ≤ T-(-T) := sub_nonneg.mpr (neg_le_self hT)
      have hu : physicalTime (-T) T u ∈ Icc (-T) T := by
        rw [physicalTime_apply]
        exact ⟨by linarith only [mul_nonneg hd₀ u.property.1],
          by linarith only [mul_le_mul_of_nonneg_left u.property.2 hd₀]⟩
      have hT' := mul_le_mul_of_nonneg_right hA' (onScaleTime_pos hn).le
      exact ⟨by linarith only [hu.1,hT'],by linarith only [hu.2,hT']⟩
    have hReg' : |L j (physicalTime (-T) T s)-L j (physicalTime (-T) T t)| ≤
        regularAllowance j (1000*A'*2) (2*n) d :=
      hReg.2 _ (hMem t) _ (hMem s)
    have hPower : ((m:ℝ)+1)^(-(2/3:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    change |((m:ℝ)+1)^(-(2/3:ℝ))*L j (physicalTime (-T) T s)-
      ((m:ℝ)+1)^(-(2/3:ℝ))*L j (physicalTime (-T) T t)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hPower).trans
      (hReg'.trans ((regularAllowance_le_of_mesh hn₁ (by positivity) (by positivity) hd hi hii hd').trans ?_))
    simpa only [n,Nat.cast_add,Nat.cast_one] using hm
  have hM : 0 < spatialProfileMeshSize n := pow_pos hn _
  have h := spatialBridgeProfileEvent_of_mesh (B := B) (e := spatialProfileTolerance n/2)
    (δ := spatialProfileTolerance n/2) (Z := Z) hM hδ hMesh hVar
  simpa only [add_halves] using h

end

end AggarwalHuang
