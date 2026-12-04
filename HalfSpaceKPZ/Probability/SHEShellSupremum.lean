module

public import HalfSpaceKPZ.Probability.SHEGaussianShellBound
public import HalfSpaceKPZ.Probability.GridSupremum
public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # Spatial decay on endpoint windows for the continuous SHE -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A bounded time window and an initial point in a bounded spatial window,
with the final point in a unit spatial shell. -/
@[expose] def SHEForwardShell (S : Set ℝ) (K : ℕ) (v : ℝ) (n : ℕ) :
    Set (SHEEndpointDomain S) :=
  {u | |u.val.1.1| ≤ K ∧ |u.val.1.2| ≤ K ∧ |u.val.2.2| ≤ K ∧
    1/(K:ℝ) ≤ u.val.2.2-u.val.1.2 ∧ |u.val.2.1-v*n| ≤ 1}

/-- Terminal heat-kernel increment estimates on the spatial endpoint
domain, at the exponent used for the continuous SHE versions. -/
@[expose] def SHEHasIncrementBounds (p : ℝ → ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ T : ℝ, ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
    (∀ y w, y ∈ S → w ∈ S → ∀ t,
      TerminalIncrementBound p T (M₁ * |w-y|^(1/8:ℝ)) (-(1/8:ℝ)/2) (y,t) (w,t)) ∧
    ∀ y, y ∈ S → ∀ t u, t ≤ u →
      TerminalIncrementBound p T (M₂ * (u-t)^(1/8:ℝ)) (-(1/8:ℝ)) (y,t) (y,u)

theorem sheHasIncrementBounds_full : SHEHasIncrementBounds fullChainKernel univ := by
  intro T
  exact ⟨2*Real.exp 1, (2:ℝ)^(1/8:ℝ)*6, by positivity, by positivity,
    fun y v _ _ t ↦ terminalIncrementBound_full_space (by norm_num) (by norm_num) T y v t,
    fun y _ _ _ h ↦ terminalIncrementBound_full_time (by norm_num) (by norm_num) T y h⟩

theorem sheHasIncrementBounds_dirichlet :
    SHEHasIncrementBounds (halfLineChainKernel dirichletHeatKernel) (Ici 0) := by
  intro T
  refine ⟨4*Real.exp 1, (2:ℝ)^(1/8:ℝ) * max 12 (2*(dirichletSHEKernelBound T).constant),
    by positivity, mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 12).trans (le_max_left ..)), ?_,?_⟩
  · intro y v hy hv t
    simpa only [Real.coe_toNNReal _ (show 0 ≤ y from hy), Real.coe_toNNReal _ (show 0 ≤ v from hv)] using
      terminalIncrementBound_dirichlet_space (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) T t y.toNNReal v.toNNReal
  · intro y hy t u h
    simpa only [Real.coe_toNNReal _ (show 0 ≤ y from hy)] using
      terminalIncrementBound_dirichlet_time (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) T y.toNNReal h

theorem sheHasIncrementBounds_robin (α : ℝ) :
    SHEHasIncrementBounds (halfLineChainKernel (robinHeatKernel α)) (Ici 0) := by
  intro T
  have hR := robinEndpointFactor_nonneg α T
  refine ⟨robinEndpointFactor α T * (2*Real.exp 1),
    (2:ℝ)^(1/8:ℝ) * max (robinEndpointFactor α T*6) (2*(robinSHEKernelBound α T).constant),
    by positivity, mul_nonneg (by positivity) ((mul_nonneg hR (by norm_num : (0:ℝ) ≤ 6)).trans (le_max_left ..)), ?_,?_⟩
  · intro y v hy hv t
    simpa only [Real.coe_toNNReal _ (show 0 ≤ y from hy), Real.coe_toNNReal _ (show 0 ≤ v from hv)] using
      terminalIncrementBound_robin_space (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) α T t y.toNNReal v.toNNReal
  · intro y hy t u h
    simpa only [Real.coe_toNNReal _ (show 0 ≤ y from hy)] using
      terminalIncrementBound_robin_time (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) α T y.toNNReal h

private theorem exists_uniformIncrementTail_sheForwardShell
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (hsym : ∀ d x y, p d x y = p d y x)
    (hBounds : SHEHasIncrementBounds p S) {K : ℕ} (hK : 1 ≤ K) (v : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, UniformIncrementTail whiteNoiseLaw
      (fun u : SHEForwardShell S K v n ↦ Z.kernel u.val) M 20 160 := by
  let T := 2*(K:ℝ)
  let ε := 1/(K:ℝ)
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk : 0 < (K:ℝ) := zero_lt_one.trans_le hK'
  have hε : 0 < ε := one_div_pos.mpr hk
  have hεT : ε ≤ T := ((div_le_one hk).mpr hK').trans (by dsimp only [T]; linarith only [hK'])
  obtain ⟨M₁,M₂,h₁,h₂,hSpace,hTime⟩ := hBounds T
  obtain ⟨B,hB,hJoint⟩ := exists_lp_sheChaosKernel_jointIncrement_le H hsym hε hεT
    (by norm_num : (0:ℝ) < 1/8) (by norm_num) h₁ h₂ S hSpace hTime 80 (by decide)
  refine ⟨B^160,pow_nonneg hB _,?_⟩
  intro n x y r hr
  let _ : Fact (1 ≤ ((2*80:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  have ht : max y.val.val.2.2 x.val.val.2.2 - min y.val.val.1.2 x.val.val.1.2 ≤ T := by
    have h₁ := max_le (abs_le.mp y.property.2.2.1).2 (abs_le.mp x.property.2.2.1).2
    have h₂ := le_min (abs_le.mp y.property.2.1).1 (abs_le.mp x.property.2.1).1
    dsimp only [T]
    linarith only [h₁,h₂]
  have hy : ε ≤ y.val.val.2.2-y.val.val.1.2 := y.property.2.2.2.1
  have hx : ε ≤ x.val.val.2.2-x.val.val.1.2 := x.property.2.2.2.1
  obtain ⟨F,hF,hN⟩ :=
    (hJoint y.val.val.1 y.val.val.2 x.val.val.1 x.val.val.2 y.val.property.2.2 x.val.property.2.2
      y.val.property.1 y.val.property.2.1 x.val.property.1 x.val.property.2.1 hy hx ht).of_ae_eq
      (Z.ae_eq x.val) (Z.ae_eq y.val)
  have hBd := measure_lt_dist_le_of_ae_eq_Lp (k := 160) (by decide) F hF hr
  refine hBd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn : ‖F‖ ^ 160 ≤ (B * dist x y ^ (1/8:ℝ)) ^ 160 := by
    apply pow_le_pow_left₀ (norm_nonneg F)
    simpa only [Subtype.dist_eq,dist_comm] using hN
  have he : (B * dist x y ^ (1/8:ℝ)) ^ (160:ℕ) = B^160 * dist x y ^ (20:ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast dist_nonneg]
    norm_num
  rw [show r^(160:ℝ) = r^(160:ℕ) from Real.rpow_natCast r 160]
  exact div_le_div_of_nonneg_right (hn.trans_eq he) (pow_nonneg hr.le _)

private def shellCoordinates (v : ℝ) (n : ℕ) (x : SpaceTime × SpaceTime) : SpaceTime × SpaceTime :=
  (x.1,(x.2.1-v*n,x.2.2))

private theorem isometry_shellCoordinates (v : ℝ) (n : ℕ) : Isometry (shellCoordinates v n) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [shellCoordinates,Prod.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right]

private theorem exists_grid_sheForwardShell {S : Set ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hS : 0 ∈ S) (v : ℝ) (n : ℕ) (hSn : v*n ∈ S) :
    ∃ (G : ∀ m, Fin ((2*K+1)^4*(2^4)^m) → SHEForwardShell S K v n)
      (P : ∀ m, SHEForwardShell S K v n → Fin ((2*K+1)^4*(2^4)^m)),
      ∀ m x, dist (G m (P m x)) x ≤ (1/2:ℝ)^m := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hε : 1/(K:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hk)).mpr hk
  let u : SHEEndpointDomain S := ⟨((0,0),(v*n,1)),hS,hSn,zero_lt_one⟩
  let _ : Nonempty (SHEForwardShell S K v n) := ⟨⟨u,by
    change |(0:ℝ)| ≤ K ∧ |(0:ℝ)| ≤ K ∧ |(1:ℝ)| ≤ K ∧ 1/(K:ℝ) ≤ 1-0 ∧ |v*n-v*n| ≤ 1
    simpa only [abs_zero, abs_one, sub_zero, sub_self] using
      (show (0:ℝ) ≤ K ∧ (0:ℝ) ≤ K ∧ 1 ≤ (K:ℝ) ∧ 1/(K:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 from
        ⟨by positivity,by positivity,hk,hε,zero_le_one⟩)⟩⟩
  let F (x : SHEForwardShell S K v n) := endpointCoordinates (shellCoordinates v n x.val.val)
  have hF : Isometry F := endpointCoordinates.isometry.comp
    ((isometry_shellCoordinates v n).comp (isometry_subtypeVal.comp isometry_subtypeVal))
  apply exists_geometricGrids_of_isometry F hF K
  intro x i
  let y := shellCoordinates v n x.val.val
  have hnorm : ‖F x‖ = ‖y‖ := by
    rw [← dist_zero_right, ← dist_zero_right]
    change dist (endpointCoordinates y) 0 = _
    rw [← endpointCoordinates_zero,endpointCoordinates.isometry.dist_eq]
    rfl
  have h := norm_le_pi_norm (F x) i
  rw [Real.norm_eq_abs,hnorm] at h
  apply h.trans
  exact max_le (max_le x.property.1 x.property.2.1)
    (max_le (x.property.2.2.2.2.trans hk) x.property.2.2.1)

private theorem exists_sheShell_normBound
    {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ d, GaussianKernelBound p d) {S : Set ℝ}
    {K : ℕ} (hK : 1 ≤ K) {v : ℝ} (hv : |v| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : SHEForwardShell S K v n),
      ‖sheChaosKernel (H (u.val.val.2.2-u.val.val.1.2)) u.val.property.2.2‖ ≤
        C*((1/2:ℝ)^10)^n := by
  let T := 2*(K:ℝ)
  let ε := 1/(K:ℝ)
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk : 0 < (K:ℝ) := zero_lt_one.trans_le hK'
  have hε : 0 < ε := one_div_pos.mpr hk
  have hεT : ε ≤ T := ((div_le_one hk).mpr hK').trans (by dsimp only [T]; linarith only [hK'])
  obtain ⟨A,hA,hBd⟩ := exists_norm_sheChaosKernel_le_exp_neg_displacement H hε hεT 10
  let C := A * Real.exp (10*((K:ℝ)+1))
  refine ⟨C,mul_nonneg hA (Real.exp_nonneg _),fun n u ↦ ?_⟩
  let x := u.val.val.1.1
  let y := u.val.val.2.1
  have hgap : u.val.val.2.2-u.val.val.1.2 ≤ T := by
    dsimp only [T]
    linarith only [(abs_le.mp u.property.2.1).1,(abs_le.mp u.property.2.2.1).2]
  have hDispl : (n:ℝ) ≤ |y-x| + ((K:ℝ)+1) := by
    have h₁ := abs_add_le (v*n-y) (y-x)
    rw [sub_add_sub_cancel] at h₁
    have h₂ := abs_add_le (v*n-x) x
    rw [sub_add_cancel, abs_mul, hv, one_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h₂
    have h₃ : |v*n-y| ≤ 1 := (abs_sub_comm _ _).trans_le u.property.2.2.2.2
    have h₄ : |x| ≤ (K:ℝ) := u.property.1
    linarith only [h₁,h₂,h₃,h₄]
  have hExp : Real.exp (-10*|y-x|) ≤ Real.exp (10*((K:ℝ)+1)) * ((1/2:ℝ)^10)^n := by
    have h := Real.exp_le_exp.mpr (show -10*|y-x| ≤ 10*((K:ℝ)+1) + (n:ℝ)*(-10) by
      linarith only [hDispl])
    rw [Real.exp_add,Real.exp_natCast_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) ?_ _) (Real.exp_nonneg _))
    rw [show (-10:ℝ) = (10:ℕ)*(-1:ℝ) by norm_num, Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (Real.exp_nonneg _)
    rw [Real.exp_neg]
    have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) h₂
  exact (hBd _ _ u.val.property.2.2 u.property.2.2.2.1 hgap).trans
    ((mul_le_mul_of_nonneg_left hExp hA).trans_eq (mul_assoc _ _ _).symm)

/-- The forward shells have a summable spatial envelope on one event,
uniform over both endpoint times and the initial position in the window. -/
theorem ContinuousSHEVersion.ae_eventually_sheForwardShell_norm_le
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (hsym : ∀ d x y, p d x y = p d y x)
    (hBounds : SHEHasIncrementBounds p S) {K : ℕ} (hK : 1 ≤ K) (hS : 0 ∈ S)
    {v : ℝ} (hv : |v| = 1) (hSn : ∀ n : ℕ, v*n ∈ S) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ᶠ n in atTop, ∀ u ∈ SHEForwardShell S K v n,
      ‖Z.kernel u ω‖ ≤ (1/2:ℝ)^n + ((1/2:ℝ)^(1/16:ℝ))^n/(1-(1/2:ℝ)^(1/16:ℝ)) := by
  choose grid pick hGrid using fun n ↦ exists_grid_sheForwardShell hK hS v n (hSn n)
  let L := (2*K+1)^4
  let X (n : ℕ) (u : SHEForwardShell S K v n) := Z.kernel u.val
  obtain ⟨B,hB,hTail⟩ := exists_uniformIncrementTail_sheForwardShell Z hsym hBounds hK v
  obtain ⟨C,hC,hVal⟩ := exists_sheShell_normBound (S := S) H hK hv
  let D := (L:ℝ)^2 * (1+16) * (B * 3^(20:ℝ))
  let A (m : ℕ) := (m+1:ℝ) * (D * (1/4:ℝ)^m)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hA₀ (m : ℕ) : 0 ≤ A m := by dsimp only [A]; positivity
  have hA : Summable A := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := 1/4) (by norm_num : ‖(1/4:ℝ)‖ < 1)
    have h₂ : Summable (fun m : ℕ ↦ (1/4:ℝ)^m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (h₁.add h₂).mul_left D |>.congr fun m ↦ ?_
    dsimp only [A]
    rw [pow_one]
    ring
  have hR : (↑(2^4:ℕ):ℝ)^2 * (1/2:ℝ)^((20:ℝ)-(1/16:ℝ)*160) = 1/4 := by norm_num
  have hNear (m : ℕ) (n : Fin (m+1)) :
      whiteNoiseLaw (geometricGridBadEvent (X n) (grid n) (1/2:ℝ) (1/16:ℝ) m) ≤
        ENNReal.ofReal (D*(1/4:ℝ)^m) := by
    have h := measure_geometricGridBadEvent_le (α := 1/16) hB (by norm_num) (hTail n) L (2^4) (grid n) m
    rw [hR] at h
    simpa only [D, X, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^4 = 16 by norm_num] using h
  have hInc : (∑' m, ∑' n : Fin (m+1),
      whiteNoiseLaw (geometricGridBadEvent (X n) (grid n) (1/2:ℝ) (1/16:ℝ) m)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hA₀ hA]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun m ↦ ?_)
    refine (tsum_le_tsum (hNear m)).trans_eq ?_
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  have hz (n : ℕ) (u : SHEForwardShell S K v n) :
      whiteNoiseLaw {ω | (1/2:ℝ)^n < ‖X n u ω‖} ≤ ENNReal.ofReal (C^2*((1/2:ℝ)^18)^n) := by
    let f := sheChaosKernel (H (u.val.val.2.2-u.val.val.1.2)) u.val.property.2.2
    have heq : ⇑f =ᵐ[whiteNoiseLaw] fun ω ↦ X n u ω - (0:ℝ) := by
      simpa only [sub_zero] using Z.ae_eq u.val
    have hb := measure_lt_dist_le_of_ae_eq_Lp (k := 2) (by decide) f heq
      (pow_pos (by norm_num : (0:ℝ) < 1/2) n)
    change whiteNoiseLaw {ω | (1/2:ℝ)^n < dist (X n u ω) 0} ≤ _ at hb
    simp only [dist_zero_right] at hb
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg f)
      (hVal n u) 2) (pow_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n) 2)
    refine h.trans_eq ?_
    rw [mul_pow, pow_right_comm ((1/2:ℝ)^10) n 2, pow_right_comm (1/2:ℝ) n 2,
      mul_div_assoc, ← div_pow]
    norm_num
  let W (n : ℕ) := (L:ℝ) * C^2 * ((1/2:ℝ)^14)^n
  have hW₀ (n : ℕ) : 0 ≤ W n := by dsimp only [W]; positivity
  have hW : Summable W := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hValAll : (∑' n, ∑' j : Fin (L*(2^4)^n),
      whiteNoiseLaw {ω | (1/2:ℝ)^n < ‖X n (grid n n j) ω‖}) ≠ ∞ := by
    refine ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hW₀ hW]; exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun n ↦ ?_)
    refine (tsum_le_tsum fun j ↦ hz n (grid n n j)).trans_eq ?_
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.cast_mul, show (↑((2^4:ℕ)^n):ℝ) = (16:ℝ)^n by push_cast; norm_num]
    rw [mul_mul_mul_comm _ _ (C^2) _, ← mul_pow]
    norm_num [W,L]
  have hCts : ∀ᵐ ω ∂whiteNoiseLaw, ∀ n, Continuous (fun u ↦ X n u ω) :=
    Z.ae_continuous_and_holder.mono fun _ h n ↦ h.1.comp continuous_subtypeVal
  have h := ae_eventually_forall_norm_le_of_grids X grid pick (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num : (0:ℝ) < 1/16) hGrid hCts (fun n ↦ (1/2:ℝ)^n) hValAll hInc
  exact h.mono fun ω hω ↦ hω.mono fun n hn u hu ↦ hn ⟨u,hu⟩

/-- The time window and initial spatial window used for uniform terminal
spatial estimates. -/
@[expose] def SHEForwardWindow {S : Set ℝ} (K : ℕ) (u : SHEEndpointDomain S) : Prop :=
  |u.val.1.1| ≤ K ∧ |u.val.1.2| ≤ K ∧ |u.val.2.2| ≤ K ∧ 1/(K:ℝ) ≤ u.val.2.2-u.val.1.2

private theorem isCompact_sheForwardWindow_inter {S : Set ℝ} (hS : IsClosed S)
    {K : ℕ} (hK : 1 ≤ K) (N : ℝ) :
    IsCompact {u : SHEEndpointDomain S | SHEForwardWindow K u ∧ |u.val.2.1| ≤ N} := by
  let A : Set (SpaceTime × SpaceTime) :=
    {u | u.1.1 ∈ S ∧ u.2.1 ∈ S ∧ |u.1.1| ≤ K ∧ |u.1.2| ≤ K ∧ |u.2.2| ≤ K ∧
      1/(K:ℝ) ≤ u.2.2-u.1.2 ∧ |u.2.1| ≤ N}
  have hA : IsClosed A := by
    change IsClosed ((fun u : SpaceTime × SpaceTime ↦ u.1.1) ⁻¹' S ∩
      ((fun u : SpaceTime × SpaceTime ↦ u.2.1) ⁻¹' S ∩
      ({u | |u.1.1| ≤ (K:ℝ)} ∩ ({u | |u.1.2| ≤ (K:ℝ)} ∩
      ({u | |u.2.2| ≤ (K:ℝ)} ∩ ({u | 1/(K:ℝ) ≤ u.2.2-u.1.2} ∩ {u | |u.2.1| ≤ N}))))))
    apply IsClosed.inter (hS.preimage continuous_fst.fst)
    apply IsClosed.inter (hS.preimage continuous_snd.fst)
    apply IsClosed.inter (isClosed_le (continuous_abs.comp continuous_fst.fst) continuous_const)
    apply IsClosed.inter (isClosed_le (continuous_abs.comp continuous_fst.snd) continuous_const)
    apply IsClosed.inter (isClosed_le (continuous_abs.comp continuous_snd.snd) continuous_const)
    exact (isClosed_le continuous_const (continuous_snd.snd.sub continuous_fst.snd)).inter
      (isClosed_le (continuous_abs.comp continuous_snd.fst) continuous_const)
  have hBd : A ⊆ Metric.closedBall 0 (max K N) := by
    intro u hu
    obtain ⟨_,_,h₁,h₂,h₃,_,h₄⟩ := hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact max_le (max_le (h₁.trans (le_max_left _ _)) (h₂.trans (le_max_left _ _)))
      (max_le (h₄.trans (le_max_right _ _)) (h₃.trans (le_max_left _ _)))
  have hSub : A ⊆ range (Subtype.val : SHEEndpointDomain S → SpaceTime × SpaceTime) := by
    intro u hu
    rw [Subtype.range_coe]
    have hk : 0 < (K:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hK)
    exact ⟨hu.1,hu.2.1,sub_pos.mp ((one_div_pos.mpr hk).trans_le hu.2.2.2.2.2.1)⟩
  have he : (Subtype.val : SHEEndpointDomain S → SpaceTime × SpaceTime) ⁻¹' A =
      {u | SHEForwardWindow K u ∧ |u.val.2.1| ≤ N} := by
    ext u
    change (u.val.1.1 ∈ S ∧ u.val.2.1 ∈ S ∧ _) ↔ _
    simp only [u.property.1,u.property.2.1,true_and,SHEForwardWindow,mem_ofPred_eq,and_assoc]
  rw [← he]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_closedBall _ _).of_isClosed_subset hA hBd) hSub

private theorem summable_sheShell_weightedEnvelope (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (fun n : ℕ ↦ (1+((n:ℝ)+1)^2)*q^n) := by
  have hq : ‖q‖ < 1 := by simpa only [Real.norm_of_nonneg hq₀] using hq₁
  have h₀ := (summable_geometric_of_lt_one hq₀ hq₁).mul_left (2:ℝ)
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (2:ℝ)
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hq
  refine ((h₀.add h₁).add h₂).congr fun n ↦ ?_
  simp only [pow_one]
  ring

/-- On every bounded time and initial-position window the continuous kernel
has a random integrable envelope as a function of the terminal position. -/
theorem ContinuousSHEVersion.ae_forwardWindow_bound
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (hsym : ∀ d x y, p d x y = p d y x)
    (hBounds : SHEHasIncrementBounds p S) (hClosed : IsClosed S) (hS : 0 ∈ S)
    (hSn : ∀ y ∈ S, ∀ n : ℕ, (if y < 0 then -1 else 1)*(n:ℝ) ∈ S)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SHEEndpointDomain S,
      SHEForwardWindow K u → ‖Z.kernel u ω‖ ≤ C*(1+u.val.2.1^2)⁻¹ := by
  let v (b : Bool) : ℝ := if b then -1 else 1
  have hE (b : Bool) (hv : ∀ n : ℕ, v b*n ∈ S) := Z.ae_eventually_sheForwardShell_norm_le
    hsym hBounds hK hS (v := v b) (by cases b <;> norm_num [v]) hv
  have hAll : ∀ᵐ ω ∂whiteNoiseLaw, ∀ b : Bool, (∀ n : ℕ, v b*n ∈ S) →
      ∀ᶠ n in atTop, ∀ u ∈ SHEForwardShell S K (v b) n,
        ‖Z.kernel u ω‖ ≤ (1/2:ℝ)^n + ((1/2:ℝ)^(1/16:ℝ))^n/(1-(1/2:ℝ)^(1/16:ℝ)) := by
    apply ae_all_iff.mpr
    intro b
    by_cases hv : ∀ n : ℕ, v b*n ∈ S
    · exact (hE b hv).mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ (hv h).elim
  filter_upwards [hAll,Z.ae_continuous_and_holder] with ω hω hCont
  let B (b : Bool) (n : ℕ) : Prop := ∀ u ∈ SHEForwardShell S K (v b) n,
    ‖Z.kernel u ω‖ ≤ (1/2:ℝ)^n + ((1/2:ℝ)^(1/16:ℝ))^n/(1-(1/2:ℝ)^(1/16:ℝ))
  have hN (b : Bool) : ∃ N : ℕ, ∀ n ≥ N, (∀ m : ℕ, v b*m ∈ S) → B b n := by
    by_cases hv : ∀ m : ℕ, v b*m ∈ S
    · obtain ⟨N,hN⟩ := eventually_atTop.mp (hω b hv)
      exact ⟨N,fun n hn _ ↦ hN n hn⟩
    · exact ⟨0,fun _ _ h ↦ (hv h).elim⟩
  choose N hN' using hN
  let M := max (N true) (N false)
  obtain ⟨R,hR⟩ := (isCompact_sheForwardWindow_inter hClosed hK ((M:ℝ)+1)).exists_bound_of_continuousOn
    hCont.1.continuousOn
  let q := (1/2:ℝ)^(1/16:ℝ)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hq₂ : (1/2:ℝ) ≤ q := by
    rw [← Real.rpow_one (1/2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  let A := 1+(1-q)⁻¹
  let E (n : ℕ) := (1+((n:ℝ)+1)^2)*q^n
  let C := max 0 R * (1+((M:ℝ)+1)^2) + A * ∑' n, E n
  have hA : 0 ≤ A := add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr hq₁.le))
  have hE₀ (n : ℕ) : 0 ≤ E n := mul_nonneg (by positivity) (pow_nonneg hq₀ _)
  have hSum : Summable E := summable_sheShell_weightedEnvelope q hq₀ hq₁
  refine ⟨C,add_nonneg (mul_nonneg (le_max_left _ _) (by positivity))
    (mul_nonneg hA (tsum_nonneg hE₀)),fun u hu ↦ ?_⟩
  let y := u.val.2.1
  have hy : 0 < 1+y^2 := by positivity
  rw [← div_eq_mul_inv,le_div_iff₀ hy]
  by_cases hsmall : |y| ≤ (M:ℝ)+1
  · have hBound := hR u ⟨hu,hsmall⟩
    have hSq : y^2 ≤ ((M:ℝ)+1)^2 :=
      (sq_abs y) ▸ pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    exact (mul_le_mul (hBound.trans (le_max_right _ _)) (add_le_add (le_rfl : (1:ℝ) ≤ 1) hSq)
      hy.le (le_max_left _ _)).trans (le_add_of_nonneg_right (mul_nonneg hA (tsum_nonneg hE₀)))
  · let n := ⌊|y|⌋₊
    let b := decide (y < 0)
    have h1 : (n:ℝ) ≤ |y| := Nat.floor_le (abs_nonneg _)
    have h2 : |y| < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hn : M ≤ n := by
      have hr : (M:ℝ) ≤ n := by linarith only [lt_of_not_ge hsmall,h2]
      exact_mod_cast hr
    have hNb : N b ≤ M := by cases b <;> simp only [M,le_max_left,le_max_right]
    have hsign : v b = (if y < 0 then -1 else 1) := by by_cases h : y < 0 <;> simp [v,b,h]
    have hb (m : ℕ) : v b*m ∈ S := hsign.symm ▸ hSn y u.property.2.1 m
    have hs : |y-v b*n| ≤ 1 := by
      by_cases h : y < 0
      · simp only [v,b,h,decide_true,ite_true,neg_one_mul,sub_neg_eq_add,abs_of_neg h] at h1 h2 ⊢
        exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
      · have h' := le_of_not_gt h
        simp only [abs_of_nonneg h'] at h1 h2
        rw [show v b = 1 by simp [v,b,h], one_mul]
        exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
    have hShell := hN' b n (hNb.trans hn) hb u ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hs⟩
    have hnq : (1/2:ℝ)^n ≤ q^n := pow_le_pow_left₀ (by norm_num) hq₂ _
    have hb' : ‖Z.kernel u ω‖ ≤ A*q^n := by
      refine hShell.trans ((add_le_add hnq le_rfl).trans_eq ?_)
      dsimp only [A,q]
      rw [add_mul,one_mul,div_eq_mul_inv]
      ring
    have hSq : y^2 ≤ ((n:ℝ)+1)^2 := (sq_abs y) ▸ pow_le_pow_left₀ (abs_nonneg _) h2.le 2
    refine (mul_le_mul hb' (add_le_add (le_rfl : (1:ℝ) ≤ 1) hSq)
      hy.le (mul_nonneg hA (pow_nonneg hq₀ _))).trans ?_
    have hTS := hSum.le_tsum n (fun i _ ↦ hE₀ i)
    calc
      _ = A * E n := by dsimp only [E]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hTS hA).trans
        (le_add_of_nonneg_left (mul_nonneg (le_max_left _ _) (by positivity)))

/-- The time window and terminal spatial window for bounds on the initial
position. -/
@[expose] def SHEBackwardWindow {S : Set ℝ} (K : ℕ) (u : SHEEndpointDomain S) : Prop :=
  |u.val.2.1| ≤ K ∧ |u.val.1.2| ≤ K ∧ |u.val.2.2| ≤ K ∧ 1/(K:ℝ) ≤ u.val.2.2-u.val.1.2

/-- Time reversal supplies the same random integrable envelope at the
initial endpoint when the terminal endpoint stays in a bounded window. -/
theorem ContinuousSHEVersion.ae_backwardWindow_bound
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (hsym : ∀ d x y, p d x y = p d y x)
    (hBounds : SHEHasIncrementBounds p S) (hClosed : IsClosed S) (hS : 0 ∈ S)
    (hSn : ∀ y ∈ S, ∀ n : ℕ, (if y < 0 then -1 else 1)*(n:ℝ) ∈ S)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SHEEndpointDomain S,
      SHEBackwardWindow K u → ‖Z.kernel u ω‖ ≤ C*(1+u.val.1.1^2)⁻¹ := by
  have hη := measurePreserving_reindexWhiteNoise measurePreserving_reflectTime
  filter_upwards [hη.quasiMeasurePreserving.ae (Z.ae_forwardWindow_bound hsym hBounds hClosed hS hSn hK),
    Z.ae_reverseTime hsym] with ω hω hrev
  obtain ⟨C,hC,h⟩ := hω
  refine ⟨C,hC,fun u hu ↦ ?_⟩
  have hu' : SHEForwardWindow K (reverseSHEEndpointTime u) := by
    change |u.val.2.1| ≤ K ∧ |-u.val.2.2| ≤ K ∧ |-u.val.1.2| ≤ K ∧
      1/(K:ℝ) ≤ -u.val.1.2 - -u.val.2.2
    rw [abs_neg,abs_neg,neg_sub_neg]
    exact ⟨hu.1,hu.2.2.1,hu.2.1,hu.2.2.2⟩
  have hc := h (reverseSHEEndpointTime u) hu'
  rwa [hrev u] at hc

end HalfSpaceKPZ
