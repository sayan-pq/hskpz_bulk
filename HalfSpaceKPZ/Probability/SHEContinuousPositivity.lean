module

public import HalfSpaceKPZ.Probability.SHEBridgePositivity
public import HalfSpaceKPZ.Probability.SHEContinuousVersions
public import HalfSpaceKPZ.Probability.SHEParameterLimit
import HalfSpaceKPZ.Probability.SHEMildIntegrand
import Mathlib.Tactic.Positivity

/-! # Positivity of the continuous coupled SHE versions -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

private theorem chaosEnvelope_le_of_time_le (C : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (n : ℕ) :
    chaosEnvelope C s n ≤ chaosEnvelope C t n := by
  rw [chaosEnvelope_eq_mul_rpow C hs, chaosEnvelope_eq_mul_rpow C (hs.trans_le hst)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst (by positivity)) (chaosEnvelope_nonneg _ _ _)

/-- On any bounded set of positive time gaps and deterministic kernel
values bounded away from zero, the inverse moments are uniform in the
endpoints. -/
theorem exists_uniform_inversePowerMoment_sheChaosKernel_family {ι : Type*}
    {p : ι → ℝ → ℝ → ℝ → ℝ} (H : ∀ i T, GaussianKernelBound (p i) T)
    (hp : ∀ i, HasHeatSemigroup (p i)) {ε T c : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    (hc : 0 < c) (C₀ : ℝ) (hC₀ : ∀ i, (H i T).constant = C₀) (q : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i (a b : SpaceTime) (hab : a.2 < b.2),
      ε ≤ b.2-a.2 → b.2-a.2 ≤ T → c ≤ p i (b.2-a.2) a.1 b.1 →
      inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(sheChaosKernel (H i (b.2-a.2)) hab)) ≤ C := by
  let M := (√(2*Real.pi*ε))⁻¹
  let U (n : ℕ) := M * chaosEnvelope C₀ T n
  let A := c⁻¹ * ∑' n, U n
  let B := c⁻¹ * ∑' n, (√(2:ℝ))^n * U n
  let C := (ENNReal.ofReal c)⁻¹ ^ q * wickInverseMomentBound (A^2+1) (B^2+1) q
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hU₀ (n : ℕ) : 0 ≤ U n := mul_nonneg hM (chaosEnvelope_nonneg _ _ _)
  have hT := hε.trans_le hεT
  have hsum (d : ℝ) (hd : 0 ≤ d) : Summable (fun n ↦ d^n * U n) := by
    refine ((summable_pow_mul_chaosEnvelope hT C₀ hd).mul_left M).congr fun n ↦ ?_
    exact mul_left_comm _ _ _
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hc.le) (tsum_nonneg hU₀)
  have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hc.le)
    (tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) n) (hU₀ n))
  refine ⟨C,ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by positivity)))
    ENNReal.ofReal_ne_top,?_⟩
  intro i a b hab h₁ h₂ h₃
  let h := (H i T).of_le h₂
  have hz : 0 < p i (b.2-a.2) a.1 b.1 := hc.trans_le h₃
  have hDom (n : ℕ) : ‖sheChaosTerm (H i (b.2-a.2)) hab n‖ ≤ U n := by
    rw [sheChaosTerm, kernelChainTest_congr_bound (h' := h) hab]
    change ‖sheChaosTerm h hab n‖ ≤ _
    refine (norm_sheChaosTerm_le h hab n).trans ?_
    have hH := heatKernel_le_inv_sqrt_of_time_ge hε
      (show ε ≤ ((b.2-a.2).toNNReal:ℝ) by rwa [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]) (b.1-a.1)
    have hC := chaosEnvelope_le_of_time_le C₀ (sub_pos.mpr hab) h₂ n
    change chaosEnvelope (H i T).constant (b.2-a.2) n * _ ≤ _
    rw [hC₀ i]
    exact (mul_le_mul hC hH (heatKernel_nonneg _ _) (chaosEnvelope_nonneg _ _ _)).trans_eq (mul_comm _ _)
  have hBd (d : ℝ) (hd : 0 ≤ d) :
      (∑' n, d^n * ‖sheChaosTerm (H i (b.2-a.2)) hab n‖) ≤
        p i (b.2-a.2) a.1 b.1 * (c⁻¹ * ∑' n, d^n * U n) := by
    have hh := (summable_pow_mul_norm_sheChaosTerm (H i _) hab hd).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hDom n) (pow_nonneg hd _)) (hsum d hd)
    have hn : 0 ≤ ∑' n, d^n * U n := tsum_nonneg (fun n ↦ mul_nonneg (pow_nonneg hd n) (hU₀ n))
    refine hh.trans ?_
    have hκ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg (inv_nonneg.mpr hc.le) hn)
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hκ
  have hI (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) : Integrable (fun w ↦ p i s x w * p i t w y) :=
    (integral_heatChain_two_factors (H i) (hp i) s t x y hs ht).1
  have ha : (∑' n, ‖sheChaosTerm (H i (b.2-a.2)) hab n‖) ≤ p i (b.2-a.2) a.1 b.1 * A := by
    simpa only [A, one_pow, one_mul] using hBd 1 zero_le_one
  have hb := hBd √(2:ℝ) (Real.sqrt_nonneg _)
  refine (inversePowerMoment_sheChaosKernel_le (H i) (hp i) hI hab hz hA hB ha hb q).trans ?_
  exact mul_le_mul' (pow_le_pow_left' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h₃)) q) le_rfl

/-- Inverse moments are bounded uniformly on each deterministic endpoint patch. -/
theorem exists_uniform_inversePowerMoment_sheChaosKernel {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    {ε T c : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (hc : 0 < c) (q : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (a b : SpaceTime) (hab : a.2 < b.2),
      ε ≤ b.2-a.2 → b.2-a.2 ≤ T → c ≤ p (b.2-a.2) a.1 b.1 →
      inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(sheChaosKernel (H (b.2-a.2)) hab)) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_uniform_inversePowerMoment_sheChaosKernel_family
    (fun (_ : Unit) ↦ H) (fun _ ↦ hp) hε hεT hc (H T).constant (fun _ ↦ rfl) q
  exact ⟨C,hC,h ()⟩

private theorem measure_le_of_inversePowerMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    μ {ω | X ω ≤ r} ≤ inversePowerMoment μ (q:ℝ) X * (ENNReal.ofReal r)^q := by
  let F (ω : Ω) := (ENNReal.ofReal (X ω))⁻¹ ^ q
  let R := (ENNReal.ofReal r)^q
  have hF : AEMeasurable F μ := (hX.ennreal_ofReal.inv).pow_const _
  have hR : R ≠ 0 := by dsimp only [R]; positivity
  have hR' : R ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hE : μ {ω | X ω ≤ r} ≤ μ {ω | R⁻¹ ≤ F ω} := by
    apply measure_mono
    intro ω hω
    change R⁻¹ ≤ F ω
    rw [show R⁻¹ = (ENNReal.ofReal r)⁻¹ ^ q from ENNReal.inv_pow]
    exact pow_le_pow_left' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hω)) _
  refine hE.trans ((meas_ge_le_lintegral_div hF (ENNReal.inv_ne_zero.mpr hR')
    (ENNReal.inv_ne_top.mpr hR)).trans_eq ?_)
  simp only [inversePowerMoment, ENNReal.rpow_natCast, div_eq_mul_inv, inv_inv, F, R]

/-- A single event gives strict positivity at every endpoint with strictly
positive deterministic transition density. The argument also applies when
the endpoint space includes a boundary face. -/
theorem ContinuousSHEVersion.ae_pos_of_pos_heatKernel
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (hp : HasHeatSemigroup p) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHEEndpointDomain S,
      0 < p (u.val.2.2-u.val.1.2) u.val.1.1 u.val.2.1 → 0 < Z.kernel u ω := by
  classical
  let X := Z.kernel
  let k (n : ℕ) := n+1
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let d (u : SHEEndpointDomain S) := u.val.2.2-u.val.1.2
  let z (u : SHEEndpointDomain S) := p (d u) u.val.1.1 u.val.2.1
  let K (n : ℕ) := {u : SHEEndpointDomain S | u ∈ SHEEndpointNeighborhood S n ∧ ε n ≤ z u}
  have hK (n : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ u ∈ K n, 0 < X u ω := by
    by_cases hne : Nonempty (K n)
    swap
    · exact ae_of_all _ fun _ u hu ↦ (hne ⟨u,hu⟩).elim
    let _ : Nonempty (K n) := hne
    let ψ (u : K n) := endpointCoordinates u.val.val
    have hψ : Isometry ψ := endpointCoordinates.isometry.comp
      (isometry_subtypeVal.comp isometry_subtypeVal)
    have hnorm (u : K n) : ‖u.val.val‖ ≤ (k n : ℝ) := by
      simpa only [k,Nat.cast_add,Nat.cast_one] using u.property.1.1.le
    obtain ⟨grid,pick,hGrid⟩ := exists_geometricGrids_of_isometry ψ hψ (k n) fun u i ↦ by
      have h := norm_le_pi_norm (ψ u) i
      have he : ‖ψ u‖ = ‖u.val.val‖ := by
        rw [← dist_zero_right, ← dist_zero_right]
        change dist (endpointCoordinates u.val.val) 0 = _
        rw [← endpointCoordinates_zero, endpointCoordinates.isometry.dist_eq]
        rfl
      rw [Real.norm_eq_abs,he] at h
      exact h.trans (hnorm u)
    let r (m : ℕ) := (1/2:ℝ)^m
    let b (m : ℕ) := ((1/2:ℝ)^(1/32:ℝ))^m
    have hb (m : ℕ) : 0 < b m :=
      pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    have hr (m : ℕ) : r m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hRatio : Tendsto (fun m ↦ r m ^ (1/16:ℝ) / b m) atTop (𝓝 0) := by
      have he (m : ℕ) : r m ^ (1/16:ℝ) / b m = ((1/2:ℝ)^(1/32:ℝ))^m := by
        dsimp only [r,b]
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2), mul_comm (m:ℝ),
          Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2), ← div_pow,
          ← Real.rpow_sub (by norm_num : (0:ℝ) < 1/2)]
        norm_num
      simp_rw [he]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
    let T := 2*(k n:ℝ)
    have hε : 0 < ε n := by dsimp only [ε]; positivity
    have hεT : ε n ≤ T := by
      have hn : 1 ≤ (k n:ℝ) := by simp [k]
      have h : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      exact h.trans (by dsimp only [T]; linarith only [hn])
    obtain ⟨C,hC,hMoment⟩ := exists_uniform_inversePowerMoment_sheChaosKernel H hp hε hεT hε 160
    have hMom (u : K n) : inversePowerMoment whiteNoiseLaw 160 (X u.val) ≤ C := by
      have ht (w : SpaceTime) : |w.2| ≤ ‖w‖ := norm_snd_le w
      have h₁ := (ht u.val.val.1).trans ((norm_fst_le u.val.val).trans (hnorm u))
      have h₂ := (ht u.val.val.2).trans ((norm_snd_le u.val.val).trans (hnorm u))
      have hup : d u.val ≤ T := by
        dsimp only [d,T]
        linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
      have hlow : ε n ≤ d u.val := u.property.1.2.le
      have h := hMoment u.val.val.1 u.val.val.2 u.val.property.2.2 hlow hup u.property.2
      have hEq := (Z.ae_eq u.val).symm.mono fun _ he ↦
        congrArg (fun q : ℝ ↦ (ENNReal.ofReal q)⁻¹ ^ (160:ℝ)) he
      unfold inversePowerMoment at h ⊢
      rw [lintegral_congr_ae hEq]
      exact h
    let N (m : ℕ) := (2*k n+1)^4 * (2^4)^m
    have hTail (m : ℕ) (j : Fin (N m)) :
        whiteNoiseLaw {ω | X ((grid m j).val) ω ≤ b m} ≤ C * (ENNReal.ofReal (b m))^160 := by
      have hX : AEMeasurable (X (grid m j).val) whiteNoiseLaw :=
        (Lp.stronglyMeasurable _).measurable.aemeasurable.congr (Z.ae_eq _)
      exact (measure_le_of_inversePowerMoment hX 160 (hb m)).trans
        (mul_le_mul' (hMom _) le_rfl)
    have hPow (m : ℕ) : (b m)^160 = ((1/2:ℝ)^5)^m := by
      dsimp only [b]
      rw [← pow_mul, Nat.mul_comm m 160, pow_mul,
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num
    let Q (m : ℕ) : ℝ := C.toReal * ((2*k n+1)^4 : ℕ) * ((1/2:ℝ)^m)
    have hQ₀ (m : ℕ) : 0 ≤ Q m := by dsimp only [Q]; positivity
    have hQ : Summable Q := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hA (m : ℕ) :
        (∑' j : Fin (N m), whiteNoiseLaw {ω | X ((grid m j).val) ω ≤ b m}) ≤ ENNReal.ofReal (Q m) := by
      refine (_root_.tsum_le_tsum (hTail m)).trans_eq ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_pow (hb m).le,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity), hPow]
      congr 1
      dsimp only [Q,N]
      push_cast
      norm_num
      have hEq : (16:ℝ)^m * ((1/2:ℝ)^5)^m = (1/2:ℝ)^m := by rw [← mul_pow]; norm_num
      rw [← hEq]
      ring
    have hBad : (∑' m, ∑' j : Fin (N m), whiteNoiseLaw {ω | X (grid m j).val ω ≤ b m}) ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hQ₀ hQ]; exact ENNReal.ofReal_ne_top)
        (_root_.tsum_le_tsum hA)
    exact ae_forall_pos_of_holder_of_grids (X := X) (K n) (fun m j ↦ (grid m j).val)
      r b (1/16:ℝ) (by norm_num) hb hr (fun m j ↦ (grid m j).property)
      (fun m u hu ↦ ⟨pick m ⟨u,hu⟩,hGrid m ⟨u,hu⟩⟩)
      (Z.ae_continuous_and_holder.mono fun ω h ↦ by
        obtain ⟨A,hA,hH⟩ := h.2 n
        exact ⟨A,hA,fun u hu v hv huv ↦ by rw [← Real.dist_eq]; exact hH u v hu.1 hv.1 huv⟩)
      hRatio hBad
  filter_upwards [ae_all_iff.mpr hK] with ω hω
  intro x hx
  obtain ⟨n,hn⟩ := exists_mem_sheEndpointNeighborhood x
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hx
  let N := max n m
  have hle (a b : ℕ) (hab : a ≤ b) : ε b ≤ ε a := one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  have hxN : x ∈ K N := ⟨⟨hn.1.trans_le (by exact_mod_cast Nat.succ_le_succ (le_max_left n m)),
    (hle n N (le_max_left _ _)).trans_lt hn.2⟩, (hle m N (le_max_right _ _)).trans hm.le⟩
  exact hω N x hxN

/-- The continuous full-line kernel is strictly positive at every pair of
directed endpoints on one event. -/
theorem ContinuousSHEVersion.ae_pos_full
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u, 0 < Z.kernel u ω := by
  filter_upwards [Z.ae_pos_of_pos_heatKernel hasHeatSemigroup_fullChainKernel] with ω hω
  intro u
  exact hω u (heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr u.property.2.2)).ne' _)

/-- The continuous Robin kernel is strictly positive also at the wall. -/
theorem ContinuousSHEVersion.ae_pos_robin (α : ℝ)
    (Z : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u, 0 < Z.kernel u ω := by
  filter_upwards [Z.ae_pos_of_pos_heatKernel (hasHeatSemigroup_robinChainKernel α)] with ω hω
  intro u
  have ht := (Real.toNNReal_pos.mpr (sub_pos.mpr u.property.2.2)).ne'
  exact hω u (by
    rw [halfLineChainKernel, ite_eq_left ⟨u.property.1,u.property.2.1⟩]
    exact robinHeatKernel_pos ht α _ _)

/-- The continuous Dirichlet kernel is strictly positive at every
interior endpoint pair on one event. -/
theorem ContinuousSHEVersion.ae_pos_dirichlet
    (Z : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHEEndpointDomain (Ici 0),
      0 < u.val.1.1 → 0 < u.val.2.1 → 0 < Z.kernel u ω := by
  filter_upwards [Z.ae_pos_of_pos_heatKernel hasHeatSemigroup_dirichletChainKernel] with ω hω
  intro u hx hy
  have ht := (Real.toNNReal_pos.mpr (sub_pos.mpr u.property.2.2)).ne'
  exact hω u (by
    rw [halfLineChainKernel, ite_eq_left ⟨u.property.1,u.property.2.1⟩]
    exact dirichletHeatKernel_pos ht (Real.toNNReal_pos.mpr hx) (Real.toNNReal_pos.mpr hy))

/-- A lower bound on the deterministic killed kernel and a compact
positive time window give an inverse-moment bound uniform over all Robin
parameters at least one half and over the killed limit. -/
theorem exists_uniform_inversePowerMoment_robin_and_dirichlet
    {ε T c : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (hc : 0 < c) (q : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (s t : ℝ) (x y : ℝ≥0) (hst : s < t),
      ε ≤ t-s → t-s ≤ T → c ≤ dirichletHeatKernel (t-s).toNNReal x y →
      (∀ α ≥ 1/2, inversePowerMoment whiteNoiseLaw (q:ℝ) ⇑(robinSHEKernel α s t x y hst) ≤ C) ∧
      inversePowerMoment whiteNoiseLaw (q:ℝ) ⇑(dirichletSHEKernel s t x y hst) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_uniform_inversePowerMoment_sheChaosKernel_family
    (fun α : Ici (1/2:ℝ) ↦ robinSHEKernelUniformBound α.val)
    (fun α ↦ hasHeatSemigroup_robinChainKernel α.val) hε hεT hc 2
    (fun α ↦ robinSHEKernelUniformBound_constant α.property T) q
  refine ⟨C,hC,fun s t x y hst h₁ h₂ h₃ ↦ ?_⟩
  have hB (α : ℝ) (hα : 1/2 ≤ α) :
      inversePowerMoment whiteNoiseLaw (q:ℝ) ⇑(robinSHEKernel α s t x y hst) ≤ C := by
    have hR : c ≤ halfLineChainKernel (robinHeatKernel α) (t-s) x y := by
      rw [halfLineChainKernel, ite_eq_left ⟨x.coe_nonneg,y.coe_nonneg⟩]
      simpa only [Real.toNNReal_coe] using h₃.trans (dirichletHeatKernel_lt_robinHeatKernel
        (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne' α x y).le
    have hw := h ⟨α,hα⟩ ((x:ℝ),s) ((y:ℝ),t) hst h₁ h₂ hR
    rw [robinSHEKernel, sheChaosKernel_congr_bound (h' := robinSHEKernelUniformBound α (t-s)) hst]
    exact hw
  exact ⟨hB,inversePowerMoment_dirichletSHEKernel_le s t x y hst (q:ℝ) hB⟩

end HalfSpaceKPZ
