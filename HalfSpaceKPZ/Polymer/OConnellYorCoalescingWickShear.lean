module

public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeWick
public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeShear
public import HalfSpaceKPZ.Probability.WienerSymmetry
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Shear transport of the canonical coalescing Gaussian Wick field -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The shear keeps time fixed and adds a linear drift to space. -/
@[expose] def oyCoalescingSpaceShear (v : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1+v*z.2,z.2)

theorem measurePreserving_oyCoalescingSpaceShear (v : ℝ) :
    MeasurePreserving (oyCoalescingSpaceShear v) volume volume :=
  measurePreserving_spaceShear (measurable_const.mul measurable_id)

theorem oyCoalescingSpaceShear_time (v : ℝ) (z : ℝ × ℝ) :
    (oyCoalescingSpaceShear v z).2 = z.2+0 := by simp [oyCoalescingSpaceShear]

/-- All ordered tests of the canonical Gaussian Wick field, including the
deterministic term. -/
@[expose] def oyGaussianCoalescingAllWienerTests (m : ℕ) (t x : ℝ) (ht : 0 < t) :
    ∀ n, OrderedWienerTests n
  | 0 => orderedWickTest 0 0
  | r+1 => oyGaussianCoalescingWienerTest m r t x ht

/-- A geometric bound for the canonical coefficients follows from the
uniform overlap bound on the original coalescing partitions. -/
theorem exists_oyGaussianCoalescingAllWienerTests_norm_le (m : ℕ) {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ K : ℝ, ∀ n, ‖oyGaussianCoalescingAllWienerTests m t x ht n‖ ≤ K*(1/2:ℝ)^n := by
  have hBox := eventually_oyPoissonTerminalBox_le_sq m hk
  obtain ⟨K,hK⟩ := exists_eventually_oyRescaledNonintersectingWick_coeff_norm_le
    (m := m+1) (Nat.succ_pos m) ht hk hx (L := fun N ↦ N^2) (by simpa only [Nat.add_sub_cancel] using hBox)
  refine ⟨K,?_⟩
  intro n
  have hN (n : ℕ) : Tendsto (fun N ↦ orderedWienerCoefficient n (oyCoalescingWickPartition m N (k N) t))
      atTop (𝓝 (oyGaussianCoalescingAllWienerTests m t x ht n)) := by
    cases n with
    | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hBox,eventually_gt_atTop (0:ℕ)] with N hBox hN
      exact (orderedWienerCoefficient_zero_oyCoalescingWickPartition m N (k N) ht hN hBox).symm
    | succ n => exact tendsto_oyCoalescingOrderTest m n ht hk hx
  exact le_of_tendsto (hN n).norm (hK.mono (fun N h ↦ h n))

/-- The canonical stochastic series is absolutely summable in `L²`. -/
theorem summable_norm_oyGaussianCoalescingWickTerms (m : ℕ) {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    Summable (fun n ↦ ‖orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t x ht n)‖) := by
  obtain ⟨K,hK⟩ := exists_oyGaussianCoalescingAllWienerTests_norm_le m ht hk hx
  have hGeom := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left K
  refine hGeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [(orderedWienerIntegral n).norm_map]
  exact hK n

private theorem oyCoalescingTimeSupport_shear_mem {n : ℕ} (t v : ℝ) (z : Fin n → ℝ × ℝ) :
    reindexOrderedPoints (oyCoalescingSpaceShear v) n z ∈ oyCoalescingTimeSupport n t ↔
      z ∈ oyCoalescingTimeSupport n t := by
  unfold oyCoalescingTimeSupport orderedSimplex
  simp only [Set.mem_inter_iff,mem_ofPred_eq,Set.mem_iInter,
    reindexOrderedPoints,oyCoalescingSpaceShear]

/-- Spatial shear covariance of the occupation marginals transports every
canonical Wiener test, including order zero. -/
theorem reindex_oyGaussianCoalescingAllWienerTests_of_marginal_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t) (v x : ℝ)
    (hOcc : ∀ (r : ℕ) (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 → q (Fin.last r) < t →
      ∀ z : Fin (r+1) → ℝ, oyGaussianBridgeStripOccupation m q t (x+v*t) z =
        oyGaussianBridgeStripOccupation m q t x (fun j ↦ z j+v*q j)) (n : ℕ) :
    reindexOrderedWienerTests (measurePreserving_oyCoalescingSpaceShear v)
      (oyCoalescingSpaceShear_time v) n (oyGaussianCoalescingAllWienerTests m t x ht n) =
      oyGaussianCoalescingAllWienerTests m t (x+v*t) ht n := by
  let he := measurePreserving_oyCoalescingSpaceShear v
  let ht' := oyCoalescingSpaceShear_time v
  apply Subtype.ext
  apply Lp.ext
  cases n with
  | zero =>
    refine (coeFn_reindexOrderedWienerTests he ht' (orderedWickTest 0 0)).mono fun z hz ↦ ?_
    have heq : reindexOrderedPoints (oyCoalescingSpaceShear v) 0 z = z := funext fun i ↦ Fin.elim0 i
    exact hz.trans (congrArg (⇑(orderedWickTest 0 0).val) heq)
  | succ r =>
    have hAt := ae_oyGaussianCoalescingWienerTest m r t x ht
    have hGoal := ae_oyGaussianCoalescingWienerTest m r t (x+v*t) ht
    let e := reindexOrderedPoints (oyCoalescingSpaceShear v) (r+1)
    have he' := measurePreserving_reindexOrderedPoints he (r+1)
    filter_upwards [coeFn_reindexOrderedWienerTests he ht' (oyGaussianCoalescingWienerTest m r t x ht),
      he'.quasiMeasurePreserving.ae_eq_comp hAt,hGoal] with z hz hX hY
    change (⇑(reindexOrderedWienerTests he ht' (r+1)
      (oyGaussianCoalescingWienerTest m r t x ht)).val) z =
      (oyGaussianCoalescingWienerTest m r t (x+v*t) ht).val z
    rw [hz,hX,hY]
    simp only [Function.comp_apply]
    unfold oyGaussianCoalescingOrderCoefficient
    by_cases h : z ∈ oyCoalescingTimeSupport (r+1) t
    · rw [indicator_of_mem h,indicator_of_mem ((oyCoalescingTimeSupport_shear_mem t v z).mpr h)]
      have hI (j : Fin (r+1)) : (z j).2 ∈ Ioo 0 t := Set.mem_iInter.mp h.2 j
      exact (hOcc r (fun j ↦ (z j).2) h.1 (hI 0).1 (hI (Fin.last r)).2 _).symm
    · rw [indicator_of_notMem h,indicator_of_notMem (fun h' ↦ h ((oyCoalescingTimeSupport_shear_mem t v z).mp h'))]

/-- The full coalescing Wick field transports by the same shear of the
canonical white-noise coordinates. -/
theorem oyGaussianCoalescingWickLimit_shear_of_marginal_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t) (v x : ℝ)
    (hOcc : ∀ (r : ℕ) (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 → q (Fin.last r) < t →
      ∀ z : Fin (r+1) → ℝ, oyGaussianBridgeStripOccupation m q t (x+v*t) z =
        oyGaussianBridgeStripOccupation m q t x (fun j ↦ z j+v*q j))
    (hSum : Summable (fun n ↦ ‖orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t x ht n)‖)) :
    Lp.compMeasurePreserving (reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v))
      (measurePreserving_reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v))
      (oyGaussianCoalescingWickLimit m t x ht) = oyGaussianCoalescingWickLimit m t (x+v*t) ht := by
  let he := measurePreserving_oyCoalescingSpaceShear v
  let T := Lp.compMeasurePreservingₗᵢ ℝ (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
    (E := ℝ) (p := 2)
  change T.toContinuousLinearMap (∑' n, orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t x ht n)) =
    ∑' n, orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t (x+v*t) ht n)
  rw [T.toContinuousLinearMap.map_tsum hSum.of_norm]
  apply tsum_congr
  intro n
  change Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
    (orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t x ht n)) = _
  rw [← orderedWienerIntegral_reindex he (oyCoalescingSpaceShear_time v),
    reindex_oyGaussianCoalescingAllWienerTests_of_marginal_shear m ht v x hOcc]

/-- Strong continuity of the deterministic test pullbacks implies strong
spatial continuity of the canonical Wick field. The summable majorant is
the geometric bound at the unshifted endpoint. -/
theorem continuous_oyGaussianCoalescingWickLimit_of_marginal_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t)
    (hOcc : ∀ (v : ℝ) (r : ℕ) (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 → q (Fin.last r) < t →
      ∀ z : Fin (r+1) → ℝ, oyGaussianBridgeStripOccupation m q t (0+v*t) z =
        oyGaussianBridgeStripOccupation m q t 0 (fun j ↦ z j+v*q j))
    (hPull : ∀ n (f : OrderedWienerTests n), Continuous (fun v : ℝ ↦ reindexOrderedWienerTests
      (measurePreserving_oyCoalescingSpaceShear v) (oyCoalescingSpaceShear_time v) n f))
    (hSum : Summable (fun n ↦ ‖orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t 0 ht n)‖)) :
    Continuous (fun x : ℝ ↦ oyGaussianCoalescingWickLimit m t x ht) := by
  let W (v : ℝ) (n : ℕ) := orderedWienerIntegral n (reindexOrderedWienerTests
    (measurePreserving_oyCoalescingSpaceShear v) (oyCoalescingSpaceShear_time v) n
    (oyGaussianCoalescingAllWienerTests m t 0 ht n))
  have hW (n : ℕ) : Continuous (fun v : ℝ ↦ W v n) :=
    (orderedWienerIntegral n).continuous.comp (hPull _ _)
  have hK (v : ℝ) (n : ℕ) :
      ‖W v n‖ ≤ ‖orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t 0 ht n)‖ := by
    simp only [W,LinearIsometry.norm_map,le_refl]
  have hV : Continuous (fun v : ℝ ↦ ∑' n, W v n) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact tendsto_tsum_of_dominated_convergence hSum (fun n ↦ (hW n).continuousAt)
      (Eventually.of_forall hK)
  have hC := hV.comp (continuous_id.div_const t)
  have heq : (fun x : ℝ ↦ ∑' n, W (x/t) n) = fun x : ℝ ↦ oyGaussianCoalescingWickLimit m t x ht := by
    funext x
    unfold oyGaussianCoalescingWickLimit
    change ∑' n, W (x/t) n = ∑' n, orderedWienerIntegral n (oyGaussianCoalescingAllWienerTests m t x ht n)
    apply tsum_congr
    intro n
    unfold W
    rw [reindex_oyGaussianCoalescingAllWienerTests_of_marginal_shear m ht (x/t) 0 (hOcc (x/t)),
      zero_add,div_mul_cancel₀ _ ht.ne']
  exact heq ▸ hC

private theorem oyGaussianBridgeStripOccupation_shear_apply (m r : ℕ) {t : ℝ} (v x : ℝ)
    (q : Fin (r+1) → ℝ) (hq : StrictMono q) (h₀ : 0 < q 0) (hT : q (Fin.last r) < t)
    (z : Fin (r+1) → ℝ) :
    oyGaussianBridgeStripOccupation m q t (x+v*t) z =
      oyGaussianBridgeStripOccupation m q t x (fun j ↦ z j+v*q j) := by
  simpa only [add_sub_cancel_right] using
    oyGaussianBridgeStripOccupation_shear m q hq h₀ hT v x (fun j ↦ z j+v*q j)

/-- Shear covariance of every canonical ordered Gaussian bridge test. -/
theorem reindex_oyGaussianCoalescingAllWienerTests_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t) (v x : ℝ) (n : ℕ) :
    reindexOrderedWienerTests (measurePreserving_oyCoalescingSpaceShear v)
      (oyCoalescingSpaceShear_time v) n (oyGaussianCoalescingAllWienerTests m t x ht n) =
      oyGaussianCoalescingAllWienerTests m t (x+v*t) ht n :=
  reindex_oyGaussianCoalescingAllWienerTests_of_marginal_shear m ht v x
    (fun r ↦ oyGaussianBridgeStripOccupation_shear_apply m r v x) n

/-- The canonical Gaussian bridge field at a shifted terminal point is the
same field on the spatially sheared white noise. -/
theorem oyGaussianCoalescingWickLimit_shear (m : ℕ) {t : ℝ} (ht : 0 < t) (v x : ℝ) :
    Lp.compMeasurePreserving (reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v))
      (measurePreserving_reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear v))
      (oyGaussianCoalescingWickLimit m t x ht) = oyGaussianCoalescingWickLimit m t (x+v*t) ht := by
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht x
  exact oyGaussianCoalescingWickLimit_shear_of_marginal_shear m ht v x
    (fun r ↦ oyGaussianBridgeStripOccupation_shear_apply m r v x)
    (summable_norm_oyGaussianCoalescingWickTerms m ht hk hx)

/-- The canonical field is strongly continuous in space whenever the
measure-preserving deterministic shear pullbacks are strongly continuous. -/
theorem continuous_oyGaussianCoalescingWickLimit_of_continuous_shear (m : ℕ)
    {t : ℝ} (ht : 0 < t)
    (hPull : ∀ n (f : OrderedWienerTests n), Continuous (fun v : ℝ ↦ reindexOrderedWienerTests
      (measurePreserving_oyCoalescingSpaceShear v) (oyCoalescingSpaceShear_time v) n f)) :
    Continuous (fun x : ℝ ↦ oyGaussianCoalescingWickLimit m t x ht) := by
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht 0
  exact continuous_oyGaussianCoalescingWickLimit_of_marginal_shear m ht
    (fun v r ↦ oyGaussianBridgeStripOccupation_shear_apply m r v 0) hPull
    (summable_norm_oyGaussianCoalescingWickTerms m ht hk hx)

/-- The volume-preserving shear varies strongly continuously on each space
of ordered Wiener tests. -/
theorem continuous_reindexOrderedWienerTests_oyCoalescingSpaceShear (n : ℕ)
    (f : OrderedWienerTests n) :
    Continuous (fun v : ℝ ↦ reindexOrderedWienerTests
      (measurePreserving_oyCoalescingSpaceShear v) (oyCoalescingSpaceShear_time v) n f) := by
  let X := Fin n → ℝ × ℝ
  let E (v : ℝ) : C(X,X) :=
    ⟨reindexOrderedPoints (oyCoalescingSpaceShear v) n,by
      unfold reindexOrderedPoints oyCoalescingSpaceShear
      fun_prop⟩
  have hE : Continuous E := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × X ↦ fun j ↦ ((p.2 j).1+p.1*(p.2 j).2,(p.2 j).2))
    fun_prop
  have hMP (v : ℝ) : MeasurePreserving (E v) volume volume :=
    measurePreserving_reindexOrderedPoints (measurePreserving_oyCoalescingSpaceShear v) n
  have hF : Continuous (fun _ : ℝ ↦ f.val) := continuous_const
  have hComp := hF.compMeasurePreservingLp hE hMP (by norm_num)
  apply continuous_induced_rng.mpr
  have hEq (v : ℝ) : (reindexOrderedWienerTests (measurePreserving_oyCoalescingSpaceShear v)
      (oyCoalescingSpaceShear_time v) n f).val = Lp.compMeasurePreserving (E v) (hMP v) f.val := by
    apply Lp.ext
    exact (coeFn_reindexOrderedWienerTests (measurePreserving_oyCoalescingSpaceShear v)
      (oyCoalescingSpaceShear_time v) f).trans ((Lp.coeFn_compMeasurePreserving f.val (hMP v)).symm)
  convert hComp using 1
  exact funext hEq

/-- The canonical coalescing Gaussian Wick partition is strongly continuous
in the terminal spatial coordinate at every fixed positive time and rank. -/
theorem continuous_oyGaussianCoalescingWickLimit (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x : ℝ ↦ oyGaussianCoalescingWickLimit m t x ht) :=
  continuous_oyGaussianCoalescingWickLimit_of_continuous_shear m ht
    continuous_reindexOrderedWienerTests_oyCoalescingSpaceShear

end HalfSpaceKPZ.Polymer
