module

public import HalfSpaceKPZ.Probability.GridMomentRegularity
public import HalfSpaceKPZ.Probability.LocalHolderVersions
public import HalfSpaceKPZ.Probability.SHEJointIncrements
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jointly continuous versions of the coupled SHE kernels -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

/-- The directed space-time endpoints whose spatial coordinates lie in S. -/
@[expose] def SHEEndpointDomain (S : Set ℝ) : Set (SpaceTime × SpaceTime) :=
  {u | u.1.1 ∈ S ∧ u.2.1 ∈ S ∧ u.1.2 < u.2.2}

/-- The points of the domain bounded in all coordinates and separated from
the zero time-gap face, at the scale indexed by n. -/
@[expose] def SHEEndpointNeighborhood (S : Set ℝ) (n : ℕ) : Set (SHEEndpointDomain S) :=
  {u | ‖u.val‖ < (n:ℝ)+1 ∧ 1/((n:ℝ)+1) < u.val.2.2-u.val.1.2}

theorem isOpen_sheEndpointNeighborhood (S : Set ℝ) (n : ℕ) :
    IsOpen (SHEEndpointNeighborhood S n) := by
  change IsOpen ({u : SHEEndpointDomain S | ‖u.val‖ < (n:ℝ)+1} ∩
    {u : SHEEndpointDomain S | 1/((n:ℝ)+1) < u.val.2.2-u.val.1.2})
  apply IsOpen.inter
  · exact isOpen_lt continuous_subtypeVal.norm continuous_const
  · exact isOpen_lt continuous_const (by fun_prop)

theorem exists_mem_sheEndpointNeighborhood {S : Set ℝ} (u : SHEEndpointDomain S) :
    ∃ n, u ∈ SHEEndpointNeighborhood S n := by
  let δ := u.val.2.2-u.val.1.2
  have hδ : 0 < δ := sub_pos.mpr u.property.2.2
  obtain ⟨n,hn⟩ := exists_nat_gt (max ‖u.val‖ (1/δ))
  have hN : (0:ℝ) < (n:ℝ)+1 := by positivity
  refine ⟨n, ?_, ?_⟩
  · linarith only [(le_max_left ‖u.val‖ (1/δ)).trans_lt hn]
  · rw [div_lt_iff₀ hN]
    have hm := (div_lt_iff₀ hδ).mp ((le_max_right ‖u.val‖ (1/δ)).trans_lt hn)
    linarith only [hm,hδ]

/-- The maximum metric on directed endpoints in its four real coordinates. -/
def endpointCoordinates : (SpaceTime × SpaceTime) ≃ᵢ (Fin 4 → ℝ) := by
  let e := (IsometryEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  let f : (SpaceTime × SpaceTime) ≃ᵢ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    { toEquiv := e.toEquiv.prodCongr e.toEquiv
      isometry_toFun := fun a b ↦ by
        change edist (e a.1,e a.2) (e b.1,e b.2) = edist a b
        simp only [Prod.edist_eq, e.isometry.edist_eq] }
  exact f.trans (Fin.appendIsometry 2 2)

theorem endpointCoordinates_zero : endpointCoordinates (0,0) = 0 := by
  ext j
  fin_cases j <;> rfl

/-- The local increment estimates yield one continuous version across all
four endpoint parameters, with Hölder bounds on each bounded patch. -/
theorem exists_sheChaosKernel_locally_holder
    {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ d, GaussianKernelBound p d)
    (hSymm : ∀ d x y, p d x y = p d y x) (S : Set ℝ)
    (hBounds : ∀ T : ℝ, ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y v, y ∈ S → v ∈ S → ∀ t,
        TerminalIncrementBound p T (M₁ * |v-y|^(1/8:ℝ)) (-(1/8:ℝ)/2) (y,t) (v,t)) ∧
      ∀ y, y ∈ S → ∀ t u, t ≤ u →
        TerminalIncrementBound p T (M₂ * (u-t)^(1/8:ℝ)) (-(1/8:ℝ)) (y,t) (y,u)) :
    ∃ Y : SHEEndpointDomain S → (NoiseTests → ℝ) → ℝ,
      (∀ x, ⇑(sheChaosKernel (H (x.val.2.2-x.val.1.2)) x.property.2.2) =ᵐ[whiteNoiseLaw] Y x) ∧
      ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x ↦ Y x ω) ∧
        ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, x ∈ SHEEndpointNeighborhood S n →
          y ∈ SHEEndpointNeighborhood S n → dist x y ≤ 1 →
          dist (Y x ω) (Y y ω) ≤ C*dist x y^(1/16:ℝ) := by
  classical
  let X (x : SHEEndpointDomain S) := ⇑(sheChaosKernel (H (x.val.2.2-x.val.1.2)) x.property.2.2)
  apply exists_locally_holder_modification_of_open_cover X (SHEEndpointNeighborhood S)
    (isOpen_sheEndpointNeighborhood S) exists_mem_sheEndpointNeighborhood (by norm_num)
  intro n
  let U := SHEEndpointNeighborhood S n
  let K := n+1
  let T := 2*(K:ℝ)
  let ε := 1/(K:ℝ)
  have hK : 0 < (K:ℝ) := by dsimp only [K]; positivity
  have hε : 0 < ε := one_div_pos.mpr hK
  have hεT : ε ≤ T := by
    have hK₁ : 1 ≤ (K:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have he : ε ≤ 1 := (div_le_one hK).mpr hK₁
    exact he.trans (by dsimp only [T]; linarith only [hK₁])
  by_cases hU : Nonempty U
  · let _ : Nonempty U := hU
    let f (x : U) := endpointCoordinates x.val.val
    have hf : Isometry f :=
      endpointCoordinates.isometry.comp (isometry_subtypeVal.comp isometry_subtypeVal)
    obtain ⟨grid,pick,hCover⟩ := exists_geometricGrids_of_isometry f hf K (fun x j ↦ by
      have h := norm_le_pi_norm (f x) j
      have he : ‖f x‖ = ‖x.val.val‖ := by
        rw [← dist_zero_right, ← dist_zero_right]
        change dist (endpointCoordinates x.val.val) 0 = dist x.val.val 0
        rw [← endpointCoordinates_zero, endpointCoordinates.isometry.dist_eq]
        rfl
      rw [Real.norm_eq_abs, he] at h
      exact h.trans (by simpa only [K, Nat.cast_add, Nat.cast_one] using x.property.1.le))
    obtain ⟨M₁,M₂,hM₁,hM₂,hSpace,hTime⟩ := hBounds T
    obtain ⟨B,hB,hJoint⟩ := exists_lp_sheChaosKernel_jointIncrement_le H hSymm hε hεT
      (by norm_num : (0:ℝ)<1/8) (by norm_num) hM₁ hM₂ S hSpace hTime 80 (by decide)
    have hT (x y : U) : max x.val.val.2.2 y.val.val.2.2 - min x.val.val.1.2 y.val.val.1.2 ≤ T := by
      have hcoords (z : U) : |z.val.val.1.2| ≤ (K:ℝ) ∧ |z.val.val.2.2| ≤ (K:ℝ) := by
        have hz : ‖z.val.val‖ ≤ (K:ℝ) := by
          simpa only [K,Nat.cast_add,Nat.cast_one] using z.property.1.le
        exact ⟨((norm_snd_le z.val.val.1).trans (norm_fst_le z.val.val)).trans hz,
          ((norm_snd_le z.val.val.2).trans (norm_snd_le z.val.val)).trans hz⟩
      have h₁ := max_le (abs_le.mp (hcoords x).2).2 (abs_le.mp (hcoords y).2).2
      have h₂ := le_min (abs_le.mp (hcoords x).1).1 (abs_le.mp (hcoords y).1).1
      dsimp only [T]
      linarith only [h₁,h₂]
    have hTail : UniformIncrementTail whiteNoiseLaw (fun x : U ↦ X x.val) (B^160) 20 160 := by
      intro x y r hr
      let _ : Fact (1 ≤ ((2*80:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
      have hx : ε ≤ x.val.val.2.2-x.val.val.1.2 := by
        simpa only [ε,K,Nat.cast_add,Nat.cast_one] using x.property.2.le
      have hy : ε ≤ y.val.val.2.2-y.val.val.1.2 := by
        simpa only [ε,K,Nat.cast_add,Nat.cast_one] using y.property.2.le
      obtain ⟨F,hF, hN⟩ := hJoint y.val.val.1 y.val.val.2 x.val.val.1 x.val.val.2
        y.val.property.2.2 x.val.property.2.2 y.val.property.1 y.val.property.2.1 x.val.property.1
        x.val.property.2.1 hy hx (hT y x)
      have hBd := measure_lt_dist_le_of_ae_eq_Lp (k := 160) (by decide) F hF hr
      refine hBd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hn : ‖F‖ ^ 160 ≤ (B * dist x y ^ (1/8:ℝ)) ^ 160 := by
        apply pow_le_pow_left₀ (norm_nonneg F)
        simpa only [Subtype.dist_eq, dist_comm] using hN
      have hPow : (B * dist x y ^ (1/8:ℝ)) ^ (160:ℕ) = B^160 * dist x y ^ (20:ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast dist_nonneg]
        norm_num
      rw [show r^(160:ℝ) = r^(160:ℕ) from Real.rpow_natCast r 160]
      exact div_le_div_of_nonneg_right (hn.trans_eq hPow) (pow_nonneg hr.le 160)
    have hDecay : (↑(2^4 : ℕ):ℝ)^2 * (1/2:ℝ)^((20:ℝ)-(1/16:ℝ)*160) < 1 := by norm_num
    exact exists_holder_modification_of_uniformIncrementTail (fun x : U ↦ X x.val)
      (fun _ ↦ (Lp.stronglyMeasurable _).measurable) (pow_nonneg hB _) (by norm_num)
      (by norm_num) hTail _ _ hDecay grid pick hCover
  · refine ⟨fun x ↦ X x.val,fun _ ↦ ae_of_all _ fun _ ↦ rfl,ae_of_all _ fun _ ↦ ⟨0,le_rfl,?_⟩⟩
    exact fun x ↦ (hU ⟨x⟩).elim

/-- A version of a stochastic heat kernel with sample continuity and local
Hölder bounds on one event. Its pointwise values agree with the chaos series. -/
structure ContinuousSHEVersion {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ d, GaussianKernelBound p d) (S : Set ℝ) where
  kernel : SHEEndpointDomain S → (NoiseTests → ℝ) → ℝ
  ae_eq (x : SHEEndpointDomain S) :
    ⇑(sheChaosKernel (H (x.val.2.2-x.val.1.2)) x.property.2.2) =ᵐ[whiteNoiseLaw] kernel x
  ae_continuous_and_holder : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x ↦ kernel x ω) ∧
    ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, x ∈ SHEEndpointNeighborhood S n →
      y ∈ SHEEndpointNeighborhood S n → dist x y ≤ 1 →
      dist (kernel x ω) (kernel y ω) ≤ C*dist x y^(1/16:ℝ)

private theorem nonempty_continuousSHEVersion_of_bounds
    {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ d, GaussianKernelBound p d)
    (hSymm : ∀ d x y, p d x y = p d y x) (S : Set ℝ)
    (hBounds : ∀ T : ℝ, ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y v, y ∈ S → v ∈ S → ∀ t,
        TerminalIncrementBound p T (M₁ * |v-y|^(1/8:ℝ)) (-(1/8:ℝ)/2) (y,t) (v,t)) ∧
      ∀ y, y ∈ S → ∀ t u, t ≤ u →
        TerminalIncrementBound p T (M₂ * (u-t)^(1/8:ℝ)) (-(1/8:ℝ)) (y,t) (y,u)) :
    Nonempty (ContinuousSHEVersion H S) := by
  obtain ⟨X,hX,hC⟩ := exists_sheChaosKernel_locally_holder H hSymm S hBounds
  exact ⟨⟨X,hX,hC⟩⟩

/-- The full-space SHE kernel has a jointly continuous version. -/
theorem nonempty_continuousSHEVersion_full : Nonempty (ContinuousSHEVersion fullSHEKernelBound univ) := by
  apply nonempty_continuousSHEVersion_of_bounds fullSHEKernelBound fullChainKernel_symm
  intro T
  exact ⟨2*Real.exp 1, (2:ℝ)^(1/8:ℝ)*6, by positivity, by positivity,
    fun y v _ _ t ↦ terminalIncrementBound_full_space (by norm_num) (by norm_num) T y v t,
    fun y _ _ _ h ↦ terminalIncrementBound_full_time (by norm_num) (by norm_num) T y h⟩

/-- The Dirichlet SHE kernel has a jointly continuous version up to the wall. -/
theorem nonempty_continuousSHEVersion_dirichlet :
    Nonempty (ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) := by
  apply nonempty_continuousSHEVersion_of_bounds dirichletSHEKernelBound dirichletChainKernel_symm
  intro T
  refine ⟨4*Real.exp 1, (2:ℝ)^(1/8:ℝ) * max 12 (2*(dirichletSHEKernelBound T).constant),
    by positivity, mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 12).trans (le_max_left ..)), ?_,?_⟩
  · intro y v hy hv t
    simpa only [Real.coe_toNNReal _ (show 0 ≤ y from hy), Real.coe_toNNReal _ (show 0 ≤ v from hv)] using
      terminalIncrementBound_dirichlet_space (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) T t y.toNNReal v.toNNReal
  · intro y hy t u h
    simpa only [Real.coe_toNNReal _ (show 0 ≤ y from hy)] using
      terminalIncrementBound_dirichlet_time (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) T y.toNNReal h

/-- The Robin SHE kernel has a jointly continuous version up to the wall. -/
theorem nonempty_continuousSHEVersion_robin (α : ℝ) :
    Nonempty (ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) := by
  apply nonempty_continuousSHEVersion_of_bounds (robinSHEKernelBound α) (robinChainKernel_symm α)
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

end HalfSpaceKPZ
