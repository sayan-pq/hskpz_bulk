module

public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteGridFDD
public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsFiniteGridComparison

/-! # Lattice coordinates for the unbound-window comparison -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The staggered top-line offset of an even observation site. -/
@[expose] noncomputable def unboundEvenMeshOffset (N : ℕ) (t x y : ℝ) : ℕ :=
  2*unboundEvenMeshIndex N t x y

@[simp] theorem unboundEvenMeshOffset_mod_two (N : ℕ) (t x y : ℝ) :
    unboundEvenMeshOffset N t x y % 2 = 0 := by
  unfold unboundEvenMeshOffset
  omega

/-- Convert a raw triangular-array log coordinate to the height used
for the unbound window, with the affine correction at the actual site. -/
@[expose] noncomputable def unboundLatticeHeightAffine (N : ℕ) (t x : ℝ) (d : ℕ) (u : ℝ) : ℝ :=
  let T := ⌊t*N/2⌋₊
  let p := t^(1/3:ℝ)
  (u+(T+1:ℕ)*log N-(if d%2 = 0 then 0 else log (latticeTheta N))+log 2+t/24)/p+
    x^2/2+x*((sqrt (N:ℝ))⁻¹*d/p^2-x)

theorem unboundLatticeHeightAffine_even (N : ℕ) (t x : ℝ) (d : ℕ) (u : ℝ) (hd : d%2 = 0) :
    unboundLatticeHeightAffine N t x d u =
      (u+(⌊t*N/2⌋₊+1:ℕ)*log N+log 2+t/24)/(t^(1/3:ℝ))+
        x^2/2+x*((sqrt (N:ℝ))⁻¹*d/(t^(1/3:ℝ))^2-x) := by
  simp only [unboundLatticeHeightAffine,hd,ite_true,sub_zero]

theorem measurable_unboundLatticeHeightAffine (N : ℕ) (t x : ℝ) (d : ℕ) :
    Measurable (unboundLatticeHeightAffine N t x d) := by
  unfold unboundLatticeHeightAffine
  fun_prop

theorem monotone_unboundLatticeHeightAffine (N : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) (d : ℕ) :
    Monotone (unboundLatticeHeightAffine N t x d) := by
  intro u v huv
  dsimp only [unboundLatticeHeightAffine]
  gcongr

theorem eventually_unboundEvenMeshOffset_lt {t x u v : ℝ} (ht : 0 < t)
    (hu : 0 ≤ x+u) (hv : 0 ≤ x+v) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, unboundEvenMeshOffset N t x u < unboundEvenMeshOffset N t x v := by
  have h := Filter.Tendsto.eventually_lt (tendsto_unboundEvenMeshCoordinate ht hu)
    (tendsto_unboundEvenMeshCoordinate ht hv) huv
  filter_upwards [h] with N hN
  by_contra! hOff
  refine hN.not_ge ?_
  unfold unboundEvenMeshCoordinate
  have h' : (unboundEvenMeshOffset N t x v : ℝ) ≤ unboundEvenMeshOffset N t x u := by exact_mod_cast hOff
  change (sqrt (N:ℝ))⁻¹*(unboundEvenMeshOffset N t x v:ℝ)/(t^(1/3:ℝ))^2-x ≤
    (sqrt (N:ℝ))⁻¹*(unboundEvenMeshOffset N t x u:ℝ)/(t^(1/3:ℝ))^2-x
  gcongr

theorem eventually_unboundEvenMeshOffset_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∀ᶠ N : ℕ in atTop, unboundEvenMeshOffset N t x y ≤ 2*⌊t*N/2⌋₊ := by
  let u := (t^(1/3:ℝ))^2*(x+y)
  have hS : Tendsto (fun N : ℕ ↦ sqrt (N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hS.eventually_ge_atTop (u/t)] with N hN
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hN) (sqrt_nonneg (N:ℝ))
  rw [show sqrt (N:ℝ)*t*sqrt N = t*(sqrt (N:ℝ))^2 by ring,sq_sqrt (Nat.cast_nonneg N)] at h
  exact Nat.mul_le_mul_left 2 (Nat.floor_mono (by linarith))

/-- Every admissible even observation reads exactly the normalized
actual top line in the law of the triangular array. -/
theorem unboundEvenMeshHeight_eq_latticeGridHeight {N : ℕ} (hN : 0 < N) (b t x y : ℝ)
    (hReach : unboundEvenMeshOffset N t x y ≤ 2*⌊t*N/2⌋₊) (ω : Environment) :
    let T := ⌊t*N/2⌋₊
    let d := unboundEvenMeshOffset N t x y
    unboundEvenMeshHeight N b t x y ω = unboundLatticeHeightAffine N t x d
      (triangularLogLineValue T (halfSpaceGibbsArray T (latticeTheta N) (-b) ω) d 0) := by
  intro T d
  let θ := latticeTheta N
  let c := ((T+1:ℕ):ℝ)*log N
  let δ := (sqrt (N:ℝ))⁻¹
  have hδ : 0 < δ := inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast hN))
  change (halfSpaceGibbsLineProfile T θ (-b) c δ 0 ω (δ*d)+log 2+t/24)/(t^(1/3:ℝ)) +
    x^2/2+x*unboundEvenMeshCoordinate N t x y = _
  rw [halfSpaceGibbsLineProfile_apply_grid T θ (-b) c hδ d 0 (by simpa using hReach)]
  rfl

/-- The free bridge estimate needed for one right observation. The
endpoints lie in bounded bins after affine normalization, and each left
label is strictly to the right of the starting position. -/
@[expose] def UnboundEvenMeshFreeBridgeComparison : Prop :=
  ∀ {t x r K : ℝ}, 1 ≤ t → 0 < x → 0 ≤ r → r ≤ 1/6 → 2 ≤ K → ∀ (M : ℝ) {m : ℕ}
    (left : Fin m → ℝ), (∀ i, 0 < left i ∧ left i ≤ r) → ∀ y ∈ Icc (1:ℝ) (1+r),
    ∀ᶠ N : ℕ in atTop,
      let a := unboundEvenMeshOffset N t x 0
      let b := unboundEvenMeshOffset N t x y
      let L (i : Fin m) := unboundEvenMeshOffset N t x (left i)
      let F := unboundLatticeHeightAffine N t x
      ∀ (hL : ∀ i, a < L i ∧ L i < b) (u v : ℝ),
        2*K < F a u → F a u < M → -K < F b v → F b v < M →
        (1/2:ℝ≥0∞) ≤ zigzagPinnedPrefixLaw (latticeTheta N) u v a (b-a-1) 0
          (halfSpacePinnedGridEvent a b L hL F K)

end HalfSpaceKPZ.Polymer
