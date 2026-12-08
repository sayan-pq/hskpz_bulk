import SixVertexJams.Transfer

/-!
# Row transfer and the two-row train argument

For two rows, summing over the intermediate vertical bits is equivalent
to taking a transfer product across the grid columns. This connects the
local Yang–Baxter equation to commuting row transfer operators.
-/

namespace SixVertexJams.Transfer

open scoped BigOperators Topology
open Filter

noncomputable section

abbrev RowBits (N : ℕ) := Fin N → Bool

/-- The cuts at the start and after each step of a horizontal row. -/
def horizontalCuts {N : ℕ} (p : RowBits N) : Fin (N + 1) → Bool :=
  Fin.cons true p

def rowProduct {N : ℕ} (P : Spectral.Parameters) (x : ℝ) (z : Fin N → ℝ)
    (s n h : RowBits N) : ℝ :=
  ∏ c : Fin N, YangBaxter.transition P (x + z c) ((horizontalCuts h) c.castSucc, s c) (h c, n c)

/-- A single row, summed over its internal horizontal occupations. -/
def rowKernel {N : ℕ} (P : Spectral.Parameters) (x : ℝ) (z : Fin N → ℝ) : Kernel (RowBits N) :=
  fun s n => chain (fun c i o => YangBaxter.transition P (x + z c) (i,s c) (o,n c)) true false

theorem rowKernel_eq_sum {N : ℕ} (P : Spectral.Parameters) (x : ℝ) (z : Fin N → ℝ)
    (s n : RowBits N) :
    rowKernel P x z s n = ∑ h : RowBits N,
      if horizontalCuts h (Fin.last N) = false then rowProduct P x z s n h else 0 := by
  unfold rowKernel
  rw [chain_eq_pathSum]
  rfl

private def pairPaths (N : ℕ) :
    (Fin N → Bool × Bool) ≃ RowBits N × RowBits N :=
  Equiv.arrowProdEquivProdArrow _ _ _

private theorem cons_pair {N : ℕ} (p : RowBits N × RowBits N) (k : Fin (N + 1)) :
    Fin.cons (α := fun _ => Bool × Bool) (true,true) (fun c => (p.1 c,p.2 c)) k =
      (horizontalCuts p.1 k, horizontalCuts p.2 k) := by
  cases k using Fin.cases <;> rfl

private def horizontalPairWeight {N : ℕ} (P : Spectral.Parameters) (x y : ℝ)
    (z : Fin N → ℝ) (s n : RowBits N) (h : RowBits N × RowBits N) (m : RowBits N) : ℝ :=
  if horizontalCuts h.1 (Fin.last N) = false ∧ horizontalCuts h.2 (Fin.last N) = false then
    rowProduct P x z s m h.1 * rowProduct P y z m n h.2
  else 0

private theorem rowPair_eq_reordered_sum {N : ℕ} (P : Spectral.Parameters) (x y : ℝ)
    (z : Fin N → ℝ) (s n : RowBits N) :
    rowPair P x y z s n (true,true) (false,false) =
      ∑ h : RowBits N × RowBits N, ∑ m : RowBits N, horizontalPairWeight P x y z s n h m := by
  classical
  unfold rowPair
  rw [chain_eq_pathSum]
  unfold pathSum
  apply Fintype.sum_equiv (pairPaths N)
  intro hs
  let p := pairPaths N hs
  have hP : hs = fun c => (p.1 c,p.2 c) := by funext c; rfl
  change
    (if Fin.cons (α := fun _ => Bool × Bool) (true,true) hs (Fin.last N) = (false,false) then
      ∏ j : Fin N, YangBaxter.column P x y (z j)
        (Fin.cons (α := fun _ => Bool × Bool) (true,true) hs j.castSucc) (hs j) (s j) (n j)
      else 0) =
      ∑ m : RowBits N, horizontalPairWeight P x y z s n p m
  rw [hP]
  simp only [cons_pair, Prod.mk.injEq]
  unfold horizontalPairWeight
  by_cases hEnds : horizontalCuts p.1 (Fin.last N) = false ∧
    horizontalCuts p.2 (Fin.last N) = false
  · simp only [if_pos hEnds, YangBaxter.column]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.prod_mul_distrib
  · simp only [if_neg hEnds, Finset.sum_const_zero]

/-- The horizontal two-row slab equals the composition of the vertical
row transfer operators. -/
theorem compose_rowKernel_eq_rowPair {N : ℕ} (P : Spectral.Parameters)
    (x y : ℝ) (z : Fin N → ℝ) (s n : RowBits N) :
    compose (rowKernel P x z) (rowKernel P y z) s n =
      rowPair P x y z s n (true,true) (false,false) := by
  classical
  rw [rowPair_eq_reordered_sum, compose]
  simp_rw [rowKernel_eq_sum, Finset.sum_mul, Finset.mul_sum]
  have hFactor (m h₁ h₂ : RowBits N) :
      (if horizontalCuts h₁ (Fin.last N) = false then rowProduct P x z s m h₁ else 0) *
        (if horizontalCuts h₂ (Fin.last N) = false then rowProduct P y z m n h₂ else 0) =
      horizontalPairWeight P x y z s n (h₁,h₂) m := by
    by_cases hA : horizontalCuts h₁ (Fin.last N) = false <;>
      by_cases hB : horizontalCuts h₂ (Fin.last N) = false <;>
      simp [horizontalPairWeight, hA, hB]
  simp_rw [hFactor]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]

theorem rowKernel_commute {N : ℕ} (P : Spectral.Parameters) {x y : ℝ}
    (h : P.aAt (y-x-P.gammaPlus) ≠ 0) (z : Fin N → ℝ) :
    compose (rowKernel P x z) (rowKernel P y z) =
      compose (rowKernel P y z) (rowKernel P x z) := by
  funext s n
  rw [compose_rowKernel_eq_rowPair, compose_rowKernel_eq_rowPair]
  exact rowPair_swap P h z s n

private theorem continuous_transition (P : Spectral.Parameters) (i o : Bool × Bool) :
    Continuous (fun x : ℝ => YangBaxter.transition P x i o) := by
  have hs : Continuous (Spectral.sine P.regime) :=
    continuous_iff_continuousAt.mpr fun x => (Spectral.hasDerivAt_sine P.regime x).continuousAt
  have hA : Continuous P.aAt := hs.comp (continuous_const.sub continuous_id)
  have hB : Continuous P.bAt := hs.comp (continuous_const.add continuous_id)
  simp only [YangBaxter.transition]
  split_ifs <;> first | exact hA | exact hB | exact continuous_const

theorem continuous_rowKernel {N : ℕ} (P : Spectral.Parameters) (z : Fin N → ℝ)
    (s n : RowBits N) : Continuous (fun x : ℝ => rowKernel P x z s n) := by
  simp_rw [rowKernel_eq_sum]
  apply continuous_finsetSum
  intro h _
  by_cases he : horizontalCuts h (Fin.last N) = false
  · simp only [if_pos he, rowProduct]
    exact continuous_finsetProd _ fun c _ =>
      (continuous_transition P _ _).comp (continuous_id.add continuous_const)
  · simpa only [if_neg he] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))

private theorem sine_ne_zero_after_add {r : Spectral.Regime} {u t : ℝ}
    (h : Spectral.sine r u = 0) (ht : 0 < t) (htπ : t < Real.pi) :
    Spectral.sine r (u+t) ≠ 0 := by
  have hcos : Spectral.cosine r u ≠ 0 := by
    cases r with
    | antiferroelectric => exact (Real.cosh_pos _).ne'
    | critical => exact one_ne_zero
    | disordered =>
      change Real.sin u = 0 at h
      change Real.cos u ≠ 0
      intro hc
      have hp := Real.sin_sq_add_cos_sq u
      simp [h, hc] at hp
  have hsin : Spectral.sine r t ≠ 0 := by
    cases r with
    | antiferroelectric => exact (Real.sinh_pos_iff.mpr ht).ne'
    | critical => exact ht.ne'
    | disordered => exact (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne'
  rw [Spectral.sine_add, h, zero_mul, zero_add]
  exact mul_ne_zero hcos hsin

/-- Continuity extends commutation to the shifts at which the boundary
scalar of the auxiliary crossing vanishes. -/
theorem rowKernel_commute_all {N : ℕ} (P : Spectral.Parameters) (x y : ℝ)
    (z : Fin N → ℝ) :
    compose (rowKernel P x z) (rowKernel P y z) =
      compose (rowKernel P y z) (rowKernel P x z) := by
  by_cases hx : P.aAt (y-x-P.gammaPlus) ≠ 0
  · exact rowKernel_commute P hx z
  have hZero : Spectral.sine P.regime (P.gammaMinus - (y-x-P.gammaPlus)) = 0 :=
    not_ne_iff.mp hx
  let t (j : ℕ) : ℝ := x + (Real.pi / 2) * (1 / ((j : ℝ)+1))
  have hLim : Filter.Tendsto t Filter.atTop (𝓝 x) := by
    have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.pi / 2)
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add hsmall
  funext s n
  let F (u : ℝ) := compose (rowKernel P u z) (rowKernel P y z) s n
  let G (u : ℝ) := compose (rowKernel P y z) (rowKernel P u z) s n
  have hF : Continuous F := continuous_finsetSum _ fun m _ =>
    (continuous_rowKernel P z s m).mul continuous_const
  have hG : Continuous G := continuous_finsetSum _ fun m _ =>
    continuous_const.mul (continuous_rowKernel P z m n)
  have he : F ∘ t = G ∘ t := by
    funext j
    have hj : (0 : ℝ) < (Real.pi/2) * (1 / ((j : ℝ)+1)) := by positivity
    have hπ : (Real.pi/2) * (1 / ((j : ℝ)+1)) < Real.pi := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hj1 : (1 : ℝ) / ((j : ℝ)+1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith only [hj0])
      have h := mul_le_mul_of_nonneg_left hj1 (show 0 ≤ Real.pi/2 by positivity)
      linarith [Real.pi_pos]
    have h := sine_ne_zero_after_add hZero hj hπ
    have hNonzero : P.aAt (y - t j - P.gammaPlus) ≠ 0 := by
      unfold Spectral.Parameters.aAt t
      convert h using 2 <;> ring
    exact congrFun (congrFun (rowKernel_commute P hNonzero z) s) n
  have hLeft := (hF.continuousAt (x := x)).tendsto.comp hLim
  have hRight := (hG.continuousAt (x := x)).tendsto.comp hLim
  rw [he] at hLeft
  exact tendsto_nhds_unique hLeft hRight

end

end SixVertexJams.Transfer
