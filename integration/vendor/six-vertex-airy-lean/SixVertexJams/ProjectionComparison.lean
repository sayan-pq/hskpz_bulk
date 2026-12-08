import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal

namespace SixVertexJams.ProjectionComparison

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The weighted bilinear integral with common underlying measure `m`. -/
def weightedPair (m : Measure X) (w f g : X → ℝ) : ℝ :=
  ∫ x, f x * g x * w x ∂m

/-- The explicit integrability condition behind the bilinear integral. -/
def PairIntegrable (m : Measure X) (w f g : X → ℝ) : Prop :=
  Integrable (fun x => f x * g x * w x) m

/-- A nonnegative density gives the same pairing under its weighted measure. -/
theorem weightedPair_eq_integral_withDensity {m : Measure X} {w : X → ℝ}
    (hw : Measurable w) (hPos : ∀ x, 0 ≤ w x) (f g : X → ℝ) :
    weightedPair m w f g = ∫ x, f x * g x ∂m.withDensity (fun x => ENNReal.ofReal (w x)) := by
  have hFinite : ∀ᵐ x ∂m, ENNReal.ofReal (w x) < ∞ := Filter.Eventually.of_forall fun _ => by simp
  unfold weightedPair
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hFinite]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hPos x), smul_eq_mul, mul_comm (w x)]

/-- Pair integrability for a nonnegative density is ordinary product
integrability under the weighted measure. -/
theorem pairIntegrable_iff_withDensity {m : Measure X} {w : X → ℝ}
    (hw : Measurable w) (hPos : ∀ x, 0 ≤ w x) (f g : X → ℝ) :
    PairIntegrable m w f g ↔ Integrable (fun x => f x * g x)
      (m.withDensity (fun x => ENNReal.ofReal (w x))) := by
  have hFinite : ∀ᵐ x ∂m, ENNReal.ofReal (w x) < ∞ := Filter.Eventually.of_forall fun _ => by simp
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hFinite]
  unfold PairIntegrable
  have hEq : (fun x => f x * g x * w x) = (fun x => (ENNReal.ofReal (w x)).toReal • (f x * g x)) := by
    funext x
    simp [ENNReal.toReal_ofReal (hPos x), smul_eq_mul, mul_comm (w x)]
  rw [hEq]

private theorem pairIntegrable_comm {m : Measure X} {w f g : X → ℝ}
    (hf : PairIntegrable m w f g) : PairIntegrable m w g f := by
  apply hf.congr (Filter.Eventually.of_forall fun x => ?_)
  ring

private theorem weightedPair_comm (m : Measure X) (w f g : X → ℝ) :
    weightedPair m w f g = weightedPair m w g f := by
  simp only [weightedPair, mul_comm (f _) (g _)]

private theorem pairIntegrable_sub_left {m : Measure X} {w f g p : X → ℝ}
    (hf : PairIntegrable m w f p) (hg : PairIntegrable m w g p) :
    PairIntegrable m w (f - g) p := by
  refine (hf.sub hg).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

private theorem pairIntegrable_sub_right {m : Measure X} {w f g p : X → ℝ}
    (hf : PairIntegrable m w p f) (hg : PairIntegrable m w p g) :
    PairIntegrable m w p (f - g) :=
  pairIntegrable_comm (pairIntegrable_sub_left (pairIntegrable_comm hf) (pairIntegrable_comm hg))

private theorem weightedPair_sub_left {m : Measure X} {w f g p : X → ℝ}
    (hf : PairIntegrable m w f p) (hg : PairIntegrable m w g p) :
    weightedPair m w (f - g) p = weightedPair m w f p - weightedPair m w g p := by
  unfold weightedPair
  rw [← integral_sub hf hg]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

private theorem weightedPair_sub_right {m : Measure X} {w f g p : X → ℝ}
    (hf : PairIntegrable m w p f) (hg : PairIntegrable m w p g) :
    weightedPair m w p (f - g) = weightedPair m w p f - weightedPair m w p g := by
  rw [weightedPair_comm m w p (f - g), weightedPair_sub_left (pairIntegrable_comm hf) (pairIntegrable_comm hg),
    weightedPair_comm m w f p, weightedPair_comm m w g p]

private theorem weightedPair_sub_density {m : Measure X} {w v f g : X → ℝ}
    (hw : PairIntegrable m w f g) (hv : PairIntegrable m v f g) :
    weightedPair m (w - v) f g = weightedPair m w f g - weightedPair m v f g := by
  unfold weightedPair
  rw [← integral_sub hw hv]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

private theorem pairIntegrable_sub_density {m : Measure X} {w v f g : X → ℝ}
    (hw : PairIntegrable m w f g) (hv : PairIntegrable m v f g) :
    PairIntegrable m (w - v) f g :=
  (hw.sub hv).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)

private theorem pairIntegrable_smul_left {m : Measure X} {w f g : X → ℝ}
    (h : PairIntegrable m w f g) (c : ℝ) : PairIntegrable m w (c • f) g := by
  refine (h.const_mul c).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem weightedPair_smul_left (m : Measure X) (w f g : X → ℝ) (c : ℝ) :
    weightedPair m w (c • f) g = c * weightedPair m w f g := by
  unfold weightedPair
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairIntegrable_finset_sum_left {ι : Type*} {m : Measure X} {w p : X → ℝ}
    (s : Finset ι) (v : ι → X → ℝ) (h : ∀ i ∈ s, PairIntegrable m w (v i) p) :
    PairIntegrable m w (∑ i ∈ s, v i) p := by
  refine (integrable_finsetSum s (fun i hi => h i hi)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_apply, Finset.sum_mul]

private theorem weightedPair_finset_sum_left {ι : Type*} {m : Measure X} {w p : X → ℝ}
    (s : Finset ι) (v : ι → X → ℝ) (h : ∀ i ∈ s, PairIntegrable m w (v i) p) :
    weightedPair m w (∑ i ∈ s, v i) p = ∑ i ∈ s, weightedPair m w (v i) p := by
  unfold weightedPair
  rw [← integral_finsetSum s (fun i hi => h i hi)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_apply, Finset.sum_mul]

private theorem pairIntegrable_span_left {ι : Type*} [Fintype ι] {m : Measure X} {w p q : X → ℝ}
    {v : ι → X → ℝ} (hv : ∀ i, PairIntegrable m w (v i) p)
    (hq : q ∈ Submodule.span ℝ (Set.range v)) : PairIntegrable m w q p := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hq
  exact pairIntegrable_finset_sum_left Finset.univ _ fun i _ => pairIntegrable_smul_left (hv i) (c i)

private theorem weightedPair_self_nonneg (m : Measure X) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) : 0 ≤ weightedPair m w f f := by
  unfold weightedPair
  exact integral_nonneg fun x => mul_nonneg (mul_self_nonneg (f x)) (hw x)

private theorem memLp_two_of_integrable_sq {m : Measure X} {f : X → ℝ}
    (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) m) : MemLp f 2 m := by
  have h : MemLp (fun x => ‖f x‖ ^ ((2 : ℝ≥0∞).toReal)) 1 m := by
    apply memLp_one_iff_integrable.mpr
    simpa using hi
  have he := memLp_norm_rpow_iff (μ := m) (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hf.aestronglyMeasurable
    two_ne_zero ENNReal.ofNat_ne_top
  apply he.mp
  rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact h

private theorem sq_mul_sqrt_abs (x y : ℝ) : (x * √|y|) ^ 2 = x * x * |y| := by
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), pow_two]

/-- Cauchy–Schwarz for a possibly signed density, with the absolute density
used for the two squared norms. -/
theorem abs_weightedPair_le_sqrt_mul_sqrt {m : Measure X} {w f g : X → ℝ}
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (hfSq : PairIntegrable m (fun x => |w x|) f f)
    (hgSq : PairIntegrable m (fun x => |w x|) g g) :
    |weightedPair m w f g| ≤ Real.sqrt (weightedPair m (fun x => |w x|) f f) *
      Real.sqrt (weightedPair m (fun x => |w x|) g g) := by
  let F (x : X) := f x * Real.sqrt |w x|
  let G (x : X) := g x * Real.sqrt |w x|
  have hSqrt : Measurable (fun x => Real.sqrt |w x|) :=
    Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hw)
  have hF : MemLp F 2 m := memLp_two_of_integrable_sq (hf.mul hSqrt) (by
    simpa only [F, sq_mul_sqrt_abs, PairIntegrable] using hfSq)
  have hG : MemLp G 2 m := memLp_two_of_integrable_sq (hg.mul hSqrt) (by
    simpa only [G, sq_mul_sqrt_abs, PairIntegrable] using hgSq)
  have hFG : (fun x => |f x * g x * w x|) = (fun x => ‖F x‖ * ‖G x‖) := by
    funext x
    simp only [F, G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show (|f x| * √|w x|) * (|g x| * √|w x|) =
      (|f x| * |g x|) * (√|w x| * √|w x|) by ring, Real.mul_self_sqrt (abs_nonneg _)]
  have hFSq (x : X) : ‖F x‖ ^ (2 : ℝ) = f x * f x * |w x| := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact sq_mul_sqrt_abs (f x) (w x)
  have hGSq (x : X) : ‖G x‖ ^ (2 : ℝ) = g x * g x * |w x| := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact sq_mul_sqrt_abs (g x) (w x)
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := m) Real.HolderConjugate.two_two
    (show MemLp F (ENNReal.ofReal 2) m by simpa using hF)
    (show MemLp G (ENNReal.ofReal 2) m by simpa using hG)
  rw [← hFG, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  simp_rw [hFSq, hGSq] at hCS
  exact (abs_integral_le_integral_abs (μ := m)).trans hCS

/-- The weighted test functions have all pairings needed for the two
projections. In the paper this space consists of polynomials of degree less
than `n`. -/
structure MomentSpace (m : Measure X) (w ref : X → ℝ) (S : Submodule ℝ (X → ℝ)) : Prop where
  measurable : ∀ p ∈ S, Measurable p
  pairs_w : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m w p q
  pairs_ref : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m ref p q

/-- The input has finite pairings against the test space. It need not
belong to either full weighted square-integrable space. -/
structure InputMoments (m : Measure X) (w ref : X → ℝ) (S : Submodule ℝ (X → ℝ))
    (f : X → ℝ) : Prop where
  measurable : Measurable f
  pairs_w : ∀ p ∈ S, PairIntegrable m w f p
  pairs_ref : ∀ p ∈ S, PairIntegrable m ref f p

/-- Finite moments on a family of generators suffice for the test space. -/
theorem momentSpace_of_generators {ι : Type*} [Fintype ι] (m : Measure X) (w ref : X → ℝ)
    (v : ι → X → ℝ) (hv : ∀ i, Measurable (v i))
    (hw : ∀ i j, PairIntegrable m w (v i) (v j))
    (hRef : ∀ i j, PairIntegrable m ref (v i) (v j)) :
    MomentSpace m w ref (Submodule.span ℝ (Set.range v)) where
  measurable := by
    intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    have hEq : (∑ i, c i • v i) = (fun x => ∑ i, c i * v i x) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEq]
    exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (hv i)
  pairs_w := fun _ hp _ hq => pairIntegrable_span_left
    (fun i => pairIntegrable_comm (pairIntegrable_span_left (fun j => pairIntegrable_comm (hw i j)) hq)) hp
  pairs_ref := fun _ hp _ hq => pairIntegrable_span_left
    (fun i => pairIntegrable_comm (pairIntegrable_span_left (fun j => pairIntegrable_comm (hRef i j)) hq)) hp

theorem inputMoments_of_generators {ι : Type*} [Fintype ι] {m : Measure X} {w ref f : X → ℝ}
    (v : ι → X → ℝ) (hf : Measurable f)
    (hw : ∀ i, PairIntegrable m w f (v i)) (hRef : ∀ i, PairIntegrable m ref f (v i)) :
    InputMoments m w ref (Submodule.span ℝ (Set.range v)) f where
  measurable := hf
  pairs_w := fun _ hp => pairIntegrable_comm (pairIntegrable_span_left (fun i => pairIntegrable_comm (hw i)) hp)
  pairs_ref := fun _ hp => pairIntegrable_comm (pairIntegrable_span_left (fun i => pairIntegrable_comm (hRef i)) hp)

/-- The specified component of a function in the test space, with weighted
orthogonality of its remainder. -/
structure Projection (m : Measure X) (w : X → ℝ) (S : Submodule ℝ (X → ℝ)) (f : X → ℝ) where
  component : X → ℝ
  mem_space : component ∈ S
  orthogonal : ∀ p ∈ S, weightedPair m w (f - component) p = 0

/-- Orthogonal basis expansion of the projected component. -/
def projectionOfOrthogonalFamily {ι : Type*} [Fintype ι] (m : Measure X) (w f : X → ℝ)
    (v : ι → X → ℝ) (hw : ∀ i j, PairIntegrable m w (v i) (v j))
    (hf : ∀ i, PairIntegrable m w f (v i))
    (hOrth : ∀ {i j}, i ≠ j → weightedPair m w (v i) (v j) = 0)
    (hNorm : ∀ i, weightedPair m w (v i) (v i) ≠ 0) :
    Projection m w (Submodule.span ℝ (Set.range v)) f := by
  classical
  let c (i : ι) := weightedPair m w f (v i) / weightedPair m w (v i) (v i)
  let projected := ∑ i, c i • v i
  have hMem : projected ∈ Submodule.span ℝ (Set.range v) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i)))
  have hIntProj (j : ι) : PairIntegrable m w projected (v j) :=
    pairIntegrable_finset_sum_left Finset.univ _ fun i _ => pairIntegrable_smul_left (hw i j) (c i)
  have hBasis (j : ι) : weightedPair m w (f - projected) (v j) = 0 := by
    rw [weightedPair_sub_left (hf j) (hIntProj j)]
    unfold projected
    rw [weightedPair_finset_sum_left Finset.univ _ (fun i _ => pairIntegrable_smul_left (hw i j) (c i))]
    simp_rw [weightedPair_smul_left]
    rw [Finset.sum_eq_single j]
    · simp only [c, div_mul_cancel₀ _ (hNorm j), sub_self]
    · intro i _ hi
      rw [hOrth hi, mul_zero]
    · exact fun h => (h (Finset.mem_univ j)).elim
  refine ⟨projected, hMem, fun p hp => ?_⟩
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  rw [weightedPair_comm]
  rw [weightedPair_finset_sum_left Finset.univ _ (fun i _ => pairIntegrable_smul_left
    (pairIntegrable_comm (pairIntegrable_sub_left (hf i) (hIntProj i))) (d i))]
  simp_rw [weightedPair_smul_left, weightedPair_comm m w _ (f - projected), hBasis, mul_zero]
  exact Finset.sum_const_zero

namespace Projection

def residual {m : Measure X} {w f : X → ℝ} {S : Submodule ℝ (X → ℝ)}
    (P : Projection m w S f) : X → ℝ := f - P.component

theorem residual_orthogonal {m : Measure X} {w f : X → ℝ} {S : Submodule ℝ (X → ℝ)}
    (P : Projection m w S f) {p : X → ℝ} (hp : p ∈ S) : weightedPair m w P.residual p = 0 :=
  P.orthogonal p hp

def difference {m : Measure X} {w ref f : X → ℝ} {S : Submodule ℝ (X → ℝ)}
    (P : Projection m w S f) (R : Projection m ref S f) : X → ℝ := P.component - R.component

/-- The input cancels in the difference of remainders. -/
theorem difference_mem {m : Measure X} {w ref f : X → ℝ} {S : Submodule ℝ (X → ℝ)}
    (P : Projection m w S f) (R : Projection m ref S f) : P.difference R ∈ S :=
  S.sub_mem P.mem_space R.mem_space

private theorem difference_eq_residual_sub {m : Measure X} {w ref f : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m w S f) (R : Projection m ref S f) :
    P.difference R = R.residual - P.residual := by
  funext x
  simp only [difference, residual, Pi.sub_apply]
  ring

private theorem residual_eq_sub_difference {m : Measure X} {w ref f : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m w S f) (R : Projection m ref S f) :
    P.residual = R.residual - P.difference R := by
  rw [difference_eq_residual_sub, sub_sub_cancel]

private theorem residual_pairIntegrable {m : Measure X} {w v f : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m v S f)
    (hS : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m w p q)
    (hf : ∀ p ∈ S, PairIntegrable m w f p) {p : X → ℝ} (hp : p ∈ S) :
    PairIntegrable m w P.residual p :=
  pairIntegrable_sub_left (hf p hp) (hS P.component P.mem_space p hp)

private theorem residual_residual_pairIntegrable {m : Measure X} {w u v f g : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m u S f) (R : Projection m v S g)
    (hS : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m w p q)
    (hf : ∀ p ∈ S, PairIntegrable m w f p) (hg : ∀ p ∈ S, PairIntegrable m w g p)
    (hfg : PairIntegrable m w f g) : PairIntegrable m w P.residual R.residual := by
  have hfg' : PairIntegrable m w P.residual g :=
    pairIntegrable_sub_left hfg (pairIntegrable_comm (hg P.component P.mem_space))
  exact pairIntegrable_sub_right hfg' (P.residual_pairIntegrable hS hf R.mem_space)

/-- Pairing with an orthogonal remainder kills the other projected component. -/
theorem residual_pair_residual_eq_input_left {m : Measure X} {w f g : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m w S f) (Q : Projection m w S g)
    (hS : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m w p q)
    (hf : ∀ p ∈ S, PairIntegrable m w f p) (hg : ∀ p ∈ S, PairIntegrable m w g p)
    (hfg : PairIntegrable m w f g) :
    weightedPair m w P.residual Q.residual = weightedPair m w f Q.residual := by
  have hF : PairIntegrable m w f Q.residual :=
    pairIntegrable_sub_right hfg (hf Q.component Q.mem_space)
  have hC := pairIntegrable_comm (Q.residual_pairIntegrable hS hg P.mem_space)
  change weightedPair m w (f - P.component) Q.residual = _
  rw [weightedPair_sub_left hF hC, weightedPair_comm m w P.component,
    Q.residual_orthogonal P.mem_space, sub_zero]

/-- Pairing an input with another component gives the pairing of the
two components. -/
theorem component_pair_eq_input_left {m : Measure X} {w f g : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m w S f) (Q : Projection m w S g)
    (hS : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m w p q)
    (hf : ∀ p ∈ S, PairIntegrable m w f p) :
    weightedPair m w P.component Q.component = weightedPair m w f Q.component := by
  have hQ := P.residual_orthogonal Q.mem_space
  change weightedPair m w (f - P.component) Q.component = 0 at hQ
  rw [weightedPair_sub_left (hf Q.component Q.mem_space)
    (hS P.component P.mem_space Q.component Q.mem_space)] at hQ
  exact (sub_eq_zero.mp hQ).symm

theorem component_pair_eq_sum {m : Measure X} {w f g : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (P : Projection m w S f) (Q : Projection m w S g)
    (hS : ∀ p ∈ S, ∀ q ∈ S, PairIntegrable m w p q)
    (hf : ∀ p ∈ S, PairIntegrable m w f p)
    {ι : Type*} [Fintype ι] (v : ι → X → ℝ) (c : ι → ℝ)
    (hV : ∀ i, v i ∈ S) (hQ : Q.component = ∑ i, c i • v i) :
    weightedPair m w P.component Q.component =
      ∑ i, c i * weightedPair m w f (v i) := by
  rw [P.component_pair_eq_input_left Q hS hf, hQ, weightedPair_comm]
  rw [weightedPair_finset_sum_left _ _ (fun i _ =>
    pairIntegrable_smul_left (pairIntegrable_comm (hf (v i) (hV i))) _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [weightedPair_smul_left, weightedPair_comm m w (v i) f]

end Projection

/-- The absolute difference of the two densities times the squared remainder
defines `A_n` in Lemma 3.6. -/
def errorEnergy (m : Measure X) (w ref r : X → ℝ) : ℝ :=
  weightedPair m (fun x => |w x - ref x|) r r

/-- The pointwise density bound used to compare the projection norms. -/
structure DensityComparison (w ref : X → ℝ) (C : ℝ) : Prop where
  measurable_w : Measurable w
  measurable_ref : Measurable ref
  nonneg_w : ∀ x, 0 ≤ w x
  one_le_const : 1 ≤ C
  abs_sub_le : ∀ x, |w x - ref x| ≤ C * w x

private theorem discrepancy_square_control {m : Measure X} {w ref f : X → ℝ} {C : ℝ}
    (hd : DensityComparison w ref C) (hf : Measurable f) (hInt : PairIntegrable m w f f) :
    PairIntegrable m (fun x => |w x - ref x|) f f ∧
      errorEnergy m w ref f ≤ C * weightedPair m w f f := by
  have hMeas : Measurable (fun x => f x * f x * |w x - ref x|) :=
    (hf.mul hf).mul (continuous_abs.measurable.comp (hd.measurable_w.sub hd.measurable_ref))
  have hDom (x : X) : f x * f x * |w x - ref x| ≤ C * (f x * f x * w x) := by
    calc
      _ ≤ (f x * f x) * (C * w x) := mul_le_mul_of_nonneg_left (hd.abs_sub_le x) (mul_self_nonneg _)
      _ = _ := by ring
  have hIntScaled := hInt.const_mul C
  have hIntDelta : PairIntegrable m (fun x => |w x - ref x|) f f := by
    refine hIntScaled.mono' hMeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_self_nonneg _) (abs_nonneg _))]
    exact hDom x
  refine ⟨hIntDelta, ?_⟩
  have hBound := integral_mono hIntDelta hIntScaled hDom
  rw [integral_const_mul] at hBound
  exact hBound

/-- The difference of the two projection remainders obeys (3.8). -/
theorem difference_square_le {m : Measure X} {w ref f : X → ℝ} {C : ℝ}
    {S : Submodule ℝ (X → ℝ)} (hd : DensityComparison w ref C)
    (hS : MomentSpace m w ref S) (hf : InputMoments m w ref S f)
    (P : Projection m w S f) (R : Projection m ref S f)
    (hA : PairIntegrable m (fun x => |w x - ref x|) R.residual R.residual) :
    weightedPair m w (P.difference R) (P.difference R) ≤ C * errorEnergy m w ref R.residual := by
  let d := P.difference R
  have hdMem : d ∈ S := P.difference_mem R
  have hdMeas : Measurable d := hS.measurable d hdMem
  have hRefMeas : Measurable R.residual := hf.measurable.sub (hS.measurable _ R.mem_space)
  have hdPair := hS.pairs_w d hdMem d hdMem
  obtain ⟨hdInt, hdBound⟩ := discrepancy_square_control hd hdMeas hdPair
  have hEq : weightedPair m w d d = weightedPair m (w - ref) R.residual d := by
    calc
      _ = weightedPair m w (R.residual - P.residual) d := by
        rw [show d = R.residual - P.residual from P.difference_eq_residual_sub R]
      _ = weightedPair m w R.residual d := by
        rw [weightedPair_sub_left (R.residual_pairIntegrable hS.pairs_w hf.pairs_w hdMem)
          (P.residual_pairIntegrable hS.pairs_w hf.pairs_w hdMem), P.residual_orthogonal hdMem, sub_zero]
      _ = _ := by
        rw [weightedPair_sub_density (R.residual_pairIntegrable hS.pairs_w hf.pairs_w hdMem)
          (R.residual_pairIntegrable hS.pairs_ref hf.pairs_ref hdMem), R.residual_orthogonal hdMem, sub_zero]
  let A := errorEnergy m w ref R.residual
  let B := weightedPair m w d d
  let Q := errorEnergy m w ref d
  have hA0 : 0 ≤ A := weightedPair_self_nonneg m (fun _ => abs_nonneg _) _
  have hB0 : 0 ≤ B := weightedPair_self_nonneg m hd.nonneg_w _
  have hQ0 : 0 ≤ Q := weightedPair_self_nonneg m (fun _ => abs_nonneg _) _
  have hCS : B ≤ Real.sqrt A * Real.sqrt Q := by
    have h : |weightedPair m (w - ref) R.residual d| ≤ Real.sqrt A * Real.sqrt Q :=
      abs_weightedPair_le_sqrt_mul_sqrt (hd.measurable_w.sub hd.measurable_ref)
        hRefMeas hdMeas hA hdInt
    rw [← hEq] at h
    exact (le_abs_self B).trans h
  have hSq : B ^ 2 ≤ A * Q := by
    have hs := pow_le_pow_left₀ hB0 hCS 2
    rwa [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hQ0] at hs
  have hSqRight : B ^ 2 ≤ A * (C * B) :=
    hSq.trans (mul_le_mul_of_nonneg_left hdBound hA0)
  change B ≤ C * A
  by_contra! hB
  have hC0 : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hd.one_le_const
  have hBPos : 0 < B := (mul_nonneg hC0 hA0).trans_lt hB
  have hOpp := mul_lt_mul_of_pos_right hB hBPos
  nlinarith only [hSqRight, hOpp]

/-- Exact remainder comparison (3.9). Mixed products of the inputs are
required here because the two full remainder pairings must both exist. -/
theorem remainder_pair_difference {m : Measure X} {w ref f g : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (hS : MomentSpace m w ref S)
    (hf : InputMoments m w ref S f) (hg : InputMoments m w ref S g)
    (Pf : Projection m w S f) (Rf : Projection m ref S f)
    (Pg : Projection m w S g) (Rg : Projection m ref S g)
    (hMixW : PairIntegrable m w f g) (hMixRef : PairIntegrable m ref f g) :
    weightedPair m w Pf.residual Pg.residual - weightedPair m ref Rf.residual Rg.residual =
      weightedPair m (w - ref) Rf.residual Rg.residual -
        weightedPair m w (Pf.difference Rf) (Pg.difference Rg) := by
  let df := Pf.difference Rf
  let dg := Pg.difference Rg
  have hdf : df ∈ S := Pf.difference_mem Rf
  have hdg : dg ∈ S := Pg.difference_mem Rg
  have hPfRg := Pf.residual_residual_pairIntegrable Rg hS.pairs_w hf.pairs_w hg.pairs_w hMixW
  have hRRefW := Rf.residual_residual_pairIntegrable Rg hS.pairs_w hf.pairs_w hg.pairs_w hMixW
  have hRRefRef := Rf.residual_residual_pairIntegrable Rg hS.pairs_ref hf.pairs_ref hg.pairs_ref hMixRef
  have hPfDg := Pf.residual_pairIntegrable hS.pairs_w hf.pairs_w hdg
  have hDfRg := pairIntegrable_comm (Rg.residual_pairIntegrable hS.pairs_w hg.pairs_w hdf)
  have hDiff : weightedPair m w df Rg.residual = weightedPair m w df dg := by
    rw [← sub_eq_zero, ← weightedPair_sub_right hDfRg (hS.pairs_w df hdf dg hdg)]
    rw [show Rg.residual - dg = Pg.residual from (Pg.residual_eq_sub_difference Rg).symm]
    rw [weightedPair_comm]
    exact Pg.residual_orthogonal hdf
  have hW : weightedPair m w Pf.residual Pg.residual =
      weightedPair m w Rf.residual Rg.residual - weightedPair m w df dg := by
    calc
      _ = weightedPair m w Pf.residual Rg.residual := by
        rw [Pg.residual_eq_sub_difference Rg, weightedPair_sub_right hPfRg hPfDg,
          Pf.residual_orthogonal hdg, sub_zero]
      _ = weightedPair m w Rf.residual Rg.residual - weightedPair m w df Rg.residual := by
        rw [Pf.residual_eq_sub_difference Rf, weightedPair_sub_left hRRefW hDfRg]
      _ = _ := by rw [hDiff]
  change weightedPair m w Pf.residual Pg.residual - weightedPair m ref Rf.residual Rg.residual =
    weightedPair m (w - ref) Rf.residual Rg.residual - weightedPair m w df dg
  rw [hW, weightedPair_sub_density hRRefW hRRefRef]
  ring

private theorem pairIntegrable_of_abs_sq {m : Measure X} {w f g : X → ℝ}
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (hF : PairIntegrable m (fun x => |w x|) f f) (hG : PairIntegrable m (fun x => |w x|) g g) :
    PairIntegrable m w f g := by
  have hDom : Integrable (fun x => (1 / 2 : ℝ) * (f x * f x * |w x| + g x * g x * |w x|)) m :=
    (hF.add hG).const_mul _
  refine hDom.mono' ((hf.mul hg).mul hw).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  have hDiag : |f x| * |g x| ≤ (1 / 2 : ℝ) * (f x * f x + g x * g x) := by
    have hSq := sq_nonneg (|f x| - |g x|)
    have hF' : |f x| ^ 2 = f x * f x := by rw [sq_abs, pow_two]
    have hG' : |g x| ^ 2 = g x * g x := by rw [sq_abs, pow_two]
    nlinarith only [hSq, hF', hG']
  calc
    _ ≤ (1 / 2 : ℝ) * (f x * f x + g x * g x) * |w x| :=
      mul_le_mul_of_nonneg_right hDiag (abs_nonneg _)
    _ = _ := by ring

/-- Both terms on the right of (3.9) are integrable and have the claimed
square-root product bounds without assuming that `f*g` is integrable. -/
theorem comparison_terms_bound {m : Measure X} {w ref f g : X → ℝ} {C : ℝ}
    {S : Submodule ℝ (X → ℝ)} (hd : DensityComparison w ref C) (hS : MomentSpace m w ref S)
    (hf : InputMoments m w ref S f) (hg : InputMoments m w ref S g)
    (Pf : Projection m w S f) (Rf : Projection m ref S f)
    (Pg : Projection m w S g) (Rg : Projection m ref S g)
    (hAf : PairIntegrable m (fun x => |w x - ref x|) Rf.residual Rf.residual)
    (hAg : PairIntegrable m (fun x => |w x - ref x|) Rg.residual Rg.residual) :
    let bound := C * Real.sqrt (errorEnergy m w ref Rf.residual) * Real.sqrt (errorEnergy m w ref Rg.residual)
    PairIntegrable m (w - ref) Rf.residual Rg.residual ∧
    PairIntegrable m w (Pf.difference Rf) (Pg.difference Rg) ∧
    |weightedPair m (w - ref) Rf.residual Rg.residual| ≤ bound ∧
    |weightedPair m w (Pf.difference Rf) (Pg.difference Rg)| ≤ bound := by
  dsimp only
  let df := Pf.difference Rf
  let dg := Pg.difference Rg
  let Af := errorEnergy m w ref Rf.residual
  let Ag := errorEnergy m w ref Rg.residual
  have hdf := Pf.difference_mem Rf
  have hdg := Pg.difference_mem Rg
  have hMeeF : Measurable Rf.residual := hf.measurable.sub (hS.measurable _ Rf.mem_space)
  have hMeeG : Measurable Rg.residual := hg.measurable.sub (hS.measurable _ Rg.mem_space)
  have hDeltaMeas : Measurable (w - ref) := hd.measurable_w.sub hd.measurable_ref
  have hDeltaInt : PairIntegrable m (w - ref) Rf.residual Rg.residual :=
    pairIntegrable_of_abs_sq hDeltaMeas hMeeF hMeeG hAf hAg
  refine ⟨hDeltaInt, hS.pairs_w df hdf dg hdg, ?_, ?_⟩
  · calc
      _ ≤ Real.sqrt Af * Real.sqrt Ag :=
        abs_weightedPair_le_sqrt_mul_sqrt hDeltaMeas hMeeF hMeeG hAf hAg
      _ ≤ C * Real.sqrt Af * Real.sqrt Ag := by
        have h := mul_le_mul_of_nonneg_right hd.one_le_const
          (mul_nonneg (Real.sqrt_nonneg Af) (Real.sqrt_nonneg Ag))
        simpa only [one_mul, ← mul_assoc] using h
  · have hAbs : (fun x => |w x|) = w := funext fun x => abs_of_nonneg (hd.nonneg_w x)
    have hF : PairIntegrable m (fun x => |w x|) df df := hAbs.symm ▸ hS.pairs_w df hdf df hdf
    have hG : PairIntegrable m (fun x => |w x|) dg dg := hAbs.symm ▸ hS.pairs_w dg hdg dg hdg
    have hCS := abs_weightedPair_le_sqrt_mul_sqrt hd.measurable_w (hS.measurable df hdf)
      (hS.measurable dg hdg) hF hG
    rw [hAbs] at hCS
    have hFbound := difference_square_le hd hS hf Pf Rf hAf
    have hGbound := difference_square_le hd hS hg Pg Rg hAg
    have hC0 : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hd.one_le_const
    calc
      _ ≤ Real.sqrt (weightedPair m w df df) * Real.sqrt (weightedPair m w dg dg) := hCS
      _ ≤ Real.sqrt (C * Af) * Real.sqrt (C * Ag) :=
        mul_le_mul (Real.sqrt_le_sqrt hFbound) (Real.sqrt_le_sqrt hGbound)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul hC0, Real.sqrt_mul hC0,
          show (√C * √Af) * (√C * √Ag) = (√C * √C) * √Af * √Ag by ring,
          Real.mul_self_sqrt hC0]

theorem abs_remainder_pair_difference_le {m : Measure X} {w ref f g : X → ℝ} {C : ℝ}
    {S : Submodule ℝ (X → ℝ)} (hd : DensityComparison w ref C) (hS : MomentSpace m w ref S)
    (hf : InputMoments m w ref S f) (hg : InputMoments m w ref S g)
    (Pf : Projection m w S f) (Rf : Projection m ref S f)
    (Pg : Projection m w S g) (Rg : Projection m ref S g)
    (hMixW : PairIntegrable m w f g) (hMixRef : PairIntegrable m ref f g)
    (hAf : PairIntegrable m (fun x => |w x - ref x|) Rf.residual Rf.residual)
    (hAg : PairIntegrable m (fun x => |w x - ref x|) Rg.residual Rg.residual) :
    |weightedPair m w Pf.residual Pg.residual - weightedPair m ref Rf.residual Rg.residual| ≤
      2 * C * Real.sqrt (errorEnergy m w ref Rf.residual) * Real.sqrt (errorEnergy m w ref Rg.residual) := by
  rw [remainder_pair_difference hS hf hg Pf Rf Pg Rg hMixW hMixRef]
  obtain ⟨_, _, h₁, h₂⟩ := comparison_terms_bound hd hS hf hg Pf Rf Pg Rg hAf hAg
  exact (abs_sub _ _).trans (by linarith only [h₁, h₂])

/-- Expand the right side of (3.9) when the input product is integrable
only against the density difference. This is the cancellation across the
first freezing pole. -/
theorem comparison_terms_eq_signed_input_sub_components {m : Measure X} {w ref f g : X → ℝ}
    {S : Submodule ℝ (X → ℝ)} (hS : MomentSpace m w ref S)
    (hf : InputMoments m w ref S f) (hg : InputMoments m w ref S g)
    (Pf : Projection m w S f) (Rf : Projection m ref S f)
    (Pg : Projection m w S g) (Rg : Projection m ref S g)
    (hMix : PairIntegrable m (w - ref) f g) :
    weightedPair m (w - ref) Rf.residual Rg.residual -
      weightedPair m w (Pf.difference Rf) (Pg.difference Rg) =
    weightedPair m (w - ref) f g -
      (weightedPair m w Pf.component Pg.component - weightedPair m ref Rf.component Rg.component) := by
  let a := Rf.component
  let b := Rg.component
  let A := Pf.component
  let B := Pg.component
  have ha : a ∈ S := Rf.mem_space
  have hb : b ∈ S := Rg.mem_space
  have hA : A ∈ S := Pf.mem_space
  have hB : B ∈ S := Pg.mem_space
  have hFb := pairIntegrable_sub_density (hf.pairs_w b hb) (hf.pairs_ref b hb)
  have hAg := pairIntegrable_sub_density (pairIntegrable_comm (hg.pairs_w a ha))
    (pairIntegrable_comm (hg.pairs_ref a ha))
  have hAb := pairIntegrable_sub_density (hS.pairs_w a ha b hb) (hS.pairs_ref a ha b hb)
  have hwAg : weightedPair m w a g = weightedPair m w a B := by
    have hx := Pg.residual_orthogonal ha
    change weightedPair m w (g - B) a = 0 at hx
    rw [weightedPair_sub_left (hg.pairs_w a ha) (hS.pairs_w B hB a ha)] at hx
    simpa only [weightedPair_comm m w a] using sub_eq_zero.mp hx
  have hrAg : weightedPair m ref a g = weightedPair m ref a b := by
    have hx := Rg.residual_orthogonal ha
    change weightedPair m ref (g - b) a = 0 at hx
    rw [weightedPair_sub_left (hg.pairs_ref a ha) (hS.pairs_ref b hb a ha)] at hx
    simpa only [weightedPair_comm m ref a] using sub_eq_zero.mp hx
  have hwFb : weightedPair m w f b = weightedPair m w A b := by
    have hx := Pf.residual_orthogonal hb
    change weightedPair m w (f - A) b = 0 at hx
    rw [weightedPair_sub_left (hf.pairs_w b hb) (hS.pairs_w A hA b hb)] at hx
    exact sub_eq_zero.mp hx
  have hrFb : weightedPair m ref f b = weightedPair m ref a b := by
    have hx := Rf.residual_orthogonal hb
    change weightedPair m ref (f - a) b = 0 at hx
    rw [weightedPair_sub_left (hf.pairs_ref b hb) (hS.pairs_ref a ha b hb)] at hx
    exact sub_eq_zero.mp hx
  change weightedPair m (w - ref) (f - a) (g - b) -
    weightedPair m w (A - a) (B - b) = weightedPair m (w - ref) f g -
      (weightedPair m w A B - weightedPair m ref a b)
  rw [weightedPair_sub_left (pairIntegrable_sub_right hMix hFb) (pairIntegrable_sub_right hAg hAb),
    weightedPair_sub_right hMix hFb, weightedPair_sub_right hAg hAb,
    weightedPair_sub_left (pairIntegrable_sub_right (hS.pairs_w A hA B hB) (hS.pairs_w A hA b hb))
      (pairIntegrable_sub_right (hS.pairs_w a ha B hB) (hS.pairs_w a ha b hb)),
    weightedPair_sub_right (hS.pairs_w A hA B hB) (hS.pairs_w A hA b hb),
    weightedPair_sub_right (hS.pairs_w a ha B hB) (hS.pairs_w a ha b hb),
    weightedPair_sub_density (hf.pairs_w b hb) (hf.pairs_ref b hb),
    weightedPair_sub_density (pairIntegrable_comm (hg.pairs_w a ha)) (pairIntegrable_comm (hg.pairs_ref a ha)),
    weightedPair_sub_density (hS.pairs_w a ha b hb) (hS.pairs_ref a ha b hb),
    hwAg, hrAg, hwFb, hrFb]
  ring

end

end SixVertexJams.ProjectionComparison
