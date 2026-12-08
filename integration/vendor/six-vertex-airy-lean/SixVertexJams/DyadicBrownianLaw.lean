import SixVertexJams.DyadicBrownianGeometry
import SixVertexJams.BrownianGaussianTools
import Mathlib.Probability.Independence.InfinitePi

/-!
# Gaussian law of dyadic increments

The parent increment is split into two halves with opposite independent
variance corrections. The two-child variance identity proves the Gaussian
law of every finite linear combination of the dyadic increments.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

abbrev NoiseIndex := Option (Σ n : ℕ, Fin (2 ^ n))
abbrev NoiseSpace := NoiseIndex → ℝ

def normalProduct : Measure NoiseSpace := Measure.infinitePi (fun _ : NoiseIndex => gaussianReal 0 1)

instance : IsProbabilityMeasure normalProduct := by
  unfold normalProduct
  infer_instance

theorem measurable_noise_coordinate (i : NoiseIndex) : Measurable (fun ω : NoiseSpace => ω i) :=
  measurable_pi_apply i

theorem noise_coordinate_law (i : NoiseIndex) :
    normalProduct.map (fun ω : NoiseSpace => ω i) = gaussianReal 0 1 :=
  (measurePreserving_eval_infinitePi (fun _ : NoiseIndex => gaussianReal 0 1) i).map_eq

theorem independent_noise_coordinates :
    iIndepFun (fun i (ω : NoiseSpace) => ω i) normalProduct :=
  iIndepFun_infinitePi (P := fun _ : NoiseIndex => gaussianReal 0 1)
    (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

def freshIndex (n : ℕ) : Fin (2 ^ n) ↪ NoiseIndex where
  toFun j := some ⟨n, j⟩
  inj' := by intro a b h; simpa using h

def freshLayer (n : ℕ) : Finset NoiseIndex := Finset.univ.map (freshIndex n)

theorem freshIndex_mem_layer (n : ℕ) (j : Fin (2 ^ n)) : freshIndex n j ∈ freshLayer n :=
  Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

def noiseHistory : ℕ → Finset NoiseIndex
  | 0 => {none}
  | n + 1 => noiseHistory n ∪ freshLayer n

def noiseDepth : NoiseIndex → ℕ
  | none => 0
  | some i => i.1 + 1

theorem noiseDepth_le_of_mem_history {n : ℕ} {i : NoiseIndex} (hi : i ∈ noiseHistory n) :
    noiseDepth i ≤ n := by
  induction n with
  | zero =>
    have he : i = none := Finset.mem_singleton.mp hi
    simp [he, noiseDepth]
  | succ n hn =>
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hn hi).trans (Nat.le_succ _)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact le_refl _

theorem history_disjoint_freshLayer (n : ℕ) : Disjoint (noiseHistory n) (freshLayer n) := by
  apply Finset.disjoint_left.mpr
  intro i hi hf
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hf
  exact Nat.not_succ_le_self n (noiseDepth_le_of_mem_history hi)

def dyadicVariance (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
def splitAmplitude (n : ℕ) : ℝ := Real.sqrt (dyadicVariance n)

theorem dyadicVariance_nonneg (n : ℕ) : 0 ≤ dyadicVariance n := by
  unfold dyadicVariance
  positivity

theorem sq_splitAmplitude (n : ℕ) : splitAmplitude n ^ 2 = dyadicVariance n :=
  Real.sq_sqrt (dyadicVariance_nonneg n)

def dyadicIncrement : (n : ℕ) → Fin (2 ^ n) → NoiseSpace → ℝ
  | 0, _, ω => ω none
  | n + 1, i, ω =>
    let p := (dyadicChildren n).symm i
    let s : ℝ := if p.2 = 0 then 1 else -1
    (dyadicIncrement n p.1 ω + s * splitAmplitude n * ω (freshIndex n p.1)) / 2

theorem dyadicIncrement_child (n : ℕ) (k : Fin (2 ^ n)) (j : Fin 2) (ω : NoiseSpace) :
    dyadicIncrement (n + 1) (dyadicChildren n (k, j)) ω =
      (dyadicIncrement n k ω + (if j = 0 then (1 : ℝ) else -1) *
        splitAmplitude n * ω (freshIndex n k)) / 2 := by
  rw [dyadicIncrement, Equiv.symm_apply_apply]

theorem measurable_dyadicIncrement (n : ℕ) (j : Fin (2 ^ n)) :
    Measurable (dyadicIncrement n j) := by
  induction n with
  | zero => exact measurable_noise_coordinate _
  | succ n ih =>
    change Measurable (fun ω => (dyadicIncrement n ((dyadicChildren n).symm j).1 ω +
      (if ((dyadicChildren n).symm j).2 = 0 then (1 : ℝ) else -1) * splitAmplitude n *
        ω (freshIndex n ((dyadicChildren n).symm j).1)) / 2)
    exact ((ih _).add (measurable_const.mul (measurable_noise_coordinate _))).div_const 2

theorem dyadicIncrement_history_congr (n : ℕ) (j : Fin (2 ^ n)) {ω η : NoiseSpace}
    (he : ∀ i ∈ noiseHistory n, ω i = η i) : dyadicIncrement n j ω = dyadicIncrement n j η := by
  induction n with
  | zero => exact he none (Finset.mem_singleton_self _)
  | succ n ih =>
    rw [← Equiv.apply_symm_apply (dyadicChildren n) j]
    obtain ⟨k, a⟩ := (dyadicChildren n).symm j
    rw [dyadicIncrement_child, dyadicIncrement_child,
      ih k (fun i hi => he i (Finset.mem_union_left _ hi)),
      he (freshIndex n k) (Finset.mem_union_right _ (freshIndex_mem_layer n k))]

def incrementCombination (n : ℕ) (a : Fin (2 ^ n) → ℝ) (ω : NoiseSpace) : ℝ :=
  ∑ j, a j * dyadicIncrement n j ω

theorem measurable_incrementCombination (n : ℕ) (a : Fin (2 ^ n) → ℝ) :
    Measurable (incrementCombination n a) := by
  exact Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul (measurable_dyadicIncrement n j))

def freshCombination (n : ℕ) (a : Fin (2 ^ n) → ℝ) (ω : NoiseSpace) : ℝ :=
  ∑ j, a j * ω (freshIndex n j)

private def finiteExtension (S : Finset NoiseIndex) (ω : S → ℝ) : NoiseSpace :=
  fun i => if hi : i ∈ S then ω ⟨i, hi⟩ else 0

private theorem measurable_finiteExtension (S : Finset NoiseIndex) :
    Measurable (finiteExtension S) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ S
  · simp only [finiteExtension, dif_pos hi]
    exact measurable_pi_apply _
  · simp only [finiteExtension, dif_neg hi]
    exact measurable_const

theorem indep_increment_freshCombination (n : ℕ) (a b : Fin (2 ^ n) → ℝ) :
    IndepFun (incrementCombination n a) (freshCombination n b) normalProduct := by
  let S := noiseHistory n
  let T := freshLayer n
  have h := iIndepFun.indepFun_finset S T (history_disjoint_freshLayer n)
    independent_noise_coordinates measurable_noise_coordinate
  let F (v : S → ℝ) := incrementCombination n a (finiteExtension S v)
  let G (v : T → ℝ) := ∑ j : Fin (2 ^ n), b j * v ⟨freshIndex n j, freshIndex_mem_layer n j⟩
  have hmF : Measurable F := (measurable_incrementCombination n a).comp (measurable_finiteExtension S)
  have hmG : Measurable G :=
    Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _))
  have hFG := h.comp hmF hmG
  have hF : (F ∘ fun (ω : NoiseSpace) (i : S) => ω i) = incrementCombination n a := by
    funext ω
    change incrementCombination n a (finiteExtension S (fun i => ω i)) = incrementCombination n a ω
    unfold incrementCombination
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun z => a j * z)
    apply dyadicIncrement_history_congr
    intro i hi
    have hi' : i ∈ S := hi
    simp only [finiteExtension, dif_pos hi']
  have hG : (G ∘ fun (ω : NoiseSpace) (i : T) => ω i) = freshCombination n b := rfl
  rw [hF, hG] at hFG
  exact hFG

theorem freshCombination_gaussian (n : ℕ) (a : Fin (2 ^ n) → ℝ) :
    normalProduct.map (freshCombination n a) = gaussianReal 0 (∑ j, (a j ^ 2).toNNReal) :=
  gaussianReal_sum_independent
    (independent_noise_coordinates.precomp (freshIndex n).injective)
    (fun _ => measurable_noise_coordinate _) (fun _ => noise_coordinate_law _) a Finset.univ

def childAverage (n : ℕ) (a : Fin (2 ^ (n + 1)) → ℝ) (j : Fin (2 ^ n)) : ℝ :=
  (a (dyadicChildren n (j, 0)) + a (dyadicChildren n (j, 1))) / 2

def childDifference (n : ℕ) (a : Fin (2 ^ (n + 1)) → ℝ) (j : Fin (2 ^ n)) : ℝ :=
  splitAmplitude n * (a (dyadicChildren n (j, 0)) - a (dyadicChildren n (j, 1))) / 2

theorem incrementCombination_succ (n : ℕ) (a : Fin (2 ^ (n + 1)) → ℝ) :
    incrementCombination (n + 1) a =
      incrementCombination n (childAverage n a) + freshCombination n (childDifference n a) := by
  funext ω
  unfold incrementCombination freshCombination
  rw [Pi.add_apply, ← Finset.sum_add_distrib, ← (dyadicChildren n).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [dyadicIncrement_child, h, if_false, if_true, eq_self]
  dsimp only [childAverage, childDifference]
  ring


private theorem dyadic_split_variance (n : ℕ) (a : Fin (2 ^ (n + 1)) → ℝ) :
    (dyadicVariance n * ∑ j, childAverage n a j ^ 2).toNNReal +
      (∑ j, (childDifference n a j ^ 2).toNNReal) =
    (dyadicVariance (n + 1) * ∑ j, a j ^ 2).toNNReal := by
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (mul_nonneg (dyadicVariance_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  have hsum : (∑ j, a j ^ 2) = ∑ j : Fin (2 ^ n),
      (a (dyadicChildren n (j, 0)) ^ 2 + a (dyadicChildren n (j, 1)) ^ 2) := by
    calc
      _ = ∑ j : Fin (2 ^ n) × Fin 2, a (dyadicChildren n j) ^ 2 :=
        ((dyadicChildren n).sum_comp (fun j => a j ^ 2)).symm
      _ = _ := by simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hdif : childDifference n a j ^ 2 = dyadicVariance n *
      (a (dyadicChildren n (j, 0)) - a (dyadicChildren n (j, 1))) ^ 2 / 4 := by
    unfold childDifference
    rw [div_pow, mul_pow, sq_splitAmplitude]
    norm_num
  have hd : dyadicVariance (n + 1) = dyadicVariance n / 2 := by
    unfold dyadicVariance
    rw [pow_succ]
    ring
  rw [hdif, childAverage, hd]
  ring

/-- Every linear form in the dyadic increments is Gaussian with the
variance of independent increments of length (2^{-n}). -/
theorem incrementCombination_gaussian (n : ℕ) (a : Fin (2 ^ n) → ℝ) :
    normalProduct.map (incrementCombination n a) =
      gaussianReal 0 (dyadicVariance n * ∑ j, a j ^ 2).toNNReal := by
  induction n with
  | zero =>
    let j : Fin (2 ^ (0 : ℕ)) := 0
    have he : incrementCombination 0 a = fun ω => a j * ω none := by
      funext ω
      simp [incrementCombination, dyadicIncrement, j]
    rw [he]
    have hM : Measurable (fun t : ℝ => a j * t) := measurable_const.mul measurable_id
    change normalProduct.map ((fun t => a j * t) ∘ (fun ω : NoiseSpace => ω none)) = _
    rw [← Measure.map_map hM (measurable_noise_coordinate _), noise_coordinate_law,
      gaussianReal_map_const_mul]
    simp [dyadicVariance, j]
    congr 1
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg (a j))).symm
  | succ n hn =>
    rw [incrementCombination_succ,
      gaussianReal_add_gaussianReal_of_indepFun (indep_increment_freshCombination n _ _)
        ⟨(measurable_incrementCombination _ _).aemeasurable,hn _⟩
        ⟨(by unfold freshCombination; fun_prop : Measurable (freshCombination n _)).aemeasurable,
          freshCombination_gaussian n _⟩, zero_add, dyadic_split_variance]

end

end SixVertexJams.Brownian
