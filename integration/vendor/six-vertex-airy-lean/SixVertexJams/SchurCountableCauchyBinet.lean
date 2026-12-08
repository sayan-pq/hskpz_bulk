import SixVertexJams.DeterminantIntegral
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set

/-!
# Countable Cauchy–Binet on the ordered particle lattice
-/

namespace SixVertexJams.SchurProcess

open Matrix MeasureTheory Set
open scoped BigOperators

noncomputable section

abbrev OrderedLatticeTuple (k : ℕ) := {x : Fin k → ℤ // StrictMono x}

private def tupleImage {k : ℕ} (x : Fin k ↪ ℤ) : Finset ℤ := Finset.univ.image x

private theorem tupleImage_card {k : ℕ} (x : Fin k ↪ ℤ) : (tupleImage x).card = k := by
  rw [tupleImage, Finset.card_image_of_injective _ x.injective]
  simp

private def tupleOrdered {k : ℕ} (x : Fin k ↪ ℤ) : OrderedLatticeTuple k :=
  ⟨fun i => ((tupleImage x).orderIsoOfFin (tupleImage_card x) i).val,
    (fun _ _ h => ((tupleImage x).orderIsoOfFin (tupleImage_card x)).strictMono h)⟩

private def tupleToImage {k : ℕ} (x : Fin k ↪ ℤ) : Fin k ≃ (tupleImage x) :=
  Equiv.ofBijective (fun i => ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by
    constructor
    · intro a b h
      exact x.injective (congrArg Subtype.val h)
    · intro c
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp c.property
      exact ⟨i, Subtype.ext hi⟩)

private def tuplePermutation {k : ℕ} (x : Fin k ↪ ℤ) : Equiv.Perm (Fin k) :=
  (tupleToImage x).trans (((tupleImage x).orderIsoOfFin (tupleImage_card x)).symm.toEquiv)

private theorem tupleOrdered_apply_permutation {k : ℕ} (x : Fin k ↪ ℤ) (i : Fin k) :
    (tupleOrdered x).val (tuplePermutation x i) = x i := by
  let e := (tupleImage x).orderIsoOfFin (tupleImage_card x)
  change ((e (e.symm (tupleToImage x i))) : ℤ) = _
  exact congrArg Subtype.val (e.apply_symm_apply (tupleToImage x i))

private def permuteOrdered {k : ℕ} (y : OrderedLatticeTuple k) (σ : Equiv.Perm (Fin k)) :
    Fin k ↪ ℤ := ⟨y.val ∘ σ, y.property.injective.comp σ.injective⟩

private theorem tupleOrdered_permuteOrdered {k : ℕ} (y : OrderedLatticeTuple k) (σ : Equiv.Perm (Fin k)) :
    tupleOrdered (permuteOrdered y σ) = y := by
  apply Subtype.ext
  have he : tupleImage (permuteOrdered y σ) = Finset.univ.image y.val := by
    ext x
    simp only [tupleImage, Finset.mem_image, Finset.mem_univ, true_and, permuteOrdered,
      Function.Embedding.coeFn_mk, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩⟩
  let e := (tupleImage (permuteOrdered y σ)).orderIsoOfFin (tupleImage_card _)
  let f : Fin k → tupleImage (permuteOrdered y σ) :=
    fun i => ⟨y.val i, by rw [he]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hf : StrictMono f := fun _ _ h => y.property h
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z.val ∈ Finset.univ.image y.val := Eq.mp (congrArg (fun s : Finset ℤ => z.val ∈ s) he) z.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact ⟨i, Subtype.ext hi⟩
  have hE : e = StrictMono.orderIsoOfSurjective f hf hsurj := Subsingleton.elim _ _

  funext i
  exact congrArg (fun g : Fin k ≃o tupleImage (permuteOrdered y σ) => (g i).val) hE

private theorem tuplePermutation_permuteOrdered {k : ℕ} (y : OrderedLatticeTuple k)
    (σ : Equiv.Perm (Fin k)) : tuplePermutation (permuteOrdered y σ) = σ := by
  apply Equiv.ext
  intro i
  apply y.property.injective
  rw [← show (tupleOrdered (permuteOrdered y σ)).val (tuplePermutation (permuteOrdered y σ) i) =
    y.val (tuplePermutation (permuteOrdered y σ) i) by rw [tupleOrdered_permuteOrdered]]
  exact tupleOrdered_apply_permutation (permuteOrdered y σ) i

private def orderedPermutationEquiv (k : ℕ) :
    (Fin k ↪ ℤ) ≃ OrderedLatticeTuple k × Equiv.Perm (Fin k) where
  toFun x := (tupleOrdered x, tuplePermutation x)
  invFun a := permuteOrdered a.1 a.2
  left_inv x := Function.Embedding.ext (tupleOrdered_apply_permutation x)
  right_inv a := Prod.ext (tupleOrdered_permuteOrdered a.1 a.2) (tuplePermutation_permuteOrdered a.1 a.2)

private theorem count_pi_lattice (k : ℕ) :
    Measure.pi (fun _ : Fin k => Measure.count (α := ℤ)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  nth_rewrite 1 [show ({x} : Set (Fin k → ℤ)) = univ.pi (fun i => {x i}) by ext y; simp [funext_iff]]
  rw [Measure.pi_pi]
  simp

private theorem countable_tuple_det_mul {k : ℕ} (F G : Fin k → ℤ → ℝ)
    (h : ∀ i j, Summable fun z => ‖F i z * G j z‖) :
    let v (x : Fin k → ℤ) := (Matrix.of fun i j => F i (x j)).det *
      (Matrix.of fun i j => G i (x j)).det
    Summable (fun x => ‖v x‖) ∧ (∑' x, v x) = (k.factorial : ℝ) *
      (Matrix.of fun i j => ∑' z, F i z * G j z).det := by
  dsimp only
  have hInt (i j : Fin k) : Integrable (fun z => F i z * G j z) Measure.count :=
    integrable_count_iff.mpr (h i j)
  have hi := Dyson.integrable_evalDet_mul_evalDet F G Measure.count hInt
  have he := Dyson.integral_evalDet_mul_evalDet F G Measure.count hInt
  rw [count_pi_lattice] at hi he
  have hconst (z : ℤ) : (Measure.count (α := ℤ)).real {z} = 1 := by simp
  have hprod (z : Fin k → ℤ) : (Measure.count (α := Fin k → ℤ)).real {z} = 1 := by simp
  rw [integral_countable' hi] at he
  simp_rw [hprod, one_smul, Fintype.card_fin] at he
  simp_rw [integral_countable' (hInt _ _), hconst, one_smul] at he
  exact ⟨integrable_count_iff.mp hi, he⟩

/-- Countable Andreief identity indexed by ordered tuples. Absolute
summability of the one-particle pairings controls all permutations. -/
theorem det_countableTransfer_eq_tsum_ordered {k : ℕ} (F G : Fin k → ℤ → ℝ)
    (h : ∀ i j, Summable fun z => ‖F i z * G j z‖) :
    let v (x : Fin k → ℤ) := (Matrix.of fun i j => F i (x j)).det *
      (Matrix.of fun i j => G i (x j)).det
    Summable (fun x : OrderedLatticeTuple k => ‖v x.val‖) ∧
      (Matrix.of fun i j => ∑' z, F i z * G j z).det =
      ∑' x : OrderedLatticeTuple k, v x.val := by
  let v (x : Fin k → ℤ) := (Matrix.of fun i j => F i (x j)).det *
    (Matrix.of fun i j => G i (x j)).det
  change Summable (fun x : OrderedLatticeTuple k => ‖v x.val‖) ∧ _
  have hbase := countable_tuple_det_mul F G h
  change Summable (fun x => ‖v x‖) ∧ (∑' x, v x) = _ at hbase
  have hZero (x : Fin k → ℤ) (hx : ¬ Function.Injective x) : v x = 0 := by
    unfold Function.Injective at hx
    push_neg at hx
    obtain ⟨i,j,he,hne⟩ := hx
    unfold v
    rw [Matrix.det_zero_of_column_eq hne (fun u => congrArg (F u) he), zero_mul]
  let S : Set (Fin k → ℤ) := {x | Function.Injective x}
  let e : S ≃ (Fin k ↪ ℤ) :=
    ⟨fun x => ⟨x.val,x.property⟩, fun x => ⟨x,x.injective⟩, fun _ => rfl, fun _ => rfl⟩
  let E := e.trans (orderedPermutationEquiv k)
  have hV (y : OrderedLatticeTuple k) (σ : Equiv.Perm (Fin k)) :
      v (y.val ∘ σ) = v y.val := by
    have hF := Matrix.det_permute' σ (Matrix.of fun i j => F i (y.val j))
    have hG := Matrix.det_permute' σ (Matrix.of fun i j => G i (y.val j))
    change (Matrix.of fun i j => F i (y.val (σ j))).det = _ at hF
    change (Matrix.of fun i j => G i (y.val (σ j))).det = _ at hG
    unfold v
    simp only [Function.comp_apply, hF, hG]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hh : (∑' x, v x) = ∑' y : OrderedLatticeTuple k × Equiv.Perm (Fin k), v y.1.val := by
    rw [← tsum_subtype_eq_of_support_subset (s := S) (fun x hx => by
      by_contra h'
      exact hx (hZero x h'))]
    rw [← E.symm.tsum_eq]
    exact tsum_congr fun y => hV y.1 y.2
  have hSub : Summable (fun y : OrderedLatticeTuple k × Equiv.Perm (Fin k) => v y.1.val) := by
    have h := hbase.1.of_norm.subtype S
    have hp := E.symm.summable_iff.mpr h
    exact hp.congr fun y => hV y.1 y.2
  have hAll : Summable (fun x : OrderedLatticeTuple k => ‖v x.val‖) :=
    hbase.1.subtype {x | StrictMono x}
  refine ⟨hAll, ?_⟩
  have h := hbase.2
  rw [hh, hSub.tsum_prod] at h
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, tsum_mul_left] at h
  exact (mul_left_cancel₀ (by positivity : (k.factorial : ℝ) ≠ 0) h).symm

end

end SixVertexJams.SchurProcess
