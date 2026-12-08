import AggarwalHuang.HeatMomentPencilBorders
import AggarwalHuang.HeatMomentPencilEndpoints
import AggarwalHuang.PolynomialRootCuts

/-!
# Interlacing of the Gaussian half-line moment pencils
-/

namespace AggarwalHuang

open Set Matrix Polynomial
open SixVertexJams.Dyson

noncomputable section

private structure HasPencilRoots {n : ℕ} (p : Polynomial ℝ) (r : Fin n → ℝ) : Prop where
  ordered : StrictMono r
  interior : ∀ i, r i ∈ Ioo (0:ℝ) 1
  eval_zero : ∀ i, p.eval (r i)=0
  sign_at_cut : ∀ i (y : ℝ), y ∈ realRootCut r i → 0 < (-1:ℝ)^i.val*p.eval y
  nodup : p.roots.Nodup
  splits : p.Splits

private theorem exists_pencilRoots_of_sample_signs {n : ℕ} {b : Fin n → ℝ}
    {p : Polynomial ℝ} (hD : p.natDegree ≤ n+1) (hb : StrictMono b)
    (hU : ∀ i, b i ∈ Ioo (0:ℝ) 1)
    (hSign : ∀ i : Fin (n+2), 0 < (-1:ℝ)^i.val*p.eval (unitRootEdges b i)) :
    ∃ a : Fin (n+1) → ℝ, HasPencilRoots p a ∧
      ∀ i, a i.castSucc < b i ∧ b i < a i.succ := by
  have he := strictMono_unitRootEdges hb hU
  obtain ⟨a,ha,hBr,hR,hCut,hNd,hSp⟩ := exists_interlacing_roots_with_cut_signs hD _ he hSign
  have hInt (i : Fin (n+1)) : a i ∈ Ioo (0:ℝ) 1 := by
    have h₀ := he.monotone (Fin.zero_le i.castSucc)
    have h₁ := he.monotone (Fin.le_last i.succ)
    rw [unitRootEdges_zero] at h₀
    rw [unitRootEdges_last] at h₁
    exact ⟨h₀.trans_lt (hBr i).1,(hBr i).2.trans_le h₁⟩
  refine ⟨a,⟨ha,hInt,hR,hCut,hNd,hSp⟩,fun i => ⟨?_,?_⟩⟩
  · simpa using (hBr i.castSucc).2
  · have h := (hBr i.succ).1
    rw [show i.succ.castSucc=i.castSucc.succ from Fin.ext rfl,unitRootEdges_middle] at h
    exact h

private theorem realRootCut_of_interleaving {m : ℕ} {a : Fin (m+1) → ℝ} {b : Fin m → ℝ}
    (ha : StrictMono a) (hI : ∀ i, a i.castSucc < b i ∧ b i < a i.succ) (i : Fin (m+1)) :
    a i ∈ realRootCut b i := by
  constructor
  · intro j hj
    exact (hI j).2.trans_le (ha.monotone (show j.succ ≤ i from hj))
  · intro j hj
    exact (ha.monotone (show i ≤ j.castSucc from hj)).trans_lt (hI j).1

private theorem heatHalflineMomentPolynomial_fin_zero (t s : ℝ) (x : Fin 0 → ℝ) :
    heatHalflineMomentPolynomial t x s = 1 := by
  simp [heatHalflineMomentPolynomial]

private theorem exists_heatPencilRoots_and_prefix {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ∀ m (x : Fin (m+1) → ℝ), StrictMono x →
      ∃ a : Fin (m+1) → ℝ, HasPencilRoots (heatHalflineMomentPolynomial t x s) a ∧
        ∃ b : Fin m → ℝ, HasPencilRoots (heatHalflineMomentPolynomial t (x ∘ Fin.castSucc) s) b ∧
          (∀ i, a i.castSucc < b i ∧ b i < a i.succ) := by
  intro m
  induction m with
  | zero =>
    intro x hx
    let b : Fin 0 → ℝ := Fin.elim0
    have hb : StrictMono b := fun i => Fin.elim0 i
    have hU (i : Fin 0) : b i ∈ Ioo (0:ℝ) 1 := Fin.elim0 i
    have hEnds := heatHalflineMomentPolynomial_endpoints ht hx s
    have hSign (i : Fin 2) : 0 < (-1:ℝ)^i.val*(heatHalflineMomentPolynomial t x s).eval (unitRootEdges b i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.val_last,unitRootEdges_last] using hEnds.2
      · have hj : j=0 := Subsingleton.elim _ _
        subst j
        simpa using hEnds.1
    obtain ⟨a,ha,hInt⟩ := exists_pencilRoots_of_sample_signs
      (natDegree_heatHalflineMomentPolynomial_le t x s) hb hU hSign
    refine ⟨a,ha,b,?_ ,hInt⟩
    rw [heatHalflineMomentPolynomial_fin_zero]
    exact ⟨hb,hU,(fun i => Fin.elim0 i),fun i y _ => by
      have hi : i.val=0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
      simp [hi],by simp,Polynomial.Splits.one⟩
  | succ m ih =>
    intro x hx
    have hx₁ := hx.comp Fin.strictMono_castSucc
    obtain ⟨a,ha,b,hb,hI⟩ := ih _ hx₁
    have hEnds := heatHalflineMomentPolynomial_endpoints ht hx s
    have hMiddle (i : Fin (m+1)) :
        0 < (-1:ℝ)^(i.val+1)*(heatHalflineMomentPolynomial t x s).eval (a i) := by
      have hOld := hb.sign_at_cut i (a i) (realRootCut_of_interleaving ha.ordered hI i)
      change 0 < (-1:ℝ)^i.val*
        (heatHalflineMomentPolynomial t (x ∘ Fin.castSucc ∘ Fin.castSucc) s).eval (a i) at hOld
      have hNe : (heatHalflineMomentPolynomial t (x ∘ Fin.castSucc ∘ Fin.castSucc) s).eval (a i) ≠ 0 :=
        fun h => by rw [h,mul_zero] at hOld; exact (lt_irrefl 0) hOld
      obtain ⟨c,hc,hC⟩ := eval_heatHalflineMomentPolynomial_border ht hx s (a i)
        (ha.interior i) (ha.eval_zero i) hNe
      rw [hC,pow_succ]
      convert mul_pos hc hOld using 1 <;> ring
    have hSign (i : Fin (m+3)) :
        0 < (-1:ℝ)^i.val*(heatHalflineMomentPolynomial t x s).eval (unitRootEdges a i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hEnds.1
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [show (Fin.last (m+1)).succ = Fin.last (m+2) from rfl,unitRootEdges_last,Fin.val_last]
          exact hEnds.2
        · simpa only [Fin.val_succ,Fin.coe_castSucc,unitRootEdges_middle] using hMiddle j
    obtain ⟨r,hr,hR⟩ := exists_pencilRoots_of_sample_signs
      (natDegree_heatHalflineMomentPolynomial_le t x s) ha.ordered ha.interior hSign
    exact ⟨r,hr,a,ha,hR⟩

/-- The half-line moment determinant has only simple real roots, all
strictly between zero and one for distinct initial particles. -/
theorem splits_heatHalflineMomentPolynomial {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) :
    (heatHalflineMomentPolynomial t x s).Splits ∧
      (heatHalflineMomentPolynomial t x s).roots.Nodup := by
  cases n with
  | zero => rw [heatHalflineMomentPolynomial_fin_zero]; exact ⟨Polynomial.Splits.one,by simp⟩
  | succ m =>
    obtain ⟨r,hr,-⟩ := exists_heatPencilRoots_and_prefix ht s m x hx
    exact ⟨hr.splits,hr.nodup⟩

/-- The deformed Dyson half-line count compression has a real split
characteristic polynomial, even though it uses a biorthogonal basis. -/
theorem dysonCountCompression_splits {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) :
    (dysonCountCompression t x s).charpoly.Splits := by
  have h := (splits_heatHalflineMomentPolynomial ht hx s).1
  have hM : (dysonMomentMatrix t x).det ≠ 0 := by
    rw [det_dysonMomentMatrix]
    exact (det_vandermonde_pos hx).ne'
  have hC : C ((-1:ℝ)^n*(dysonMomentMatrix t x).det) ≠ 0 :=
    C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hM)
  rw [heatHalflineMomentPolynomial,Polynomial.splits_mul hC (Matrix.charpoly_monic _).ne_zero] at h
  exact h.2

end
end AggarwalHuang
