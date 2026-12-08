import AggarwalHuang.ExtendedHermiteConvolution
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-coordinate marginals of the extended Hermite determinant

Coordinates may be removed in any order. Each removal contributes the
number of sites still available at that time. The product Gaussian
integral is justified by integrability at each step and positivity.
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

local notation "γ" => gaussianReal 0 1

def hermiteSiteDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s x : ι → ℝ) : ℝ :=
  (Matrix.of fun i j => extendedHermiteKernel n (s i) (x i) (s j) (x j)).det

def siteCount {ι : Type*} [Fintype ι] (s : ι → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i => s i = u).card

theorem measurable_hermiteSiteDet {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (n : ℕ) (s : ι → ℝ) {x : Ω → ι → ℝ}
    (hx : ∀ i, Measurable (fun y => x y i)) :
    Measurable (fun y => hermiteSiteDet n s (x y)) := by
  have h (i j : ι) : Measurable (fun y => extendedHermiteKernel n (s i) (x y i) (s j) (x y j)) := by
    unfold extendedHermiteKernel hermiteTimeProjection mehlerKernel gaussianHermite
      SixVertexJams.Dyson.heatDensity
    split <;> fun_prop
  simp only [hermiteSiteDet,Matrix.det_apply',Matrix.of_apply]
  fun_prop

theorem hermiteSiteDet_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (n : ℕ) (s x : κ → ℝ) :
    hermiteSiteDet n (s ∘ e) (x ∘ e) = hermiteSiteDet n s x := by
  unfold hermiteSiteDet
  exact Matrix.det_submatrix_equiv_self e (Matrix.of fun i j =>
    extendedHermiteKernel n (s i) (x i) (s j) (x j))

private def dropFirstEquiv (ι : Type*) (q : ℕ) :
    ((ι ⊕ Fin q) ⊕ PUnit.{1}) ≃ (ι ⊕ Fin (q+1)) where
  toFun := Sum.elim (Sum.elim Sum.inl (fun j => Sum.inr j.succ)) (fun _ => Sum.inr 0)
  invFun := Sum.elim (fun i => Sum.inl (Sum.inl i))
    (Fin.cases (Sum.inr PUnit.unit) (fun j => Sum.inl (Sum.inr j)))
  left_inv := by
    intro i
    rcases i with (i|i)|i
    · rfl
    · rfl
    · cases i
      rfl
  right_inv := by
    intro i
    rcases i with i|i
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) i

theorem siteCount_eq_sum {ι : Type*} [Fintype ι] (s : ι → ℝ) (u : ℝ) :
    siteCount s u = ∑ i, if s i = u then 1 else 0 := by
  simp [siteCount]

theorem siteCount_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℝ) (t : κ → ℝ) (u : ℝ) :
    siteCount (Sum.elim s t) u = siteCount s u+siteCount t u := by
  simp only [siteCount_eq_sum,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

private theorem siteCount_cons {q : ℕ} (t : Fin (q+1) → ℝ) (u : ℝ) :
    siteCount t u = (if t 0 = u then 1 else 0) + siteCount (fun j : Fin q => t j.succ) u := by
  simp only [siteCount_eq_sum,Fin.sum_univ_succ]

private theorem siteCount_later_succ {q : ℕ} (t : Fin (q+1) → ℝ) (i : Fin q) :
    (Finset.univ.filter fun j : Fin (q+1) => i.succ < j ∧ t j = t i.succ).card =
      (Finset.univ.filter fun j : Fin q => i < j ∧ t j.succ = t i.succ).card := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ,
    Fin.not_lt_zero,false_and,if_false,zero_add,Fin.succ_lt_succ_iff]

private theorem siteCount_later_zero {q : ℕ} (t : Fin (q+1) → ℝ) :
    (Finset.univ.filter fun j : Fin (q+1) => 0 < j ∧ t j = t 0).card =
      siteCount (fun j : Fin q => t j.succ) (t 0) := by
  simp only [siteCount_eq_sum,Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ,
    lt_irrefl,false_and,if_false,zero_add,Fin.succ_pos,true_and]

set_option maxHeartbeats 500000 in
/-- The exact marginal after removing finitely many sites. Each new
site contributes the number of unfilled slots before its insertion,
when the sites are inserted from the last one to the first one. -/
theorem hermiteSiteDet_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s x : ι → ℝ) {q : ℕ} (t : Fin q → ℝ)
    (hCount : ∀ u, siteCount s u+siteCount t u ≤ n)
    (hNonneg : ∀ y, 0 ≤ hermiteSiteDet n (Sum.elim s t) (Sum.elim x y)) :
    let F := fun y => hermiteSiteDet n (Sum.elim s t) (Sum.elim x y)
    let μ := Measure.pi fun _ : Fin q => γ
    Integrable F μ ∧ (∫ y, F y ∂μ) =
      (∏ i : Fin q, ((n:ℝ) - (siteCount s (t i):ℝ) -
        ((Finset.univ.filter fun j : Fin q => i < j ∧ t j = t i).card:ℝ))) *
      hermiteSiteDet n s x := by
  induction q with
  | zero =>
    let e : ι ≃ ι ⊕ Fin 0 :=
      ⟨Sum.inl, Sum.elim id Fin.elim0, fun _ => rfl, by
        intro i
        rcases i with i|i
        · rfl
        · exact i.elim0⟩
    have h (y : Fin 0 → ℝ) :
        hermiteSiteDet n (Sum.elim s t) (Sum.elim x y) = hermiteSiteDet n s x :=
      (hermiteSiteDet_reindex e n (Sum.elim s t) (Sum.elim x y)).symm
    simp_rw [h]
    simp
  | succ q ih =>
    let t' : Fin q → ℝ := fun j => t j.succ
    let u := t 0
    let G := fun y => hermiteSiteDet n (Sum.elim s t') (Sum.elim x y)
    let F := fun y => hermiteSiteDet n (Sum.elim s t) (Sum.elim x y)
    let c : ℝ := (n:ℝ)-(siteCount s u:ℝ)-(siteCount t' u:ℝ)
    let μ := Measure.pi (fun _ : Fin q => γ)
    let μ' := Measure.pi (fun _ : Fin (q+1) => γ)
    have hCount' (v : ℝ) : siteCount s v+siteCount t' v ≤ n := by
      have h := hCount v
      rw [siteCount_cons] at h
      dsimp [t']
      omega
    have hc : 0 < c := by
      have h := hCount u
      rw [siteCount_cons,if_pos rfl] at h
      change siteCount s u + (1+siteCount t' u) ≤ n at h
      have hR : (siteCount s u:ℝ)+(siteCount t' u:ℝ) < n := by
        exact_mod_cast (show siteCount s u+siteCount t' u < n by omega)
      dsimp only [c]
      linarith only [hR]
    have hDelete (y : Fin q → ℝ) :
        Integrable (fun z => F (Fin.cons z y)) γ ∧
        (∫ z, F (Fin.cons z y) ∂γ) = c*G y := by
      have h := extendedHermiteKernel_delete n (Sum.elim s t') (Sum.elim x y) u
      have hE (z : ℝ) : F (Fin.cons z y) =
          hermiteSiteDet n (Sum.elim (Sum.elim s t') (fun (_ : PUnit.{1}) => u))
            (Sum.elim (Sum.elim x y) (fun _ => z)) := by
        let e := dropFirstEquiv ι q
        have hS : (Sum.elim s t) ∘ e =
            Sum.elim (Sum.elim s t') (fun (_ : PUnit.{1}) => u) := by
          funext i; rcases i with (i|i)|i <;> rfl
        have hX : (Sum.elim x (Fin.cons z y)) ∘ e =
            Sum.elim (Sum.elim x y) (fun (_ : PUnit.{1}) => z) := by
          funext i
          rcases i with (i|i)|i
          · rfl
          · change (@Fin.cons q (fun _ => ℝ) z y) i.succ = y i
            rw [Fin.cons_succ]
          · change (@Fin.cons q (fun _ => ℝ) z y) 0 = z
            rw [Fin.cons_zero]
        rw [← hS,← hX,hermiteSiteDet_reindex e]
      have hFn := funext hE
      rw [hFn]
      have hCard := siteCount_sum s t' u
      change (Finset.univ.filter fun j => Sum.elim s t' j = u).card =
        siteCount s u+siteCount t' u at hCard
      simpa only [hermiteSiteDet,hCard,Nat.cast_add,sub_sub,c,G] using h
    have hG (y : Fin q → ℝ) : 0 ≤ G y := by
      have h := integral_nonneg (μ := γ) (f := fun z => F (Fin.cons z y)) (fun z => hNonneg _)
      rw [(hDelete y).2] at h
      exact nonneg_of_mul_nonneg_right h hc
    have hIH := ih t' hCount' hG
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => ℝ) 0).symm
    have hMP : MeasurePreserving e ((γ : Measure ℝ).prod μ) μ' :=
      (measurePreserving_piFinSuccAbove (fun _ => γ) 0).symm
    have he (p : ℝ × (Fin q → ℝ)) : e p = Fin.cons p.1 p.2 := by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    have hFI : Integrable (fun p : ℝ × (Fin q → ℝ) => F (Fin.cons p.1 p.2))
        ((γ : Measure ℝ).prod μ) := by
      apply (integrable_prod_iff' (Measurable.aestronglyMeasurable ?_)).mpr
      · refine ⟨ae_of_all _ fun y => (hDelete y).1,?_⟩
        have hEq (y : Fin q → ℝ) : (∫ z, ‖F (Fin.cons z y)‖ ∂γ) = c*G y := by
          have hNN (z : ℝ) : ‖F (Fin.cons z y)‖ = F (Fin.cons z y) :=
            Real.norm_of_nonneg (hNonneg _)
          simp_rw [hNN]
          exact (hDelete y).2
        simp_rw [hEq]
        exact hIH.1.const_mul _
      · exact measurable_hermiteSiteDet n _ fun i => by
          rcases i with i|i
          · exact measurable_const
          · refine Fin.cases ?_ (fun j => ?_) i
            · simpa only [Sum.elim_inr,Fin.cons_zero] using measurable_fst
            · simpa only [Sum.elim_inr, Fin.cons_succ, Function.comp_def] using
                (measurable_pi_apply j).comp measurable_snd
    change Integrable F μ' ∧ _
    refine ⟨?_,?_⟩
    · rw [← hMP.integrable_comp_emb e.measurableEmbedding]
      simpa only [Function.comp_def,he] using hFI
    · change (∫ y, F y ∂μ') = _
      rw [← hMP.integral_comp']
      simp only [he]
      rw [integral_prod_symm _ hFI]
      simp_rw [(hDelete _).2]
      rw [integral_const_mul,hIH.2,Fin.prod_univ_succ]
      simp only [siteCount_later_zero,siteCount_later_succ,t',u,c,mul_assoc]

end

end AggarwalHuang
