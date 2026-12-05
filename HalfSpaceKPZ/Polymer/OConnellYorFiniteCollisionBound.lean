module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonPrefixDomination
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutOccupation

/-! # Finite cylinder collision estimate from one-step occupation bounds -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal Classical

namespace HalfSpaceKPZ.Polymer

private def finiteTransitionProduct {S : Type*} : (n : ℕ) → (Fin n → S → S → ℝ) → S → (Fin n → S) → ℝ
  | 0, _, _, _ => 1
  | n+1, K, a, c => K 0 a (c 0)*finiteTransitionProduct n (K ∘ Fin.succ) (c 0) (c ∘ Fin.succ)

private theorem finiteTransitionProduct_eq {S : Type*} {n : ℕ}
    (K : Fin (n+1) → S → S → ℝ) (a : S) (c : Fin (n+1) → S) :
    finiteTransitionProduct (n+1) K a c =
      K 0 a (c 0)*∏ j : Fin n, K j.succ (c j.castSucc) (c j.succ) := by
  induction n generalizing a with
  | zero => simp [finiteTransitionProduct]
  | succ n ih =>
    rw [finiteTransitionProduct,ih,Fin.prod_univ_succ]
    simp only [Function.comp_apply,Fin.succ_castSucc,Fin.castSucc_zero]

private theorem sum_finiteTransitionProduct_le {S : Type*} [Fintype S] {n : ℕ}
    (K : Fin n → S → S → ℝ) (B : Fin n → ℝ) (a : S) (hK : ∀ j x y, 0 ≤ K j x y)
    (hB : ∀ j, 0 ≤ B j) (hRow : ∀ j x, (∑ y, K j x y) ≤ B j) :
    ∑ c : Fin n → S, finiteTransitionProduct n K a c ≤ ∏ j : Fin n, B j := by
  induction n generalizing a with
  | zero => simp [finiteTransitionProduct]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ S)
    have hSwap : (∑ c : Fin (n+1) → S, finiteTransitionProduct (n+1) K a c) =
        ∑ p : S × (Fin n → S), K 0 a p.1*finiteTransitionProduct n (K ∘ Fin.succ) p.1 p.2 := by
      apply Fintype.sum_equiv e.symm
      intro c
      rfl
    rw [hSwap,Fintype.sum_prod_type,Fin.prod_univ_succ]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ d : S, K 0 a d * (∏ j : Fin n, B j.succ) := by
        apply sum_le_sum
        intro d _
        exact mul_le_mul_of_nonneg_left (ih (K ∘ Fin.succ) (B ∘ Fin.succ) d
          (fun j ↦ hK j.succ) (fun j ↦ hB j.succ) (fun j ↦ hRow j.succ)) (hK 0 a d)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hRow 0 a) (prod_nonneg (fun j _ ↦ hB j.succ))

/-- The product of nonnegative cut observables under the finite restriction
of the unpinned transition is bounded by the product of row estimates. -/
theorem sum_oyPoissonDysonCylinder_weight_le {m r L : ℕ} (rate : ℝ≥0)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) (h₀ : 0 ≤ q 0)
    (a : ↥(oyBoundedConfigurations m L))
    (F : Fin (r+1) → ↥(oyBoundedConfigurations m L) → ℝ) (B : ℝ → ℝ)
    (hF : ∀ j b, 0 ≤ F j b) (hB : ∀ d, 0 ≤ B d)
    (hRow : ∀ d, 0 ≤ d → ∀ j (c : ↥(oyBoundedConfigurations m L)),
      (∑ b : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d c.val b.val * F j b) ≤ B d) :
    (∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      oyPoissonDysonCylinderMass rate q a.val (fun j ↦ (c j).val) * ∏ j, F j (c j)) ≤
      B (q 0) * ∏ j : Fin r, B (q j.succ-q j.castSucc) := by
  let S := ↥(oyBoundedConfigurations m L)
  let δ : Fin (r+1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (q 0) (fun j ↦ q j.succ-q j.castSucc)
  have hδ (j : Fin (r+1)) : 0 ≤ δ j := by
    refine Fin.cases h₀ (fun j ↦ ?_) j
    exact sub_nonneg.mpr (hq j.castSucc_le_succ)
  let K (j : Fin (r+1)) (c b : S) := oyPoissonDysonTransition rate (δ j) c.val b.val * F j b
  have hK (j : Fin (r+1)) (c b : S) : 0 ≤ K j c b :=
    mul_nonneg (oyPoissonDysonTransition_nonneg rate (hδ j) c.val b.val) (hF j b)
  have h := sum_finiteTransitionProduct_le K (B ∘ δ) a hK (fun j ↦ hB (δ j))
    (fun j c ↦ hRow _ (hδ j) j c)
  rw [Fin.prod_univ_succ] at h
  refine le_trans ?_ h
  apply le_of_eq
  apply sum_congr rfl
  intro c _
  rw [finiteTransitionProduct_eq,oyPoissonDysonCylinderMass]
  simp only [K,δ,Fin.cons_zero,Fin.cons_succ,prod_mul_distrib,Fin.prod_univ_succ]
  ring

/-- A site occupation bound for one transition and a mass bound for the
other imply the conditional one-step collision bound. -/
theorem sum_pair_collision_le {m L : ℕ} (rate : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (a b : ↥(oyBoundedConfigurations m L))
    (hMass : ∑ c : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d a.val c.val ≤ 1)
    (hSite : ∀ i : ℕ,
      (∑ e : ↥(oyBoundedConfigurations m L),
        oyPoissonDysonTransition rate d b.val e.val * (∑ j : Fin m, if i = e.val.level j then 1 else 0)) ≤ B) :
    (∑ c : ↥(oyBoundedConfigurations m L), ∑ e : ↥(oyBoundedConfigurations m L),
      oyPoissonDysonTransition rate d a.val c.val * oyPoissonDysonTransition rate d b.val e.val *
        oyParticleCollisionMultiplicity c.val e.val) ≤ (m:ℝ)*B := by
  let S := ↥(oyBoundedConfigurations m L)
  let F (c : S) := oyPoissonDysonTransition rate d a.val c.val
  let G (e : S) := oyPoissonDysonTransition rate d b.val e.val
  have hF (c : S) : 0 ≤ F c := oyPoissonDysonTransition_nonneg rate hd a.val c.val
  have hInner (c : S) : (∑ e : S, G e * oyParticleCollisionMultiplicity c.val e.val) ≤ (m:ℝ)*B := by
    simp only [oyParticleCollisionMultiplicity,Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset S)) (t := (univ : Finset (Fin m)))]
    have hTerm (i : Fin m) : (∑ e : S, ∑ j : Fin m, G e *
        (if c.val.level i = e.val.level j then (1:ℝ) else 0)) ≤ B := by
      simpa only [Finset.mul_sum, G] using hSite (c.val.level i)
    exact (Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq
      (by rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  change (∑ c : S, ∑ e : S, F c * G e * oyParticleCollisionMultiplicity c.val e.val) ≤ _
  simp_rw [mul_assoc,← Finset.mul_sum]
  calc
    _ ≤ ∑ c : S, F c*((m:ℝ)*B) := sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hInner c) (hF c)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hMass

/-- Given the uniform unpinned site estimate, the product of the collision
counts under two independent unpinned systems is bounded by a product
over the consecutive time gaps. All sums range over the same finite
configuration box. -/
theorem sum_oyPoissonDysonCylinder_collisionProduct_le {m r L : ℕ} (rate : ℝ≥0)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) (h₀ : 0 ≤ q 0)
    (a : ↥(oyBoundedConfigurations m L)) (B : ℝ → ℝ) (hB : ∀ d, 0 ≤ B d)
    (hMass : ∀ d, 0 ≤ d → ∀ c : ↥(oyBoundedConfigurations m L),
      ∑ e : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d c.val e.val ≤ 1)
    (hSite : ∀ d, 0 ≤ d → ∀ (c : ↥(oyBoundedConfigurations m L)) (i : ℕ),
      (∑ e : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d c.val e.val *
        (∑ j : Fin m, if i = e.val.level j then 1 else 0)) ≤ B d) :
    (∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L), ∑ d : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      oyPoissonDysonCylinderMass rate q a.val (fun j ↦ (c j).val) *
        oyPoissonDysonCylinderMass rate q a.val (fun j ↦ (d j).val) *
          (∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val)) ≤
      ((m:ℝ)*B (q 0)) * ∏ j : Fin r, (m:ℝ)*B (q j.succ-q j.castSucc) := by
  let S := ↥(oyBoundedConfigurations m L)
  let δ : Fin (r+1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (q 0) (fun j ↦ q j.succ-q j.castSucc)
  have hδ (j : Fin (r+1)) : 0 ≤ δ j := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact h₀
    · exact sub_nonneg.mpr (hq j.castSucc_le_succ)
  let K (j : Fin (r+1)) (a b : S × S) :=
    oyPoissonDysonTransition rate (δ j) a.1.val b.1.val *
      oyPoissonDysonTransition rate (δ j) a.2.val b.2.val *
        oyParticleCollisionMultiplicity b.1.val b.2.val
  have hK (j : Fin (r+1)) (a b : S × S) : 0 ≤ K j a b :=
    mul_nonneg (mul_nonneg (oyPoissonDysonTransition_nonneg rate (hδ j) _ _)
      (oyPoissonDysonTransition_nonneg rate (hδ j) _ _)) (oyParticleCollisionMultiplicity_nonneg _ _)
  have hSum (j : Fin (r+1)) (a : S × S) : (∑ b, K j a b) ≤ (m:ℝ)*B (δ j) := by
    rw [Fintype.sum_prod_type]
    exact sum_pair_collision_le rate (hδ j) _ (hB _) a.1 a.2
      (hMass _ (hδ j) a.1) (hSite _ (hδ j) a.2)
  have hm := sum_finiteTransitionProduct_le K (fun j ↦ (m:ℝ)*B (δ j)) (a,a) hK
    (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hB _)) hSum
  rw [Fin.prod_univ_succ] at hm
  refine le_trans ?_ hm
  let F (p : (Fin (r+1) → S) × (Fin (r+1) → S)) :=
    oyPoissonDysonCylinderMass rate q a.val (fun j ↦ (p.1 j).val) *
      oyPoissonDysonCylinderMass rate q a.val (fun j ↦ (p.2 j).val) *
      (∏ j, oyParticleCollisionMultiplicity (p.1 j).val (p.2 j).val)
  change (∑ c : Fin (r+1) → S, ∑ d : Fin (r+1) → S, F (c,d)) ≤ _
  rw [← Fintype.sum_prod_type F]
  let e : ((Fin (r+1) → S) × (Fin (r+1) → S)) ≃ (Fin (r+1) → S × S) :=
    { toFun := fun p j ↦ (p.1 j,p.2 j)
      invFun := fun p ↦ (fun j ↦ (p j).1,fun j ↦ (p j).2)
      left_inv := fun p ↦ by cases p; rfl
      right_inv := fun p ↦ by funext j; exact Prod.eta _ }
  apply le_of_eq
  apply Fintype.sum_equiv e
  intro p
  dsimp only [F]
  rw [finiteTransitionProduct_eq,oyPoissonDysonCylinderMass,oyPoissonDysonCylinderMass]
  simp only [K,δ,e,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,prod_mul_distrib,Fin.prod_univ_succ]
  ring


theorem oyPoissonBridgeCylinderMass_nonneg {m r : ℕ} (rate : ℝ≥0)
    (q : Fin (r+1) → ℝ) {t : ℝ} (a b : OYParticleConfiguration m) (c : Fin (r+1) → OYParticleConfiguration m)
    (hq : Monotone q) (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t) :
    0 ≤ oyPoissonNonintersectingBridgeCylinderMass rate q t a b c := by
  have ht : 0 ≤ t := (h₀.trans (hq (Fin.zero_le _))).trans hT
  unfold oyPoissonNonintersectingBridgeCylinderMass
  refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
  · simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate h₀ a (c 0)
  · exact prod_nonneg (fun j _ ↦ oyPoissonNonintersectingTransition_nonneg rate
      (hq j.castSucc_le_succ) (c j.castSucc) (c j.succ))
  · exact oyPoissonNonintersectingTransition_nonneg rate hT (c (Fin.last r)) b
  · simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate ht a b

private theorem oyPoissonDysonCylinderMass_nonneg {m r : ℕ} (rate : ℝ≥0)
    (q : Fin (r+1) → ℝ) (a : OYParticleConfiguration m) (c : Fin (r+1) → OYParticleConfiguration m)
    (hq : Monotone q) (h₀ : 0 ≤ q 0) :
    0 ≤ oyPoissonDysonCylinderMass rate q a c := by
  unfold oyPoissonDysonCylinderMass
  exact mul_nonneg (oyPoissonDysonTransition_nonneg rate h₀ _ _)
    (prod_nonneg (fun j _ ↦ oyPoissonDysonTransition_nonneg rate (sub_nonneg.mpr (hq j.castSucc_le_succ)) _ _))

/-- A uniform unpinned site bound controls all first-half collision
cylinders of two independent bridges with consecutive pins. The constant
from the pinned endpoint appears only once per replica. -/
theorem eventually_sum_oyPoissonBridgeCylinder_collisionProduct_prefix_le
    {m : ℕ} {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let S := ↥(oyBoundedConfigurations m (k N+(m-1)))
      let rate := (N:ℝ≥0)
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m (k N)
      ∀ (r : ℕ) (q : Fin (r+1) → ℝ), Monotone q → 0 ≤ q 0 → q (Fin.last r) ≤ t/2 →
        ∀ (B : ℝ → ℝ), (∀ d, 0 ≤ B d) →
          (∀ d, 0 ≤ d → ∀ c : S, ∑ e : S, oyPoissonDysonTransition rate d c.val e.val ≤ 1) →
          (∀ d, 0 ≤ d → ∀ (c : S) (i : ℕ),
            (∑ e : S, oyPoissonDysonTransition rate d c.val e.val *
              (∑ j : Fin m, if i = e.val.level j then 1 else 0)) ≤ B d) →
          (∑ c : Fin (r+1) → S, ∑ d : Fin (r+1) → S,
            oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (c j).val) *
              oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (d j).val) *
              (∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val)) ≤
            C^2 * (((m:ℝ)*B (q 0)) * ∏ j : Fin r, (m:ℝ)*B (q j.succ-q j.castSucc)) := by
  obtain ⟨C,hC,hD⟩ := eventually_oyPoissonNonintersectingBridgeCylinderMass_le_dyson (m := m) ht hk hx
  refine ⟨C,hC,?_⟩
  filter_upwards [hD] with N hD
  dsimp only
  intro r q hq h₀ hT B hB hMass hSite
  let S := ↥(oyBoundedConfigurations m (k N+(m-1)))
  let rate := (N:ℝ≥0)
  let a := oyConsecutiveParticleConfiguration m 0
  let b := oyConsecutiveParticleConfiguration m (k N)
  have ha : a ∈ oyBoundedConfigurations m (k N+(m-1)) := by
    apply mem_oyBoundedConfigurations.mpr
    intro i
    have hi := i.isLt
    change 0+i.val ≤ k N+(m-1)
    omega
  let F (c : Fin (r+1) → S) := oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (c j).val)
  let G (c : Fin (r+1) → S) := oyPoissonDysonCylinderMass rate q a (fun j ↦ (c j).val)
  let A (c d : Fin (r+1) → S) := ∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val
  have hF (c : Fin (r+1) → S) : 0 ≤ F c :=
    oyPoissonBridgeCylinderMass_nonneg rate q a b _ hq h₀ (hT.trans (half_lt_self ht).le)
  have hG (c : Fin (r+1) → S) : 0 ≤ G c := oyPoissonDysonCylinderMass_nonneg rate q a _ hq h₀
  have hFG (c : Fin (r+1) → S) : F c ≤ C*G c :=
    hD r q _ hq h₀ hT (mem_oyBoundedConfigurations.mp (c (Fin.last r)).property)
  change (∑ c : Fin (r+1) → S, ∑ d : Fin (r+1) → S, F c*F d*A c d) ≤ _
  calc
    _ ≤ ∑ c : Fin (r+1) → S, ∑ d : Fin (r+1) → S, (C*G c)*(C*G d)*A c d := by
      apply sum_le_sum
      intro c _
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hFG c) (hFG d) (hF d) (mul_nonneg hC.le (hG c)))
        (prod_nonneg fun _ _ ↦ oyParticleCollisionMultiplicity_nonneg _ _)
    _ = C^2 * ∑ c : Fin (r+1) → S, ∑ d : Fin (r+1) → S, G c*G d*A c d := by
      simp_rw [Finset.mul_sum]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_oyPoissonDysonCylinder_collisionProduct_le rate q hq h₀ ⟨a,ha⟩ B hB hMass hSite) (sq_nonneg C)

end HalfSpaceKPZ.Polymer
