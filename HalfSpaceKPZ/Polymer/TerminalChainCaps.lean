module

public import HalfSpaceKPZ.Polymer.WalkIncrementChains

/-! # A discounted marked chain with a single modified terminal leg -/

public section

open Real
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Summing chains with a modified last leg uses its pointwise bound when it
is longest and its discounted column mass when another leg is longest. -/
theorem sum_markedTerminalChains_discounted_le {α : Type*} (S : Finset α)
    {k M ell : ℕ} (D : Finset (Fin (k+1) → Fin (M+1)))
    (P : Fin (M+1) → α → α → ℝ) (J : Fin (M+1) → α → ℝ)
    (f g : Fin (M+1) → ℝ) {b a B E Q η : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hB : 0 ≤ B) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hη : 0 ≤ η)
    (hD : ∀ d ∈ D, ∑ e, (d e:ℕ) = ell)
    (hP : ∀ d x y, 0 ≤ P d x y) (hJ : ∀ d x, 0 ≤ J d x)
    (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d)
    (hRow : ∀ d x, (∑ y : ↥S, P d x y.val*b) ≤ f d)
    (hCol : ∀ d y, (∑ x : ↥S, P d x.val y*b) ≤ f d)
    (hLast : ∀ d, (∑ x : ↥S, J d x.val*b) ≤ g d)
    (hGap : ∀ d ∈ D, ∀ e : Fin (k+1), (∀ j, d j ≤ d e) → ∀ x y, P (d e) x y ≤ Q)
    (hGapLast : ∀ d ∈ D, (∀ j, d j ≤ d (Fin.last k)) → ∀ x, J (d (Fin.last k)) x ≤ Q*η)
    (hMass : (∑ d : Fin (M+1), exp (-(a*(d:ℕ)))*f d) ≤ B)
    (hMassLast : (∑ d : Fin (M+1), exp (-(a*(d:ℕ)))*g d) ≤ E) (x y : α) :
    (∑ d ∈ D, ∑ z : Fin k → ↥S,
      markedKernelChain (fun e i j ↦ if e = Fin.last k then J (d e) i else P (d e) i j)
        (fun _ _ ↦ b) x y (fun i ↦ (z i).val)) ≤
      exp (a*ell)*((k+1)*Q*(η*B^k+E*B^(k-1))) := by
  classical
  let e₀ := Fin.last k
  let R (e : Fin (k+1)) (d : Fin (M+1)) (i j : α) := if e = e₀ then J d i else P d i j
  let w (e : Fin (k+1)) (i : Fin k) (d : Fin (M+1)) :=
    exp (-(a*(d:ℕ)))*(if e.succAbove i = e₀ then g d else f d)
  let cap (e : Fin (k+1)) := Q*(if e = e₀ then η else 1)
  have hw (e i d) : 0 ≤ w e i d :=
    mul_nonneg (exp_nonneg _) (by split <;> first | exact hf d | exact hg d)
  have hR (e d i j) : 0 ≤ R e d i j := by
    unfold R; split <;> first | exact hP _ _ _ | exact hJ _ _
  have h := sum_markedKernelChains_fixedLength_le_of_legwise_caps S D R (fun _ _ ↦ b) w cap a
    (fun e ↦ mul_nonneg hQ (by split <;> first | exact hη | exact zero_le_one))
    hD hR (fun _ _ ↦ hb) hw
    (by
      intro d _ e _ i hi x
      have hn : e.succAbove i ≠ e₀ := ne_of_lt (hi.trans_le (Fin.le_last _))
      simp only [R,w,ite_eq_right hn,mul_assoc,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hRow _ x) (exp_nonneg _))
    (by
      intro d _ e _ i _ y
      by_cases hn : e.succAbove i = e₀
      · simp only [R,w,ite_eq_left hn,mul_assoc,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hLast _) (exp_nonneg _)
      · simp only [R,w,ite_eq_right hn,mul_assoc,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hCol _ y) (exp_nonneg _))
    (by
      intro d hd e he x y
      apply (mul_le_of_le_one_left (hR e (d e) x y)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (Nat.cast_nonneg _))))).trans
      unfold R cap
      split_ifs with hEq
      · subst e
        exact hGapLast d hd he x
      · simpa only [mul_one] using hGap d hd e he x y)
    x y
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  have hEach (e : Fin (k+1)) : cap e*(∏ i : Fin k, ∑ d, w e i d) ≤ Q*(η*B^k+E*B^(k-1)) := by
    by_cases he : e = e₀
    · have hw' (i : Fin k) : ∑ d, w e i d ≤ B := by
        simpa only [w,ite_eq_right ((Fin.succAbove_ne e i).trans_eq he)] using hMass
      have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ ↦ Finset.sum_nonneg (fun d _ ↦ hw e i d)) (fun i _ ↦ hw' i)
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
      unfold cap
      rw [ite_eq_left he,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hprod hη).trans (le_add_of_nonneg_right (by positivity))) hQ
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm he)
      have hw' (i : Fin k) (hi : i ≠ j) : ∑ d, w e i d ≤ B := by
        have hn : e.succAbove i ≠ e₀ := fun hh ↦ hi (Fin.succAbove_right_injective (hh.trans hj.symm))
        simpa only [w,ite_eq_right hn] using hMass
      have hJ' : (∑ d, w e j d) ≤ E := by simpa only [w,ite_eq_left hj] using hMassLast
      have hp' : (∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, ∑ d, w e i d) ≤ B^(k-1) := by
        have ht := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
          (fun i _ ↦ Finset.sum_nonneg (fun d _ ↦ hw e i d))
          (fun i hi ↦ hw' i (Finset.mem_erase.mp hi).1)
        simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
          Fintype.card_fin] using ht
      unfold cap
      rw [ite_eq_right he,mul_one,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul hJ' hp' ?_ hE).trans
        (le_add_of_nonneg_left (by positivity))) hQ
      exact Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun d _ ↦ hw e i d
  exact (Finset.sum_le_sum fun e _ ↦ hEach e).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    ring)

/-- A time increment on the last leg uses a point bound proportional to
`u / d²` and a column bound proportional to `u / d^(3/2)` at positive
duration `d`. Ordinary legs require only the original diffusive bounds. -/
theorem sum_markedTerminalTimeChains_le {α : Type*} (S : Finset α)
    {k ell N u r : ℕ} (hN : 0 < N) (hr : 0 < r) {τ C b a : ℝ}
    (hτ : 0 < τ) (hC : 1 ≤ C) (hb : 0 ≤ b) (ha : 0 < a) (hlow : τ*N ≤ (ell:ℝ))
    (D : Finset (Fin (k+1) → Fin (ell+1)))
    (P : Fin (ell+1) → α → α → ℝ) (J : Fin (ell+1) → α → ℝ)
    (hD : ∀ d ∈ D, ∑ e, (d e:ℕ) = ell)
    (hP : ∀ d x y, 0 ≤ P d x y) (hJ : ∀ d x, 0 ≤ J d x)
    (hRow : ∀ d x, (∑ y : ↥S, P d x y.val) ≤ if (d:ℕ) = 0 then 1 else C/sqrt (d:ℕ))
    (hCol : ∀ d y, (∑ x : ↥S, P d x.val y) ≤ if (d:ℕ) = 0 then 1 else C/sqrt (d:ℕ))
    (hLast : ∀ d, (∑ x : ↥S, J d x.val) ≤ if (d:ℕ) = 0 then C else C/sqrt (d:ℕ))
    (hDiff : ∀ d : Fin (ell+1), 0 < (d:ℕ) → (∑ x : ↥S, J d x.val) ≤ C*u/(((d:ℕ):ℝ)*sqrt (d:ℕ)))
    (hPoint : ∀ d : Fin (ell+1), 0 < (d:ℕ) → ∀ x y, P d x y ≤ C/(d:ℕ))
    (hPointLast : ∀ d : Fin (ell+1), 0 < (d:ℕ) → ∀ x, J d x ≤ C*u/((d:ℕ):ℝ)^2) (x y : α) :
    let B := b*(1+C*(1+sqrt (π/a)))
    let E := C*(b*(1+2*C*sqrt r))+(u:ℝ)/r*B
    let L := 1+τ⁻¹
    ((N:ℝ)/4) * (∑ d ∈ D, ∑ z : Fin k → ↥S,
      markedKernelChain (fun e i j ↦ if e = Fin.last k then J (d e) i else P (d e) i j)
        (fun _ _ ↦ b) x y (fun i ↦ (z i).val)) ≤
      exp (a*ell)*(C*L^2*(k+1)^3/4)*((u:ℝ)/N*B^k+E*B^(k-1)) := by
  intro B E L
  let Q := C*(L*(k+1))^2/(N:ℝ)
  let η := (u:ℝ)/N
  let ε := (u:ℝ)/r
  let f (d : Fin (ell+1)) := robinOverlapGapMass C b 0 false d
  let g (d : Fin (ell+1)) := if (d:ℕ) ≤ r then C*f d else ε*f d
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hf (d) : 0 ≤ f d := robinOverlapGapMass_nonneg hC' hb le_rfl false d
  have hg (d) : 0 ≤ g d := by unfold g; split <;> positivity [hf d]
  have hBase (d : Fin (ell+1)) : (if (d:ℕ) = 0 then C else C/sqrt (d:ℕ))*b ≤ C*f d := by
    simp only [f,robinOverlapGapMass,Bool.false_eq_true,ite_false]
    split
    · exact le_rfl
    · exact (by ring : C/sqrt (d:ℕ)*b = b*(C/sqrt (d:ℕ))).le.trans
        (le_mul_of_one_le_left (by positivity) hC)
  have hRow' (d : Fin (ell+1)) (z : α) : (∑ v : ↥S, P d z v.val*b) ≤
      f d := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hRow d z) hb).trans_eq ?_
    simp only [f,robinOverlapGapMass,Bool.false_eq_true,ite_false]
    split <;> ring
  have hCol' (d : Fin (ell+1)) (z : α) : (∑ v : ↥S, P d v.val z*b) ≤
      f d := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hCol d z) hb).trans_eq ?_
    simp only [f,robinOverlapGapMass,Bool.false_eq_true,ite_false]
    split <;> ring
  have hLast' (d : Fin (ell+1)) : (∑ x : ↥S, J d x.val*b) ≤ g d := by
    rw [← Finset.sum_mul]
    unfold g
    split_ifs with hd
    · exact (mul_le_mul_of_nonneg_right (hLast d) hb).trans (hBase d)
    · have hd₀ : 0 < (d:ℕ) := by omega
      have hdR : (0:ℝ) < (d:ℕ) := Nat.cast_pos.mpr hd₀
      have hdcast : (r:ℝ) ≤ (d:ℕ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hd))
      refine (mul_le_mul_of_nonneg_right (hDiff d hd₀) hb).trans ?_
      simp only [f,robinOverlapGapMass,Bool.false_eq_true,ite_false,ite_eq_right hd₀.ne']
      calc
        _ = ((u:ℝ)/(d:ℕ))*(b*(C/sqrt (d:ℕ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (Nat.cast_pos.mpr hr) hdcast) (by positivity)
  have hLen (d : Fin (k+1) → Fin (ell+1)) (hd : d ∈ D) (e : Fin (k+1)) (he : ∀ j, d j ≤ d e) :
      0 < (d e:ℕ) ∧ (N:ℝ)/(d e:ℕ) ≤ L*(k+1) := by
    have hlen : ell ≤ (k+1)*(d e:ℕ) := (hD d hd).symm.le.trans
      ((Finset.sum_le_sum fun j _ ↦ show (d j:ℕ) ≤ (d e:ℕ) from he j).trans_eq (by simp))
    have hd₀ : 0 < (d e:ℕ) := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hlen
      have : 0 < ell := Nat.cast_pos.mp ((mul_pos hτ hN₀).trans_le hlow)
      omega
    have hdR : (0:ℝ) < (d e:ℕ) := Nat.cast_pos.mpr hd₀
    have hcast : (ell:ℝ) ≤ (k+1)*(d e:ℕ) := by exact_mod_cast hlen
    have hMain : (N:ℝ)/(d e:ℕ) ≤ (k+1)/τ := (div_le_div_iff₀ hdR hτ).mpr
      (by simpa only [mul_comm (N:ℝ) τ] using hlow.trans hcast)
    refine ⟨hd₀,hMain.trans ?_⟩
    unfold L
    rw [add_mul,one_mul,div_eq_mul_inv,mul_comm τ⁻¹]
    exact le_add_of_nonneg_left (by positivity)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hGap (d : Fin (k+1) → Fin (ell+1)) (hd : d ∈ D) (e : Fin (k+1)) (he : ∀ j, d j ≤ d e)
      (x y : α) : P (d e) x y ≤ Q := by
    obtain ⟨hd₀,hrat⟩ := hLen d hd e he
    have hdR : (0:ℝ) < (d e:ℕ) := Nat.cast_pos.mpr hd₀
    have hL : 1 ≤ L := le_add_of_nonneg_right (inv_nonneg.mpr hτ.le)
    have hall : 1 ≤ L*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_left (Nat.cast_nonneg _))
    calc
      _ ≤ C/(d e:ℕ) := hPoint _ hd₀ _ _
      _ = (C/(N:ℝ))*((N:ℝ)/(d e:ℕ)) := by field_simp [hN₀.ne',hdR.ne']
      _ ≤ (C/(N:ℝ))*(L*(k+1)) := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ ≤ Q := by
        unfold Q
        exact (le_mul_of_one_le_right (show 0 ≤ (C/(N:ℝ))*(L*(k+1)) by positivity) hall).trans_eq (by ring)
  have hGapLast (d : Fin (k+1) → Fin (ell+1)) (hd : d ∈ D)
      (he : ∀ j, d j ≤ d (Fin.last k)) (x : α) : J (d (Fin.last k)) x ≤ Q*η := by
    obtain ⟨hd₀,hrat⟩ := hLen d hd (Fin.last k) he
    have hdR : (0:ℝ) < (d (Fin.last k):ℕ) := Nat.cast_pos.mpr hd₀
    calc
      _ ≤ C*u/((d (Fin.last k):ℕ):ℝ)^2 := hPointLast _ hd₀ _
      _ = (C/(N:ℝ))*((N:ℝ)/(d (Fin.last k):ℕ))^2*η := by unfold η; field_simp [hN₀.ne',hdR.ne']
      _ ≤ (C/(N:ℝ))*(L*(k+1))^2*η := by gcongr
      _ = Q*η := by unfold Q; ring
  have hMass : (∑ d : Fin (ell+1), exp (-(a*(d:ℕ)))*f d) ≤ B := by
    simpa only [f,B,Bool.false_eq_true,ite_false] using sum_discounted_robinOverlapGapMass_le ell hC' ha hb le_rfl false
  have hMassLast : (∑ d : Fin (ell+1), exp (-(a*(d:ℕ)))*g d) ≤ E :=
    sum_discounted_modified_bulkGapMass_le ell r hC' ha hb (by positivity) hC' g
      (fun d hd ↦ by simp [g,hd,f]) (fun d hd ↦ by simp [g,not_le.mpr hd,f,ε])
  have h := sum_markedTerminalChains_discounted_le S D P J f g hb ha.le (by positivity)
    (by unfold E; positivity) hQ (by unfold η; positivity) hD hP hJ hf hg
    hRow' hCol' hLast' hGap hGapLast hMass hMassLast x y
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold Q η B
  field_simp [hN₀.ne']

end HalfSpaceKPZ.Polymer
