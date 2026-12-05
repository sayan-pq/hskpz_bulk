module

public import HalfSpaceKPZ.Polymer.WalkEndpointIncrement

/-! # Squared terminal-leg time increments -/

public section

open Real
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem walkEndpointTransition_sq_le_four_mul (kind : WalkKind) (m : ℝ) (n : ℕ)
    (i j : ℤ) : walkEndpointTransition kind m n i j ^ 2 ≤ 4*walkModelTransition kind m n i j ^ 2 := by
  unfold walkEndpointTransition
  split
  · rw [mul_pow]
    norm_num
  · rw [one_mul]
    nlinarith only [sq_nonneg (walkModelTransition kind m n i j)]

/-- Duration changes of the terminal-normalized transition, with a sharp
point bound and a sharp bound after summing the starting coordinate. -/
theorem walkEndpointTransition_terminal_time_square_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N n u : ℕ), 0 < N → ((n+2*u:ℕ):ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ (kind : WalkKind) (j : ℤ), (kind = .full ∨ 0 ≤ j) →
      let K := walkEndpointTransition kind (sqrt (N:ℝ)/(sqrt N+A))
      let Δ (i : ℤ) := K (n+2*u) i j-K n i j
      (∀ i, 0 < n → (Δ i)^2 ≤ C/(n:ℝ) ∧ (Δ i)^2 ≤ C*u/(n:ℝ)^2) ∧
      ∀ S : Finset ℤ, (∑ i ∈ S, (Δ i)^2) ≤ (if n = 0 then C else C/sqrt n) ∧
        (0 < n → (∑ i ∈ S, (Δ i)^2) ≤ C*u/((n:ℝ)*sqrt n)) := by
  obtain ⟨C₀,hC₀,hSq⟩ := walkModelTransition_sq_bounds A hT
  obtain ⟨G,hG,hMass⟩ := walkEndpointTransition_mass_bounds A hT
  obtain ⟨B,hB,hDisp⟩ := walkEndpointTransition_displacement_bounds A hT
  obtain ⟨D,hD,hSum⟩ := walkEndpointTransition_sum_sq_displacement_bounds A hT
  let C := 16*C₀+2*G*B+D
  have hC : 1 ≤ C := by unfold C; linarith only [hC₀,hD,show 0 ≤ 2*G*B by positivity]
  have hCshort : 16*C₀ ≤ C := by unfold C; linarith only [hD,show 0 ≤ 2*G*B by positivity]
  have hCpoint : 2*G*B ≤ C := by unfold C; linarith only [hC₀,hD]
  have hClong : D ≤ C := by unfold C; linarith only [hC₀,show 0 ≤ 2*G*B by positivity]
  refine ⟨C,hC,?_⟩
  intro N n u hN hshort hlarge kind j hj K Δ
  let m := sqrt (N:ℝ)/(sqrt N+A)
  let l := n+2*u
  have hnle : n ≤ l := Nat.le_add_right _ _
  have hnleR : (n:ℝ) ≤ l := by exact_mod_cast hnle
  have htime : (n:ℝ) ≤ T*N := hnleR.trans hshort
  have hsN : 0 < sqrt (N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hm : 0 ≤ m := div_nonneg hsN.le (by linarith [neg_abs_le A,abs_nonneg A])
  have hpos (d : ℕ) (i : ℤ) : 0 ≤ K d i j := walkEndpointTransition_nonneg hm kind d i j
  let P := walkModelTransition kind m
  have hsq (i : ℤ) : (Δ i)^2 ≤ 8*((P l i j)^2+(P n i j)^2) := by
    unfold Δ
    have h₁ := walkEndpointTransition_sq_le_four_mul kind m l i j
    have h₂ := walkEndpointTransition_sq_le_four_mul kind m n i j
    change (K (n+2*u) i j-K n i j)^2 ≤ _
    exact (show _ ≤ 2*((K l i j)^2+(K n i j)^2) by
      nlinarith only [sq_nonneg (K l i j+K n i j)]).trans (by linarith only [h₁,h₂])
  have hzero (hnf : kind ≠ .full) {i : ℤ} (hi : i < 0) : Δ i = 0 := by
    unfold Δ K
    rw [walkEndpointTransition_eq_zero_of_start_neg hnf _ _ hi,
      walkEndpointTransition_eq_zero_of_start_neg hnf _ _ hi,sub_self]
  have hP := hSq N n hN hlarge htime kind
  have hP' := hSq N l hN hlarge hshort kind
  refine ⟨?_,?_⟩
  · intro i hn
    have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hl := hn.trans_le hnle
    refine ⟨?_,?_⟩
    · have hL := (hP'.1 i j hl).trans (div_le_div_of_nonneg_left (zero_le_one.trans hC₀) hn₀ hnleR)
      refine (hsq i).trans ((mul_le_mul_of_nonneg_left
        (add_le_add hL (hP.1 i j hn)) (by norm_num)).trans ?_)
      rw [← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hCshort]) hn₀.le
    · have hd' : |Δ i| ≤ B*u/((n:ℝ)*sqrt n) := by
        by_cases hKind : kind = .full
        · exact (hDisp N n u hN hn htime hlarge kind i j (Or.inl hKind)).2.2 hshort
        · by_cases hi : 0 ≤ i
          · exact (hDisp N n u hN hn htime hlarge kind i j
              (Or.inr ⟨hi,hj.resolve_left hKind⟩)).2.2 hshort
          · rw [hzero hKind (lt_of_not_ge hi),abs_zero]
            positivity
      have hMass' := (hMass N n hN hn htime hlarge kind).1
      have hMassL := ((hMass N l hN hl hshort hlarge kind).1 i j).trans
        (div_le_div_of_nonneg_left hG.le (sqrt_pos.mpr hn₀) (sqrt_le_sqrt hnleR))
      have hAbs : |Δ i| ≤ 2*G/sqrt n := by
        unfold Δ
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hpos _ i),abs_of_nonneg (hpos _ i)]
        exact (add_le_add hMassL (hMass' i j)).trans_eq (by ring)
      rw [← sq_abs (Δ i),pow_two]
      refine (mul_le_mul hd' hAbs (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = (2*G*B)*u/((n:ℝ)*sqrt n^2) := by field_simp
        _ = (2*G*B)*u/(n:ℝ)^2 := by rw [sq_sqrt hn₀.le,pow_two]
        _ ≤ _ := by gcongr
  · intro S
    refine ⟨?_,?_⟩
    · have h : (∑ i ∈ S, (Δ i)^2) ≤ 8*((∑ i ∈ S, (P l i j)^2)+(∑ i ∈ S, (P n i j)^2)) := by
        rw [← Finset.sum_add_distrib,Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hsq i
      have hL : (if l = 0 then 1 else C₀/sqrt (l:ℝ)) ≤ (if n = 0 then C₀ else C₀/sqrt (n:ℝ)) := by
        by_cases hn : n = 0
        · rw [ite_eq_left hn]
          split
          · exact hC₀
          · rw [div_le_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ‹l ≠ 0›)))]
            exact le_mul_of_one_le_right (zero_le_one.trans hC₀)
              (one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ‹l ≠ 0›)))
        · rw [ite_eq_right hn,ite_eq_right ((Nat.pos_of_ne_zero hn).trans_le hnle).ne']
          exact div_le_div_of_nonneg_left (zero_le_one.trans hC₀)
            (sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) (sqrt_le_sqrt hnleR)
      refine h.trans ((mul_le_mul_of_nonneg_left
        (add_le_add ((hP'.2 S j).2.trans hL) (hP.2 S j).2) (by norm_num)).trans ?_)
      split_ifs
      · linarith only [hCshort,hC₀]
      · rw [← add_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hCshort]) (sqrt_nonneg _)
    · intro hn
      have hFin (S' : Finset ℤ) (hS' : kind = .full ∨ (0 ≤ j ∧ ∀ i ∈ S', 0 ≤ i)) :
          (∑ i ∈ S', (Δ i)^2) ≤ C*u/((n:ℝ)*sqrt n) := by
        refine (((hSum N n u hN hn htime hlarge kind S' j hS').2.2 hshort).2.trans ?_)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hClong (Nat.cast_nonneg _)) (by positivity)
      by_cases hKind : kind = .full
      · exact hFin S (Or.inl hKind)
      · classical
        have hfilter : (∑ i ∈ S.filter (fun i ↦ 0 ≤ i), (Δ i)^2) = ∑ i ∈ S, (Δ i)^2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi ho ↦ ?_
          have hneg : i < 0 := lt_of_not_ge (fun hp ↦ ho (Finset.mem_filter.mpr ⟨hi,hp⟩))
          rw [hzero hKind hneg,zero_pow (by decide : 2 ≠ 0)]
        rw [← hfilter]
        exact hFin _ (Or.inr ⟨hj.resolve_left hKind,fun i hi ↦ (Finset.mem_filter.mp hi).2⟩)

end HalfSpaceKPZ.Polymer
