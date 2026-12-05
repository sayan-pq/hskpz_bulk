module

public import HalfSpaceKPZ.Polymer.SimpleWalkGaussian

/-! # A same-parity spatial increment estimate for the walk kernel -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

private theorem simpleWalkMass_spatial_balance (n : ℕ) (j : ℤ) (hj : 0 ≤ j) :
    ((n:ℝ)+(j:ℝ)+2)*simpleWalkMass n (j+2) =
      ((n:ℝ)-(j:ℝ))*simpleWalkMass n j := by
  by_cases hOut : (n:ℤ) < j
  · rw [simpleWalkMass_eq_zero_of_outside _ j (by simpa only [abs_of_nonneg hj] using hOut),
      simpleWalkMass_eq_zero_of_outside _ (j+2) (by
        rw [abs_of_nonneg (by omega)]
        omega)]
    simp
  by_cases hEven : Even ((n:ℤ)+j)
  · obtain ⟨l,hl⟩ := hEven
    let k := l.toNat
    have hk₀ : (k:ℤ) = l := Int.toNat_of_nonneg (by omega)
    have hk : k ≤ n := by omega
    have hjEq : j = 2*(k:ℤ)-(n:ℤ) := by omega
    have hj₂ : j+2 = 2*((k+1:ℕ):ℤ)-(n:ℤ) := by push_cast; omega
    rw [hj₂,simpleWalkMass_eq_choose,hjEq,simpleWalkMass_eq_choose]
    have hB : ((n.choose (k+1):ℕ):ℝ)*((k:ℝ)+1) =
        (n.choose k:ℝ)*((n:ℝ)-k) := by
      exact_mod_cast (Nat.choose_succ_right_eq n k)
    push_cast
    linear_combination (2*(1/2:ℝ)^n)*hB
  · have hn₂ : ¬ Even ((n:ℤ)+(j+2)) := by
      intro h
      exact hEven (by obtain ⟨a,ha⟩ := h; exact ⟨a-1,by omega⟩)
    rw [simpleWalkMass_eq_zero_of_not_even _ _ hEven,simpleWalkMass_eq_zero_of_not_even _ _ hn₂]
    simp

private theorem simpleWalkMass_spatial_diff_eq (n : ℕ) (j : ℤ) (hj : 0 ≤ j) :
    simpleWalkMass n j-simpleWalkMass n (j+2) =
      (2*((j:ℝ)+1)/((n:ℝ)+(j:ℝ)+2))*simpleWalkMass n j := by
  have hD : 0 < (n:ℝ)+(j:ℝ)+2 := by positivity
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hD.ne').2
  have h := simpleWalkMass_spatial_balance n j hj
  nlinarith only [h]

/-- Moving the endpoint by two lattice units leaves the parity fixed.
The Gaussian increment bound uses the closer endpoint to the source. -/
theorem simpleWalkMass_abs_spatial_diff_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      |simpleWalkMass n (j+2)-simpleWalkMass n j| ≤
        C/(n:ℝ)*exp (-((min |j| |j+2| : ℤ):ℝ)^2/(8*(n:ℝ))) := by
  obtain ⟨A,hA,h⟩ := simpleWalkMass_le_gaussian
  refine ⟨6*A,by positivity,?_⟩
  intro n hn
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hs : 0 < sqrt (n:ℝ) := sqrt_pos.mpr hn₀
  have hs₁ : 1 ≤ sqrt (n:ℝ) := one_le_sqrt.mpr hn₁
  have hPos (j : ℤ) (hj : 0 ≤ j) : |simpleWalkMass n (j+2)-simpleWalkMass n j| ≤
      6*A/(n:ℝ)*exp (-(j:ℝ)^2/(8*(n:ℝ))) := by
    have hj₀ : 0 ≤ (j:ℝ) := by exact_mod_cast hj
    have hD : 0 < (n:ℝ)+(j:ℝ)+2 := by positivity
    rw [abs_sub_comm,simpleWalkMass_spatial_diff_eq n j hj,abs_of_nonneg (by positivity [simpleWalkMass_nonneg n j])]
    let v := (j:ℝ)/sqrt (n:ℝ)
    have hV : v^2 = (j:ℝ)^2/(n:ℝ) := by dsimp [v]; rw [div_pow,sq_sqrt hn₀.le]
    have hOne : ((j:ℝ)+1)/sqrt (n:ℝ) ≤ v+1 := by
      rw [add_div]
      simpa only [one_div_one] using add_le_add_right (one_div_le_one_div_of_le zero_lt_one hs₁) v
    have hExp : v+1 ≤ 3*exp (v^2/8) := by
      have hp := add_one_le_exp (v^2/8)
      nlinarith only [hp,sq_nonneg (v-4),sq_nonneg v]
    calc
      _ ≤ (2*((j:ℝ)+1)/(n:ℝ))*(A/sqrt (n:ℝ)*exp (-(j:ℝ)^2/(4*(n:ℝ)))) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) hn₀ (by linarith)) (h n hn j)
          (simpleWalkMass_nonneg n j) (by positivity)
      _ = (2*A/(n:ℝ))*(((j:ℝ)+1)/sqrt (n:ℝ))*exp (-v^2/4) := by
        rw [hV,show -(j:ℝ)^2/(4*(n:ℝ)) = -((j:ℝ)^2/(n:ℝ))/4 by ring]
        ring
      _ ≤ (2*A/(n:ℝ))*(3*exp (v^2/8))*exp (-v^2/4) := by
        gcongr
        exact hOne.trans hExp
      _ = _ := by
        rw [show 2*A/(n:ℝ)*(3*exp (v^2/8))*exp (-v^2/4) =
          (6*A/(n:ℝ))*(exp (v^2/8)*exp (-v^2/4)) by ring,← exp_add,
          show v^2/8+ -v^2/4 = -v^2/8 by ring,hV]
        ring_nf
  intro j
  by_cases hj : 0 ≤ j
  · simpa only [abs_of_nonneg hj,abs_of_nonneg (show 0 ≤ j+2 by omega),min_eq_left (show j ≤ j+2 by omega)] using hPos j hj
  by_cases hj₂ : j ≤ -2
  · have he := hPos (-j-2) (by omega)
    rw [show -j-2+2 = -j by ring,simpleWalkMass_neg,
      show -j-2 = -(j+2) by ring,simpleWalkMass_neg,abs_sub_comm] at he
    simpa only [abs_of_nonpos (show j ≤ 0 by omega),abs_of_nonpos (show j+2 ≤ 0 by omega),
      min_eq_right (show -(j+2) ≤ -j by omega)] using he
  · have e : j = -1 := by omega
    subst j
    rw [show (-1:ℤ)+2 = 1 by norm_num,show (-1:ℤ) = -(1:ℤ) from rfl,simpleWalkMass_neg,sub_self,abs_zero]
    positivity

private theorem simpleWalkMass_succ (n : ℕ) (j : ℤ) :
    simpleWalkMass (n+1) j = (simpleWalkMass n (j-1)+simpleWalkMass n (j+1))/2 := by
  rw [simpleWalkMass,walkTransitionMass_succ,walkTransitionMass_full,walkTransitionMass_full]
  norm_num [stepMass]
  ring

private theorem simpleWalkMass_time_diff (n : ℕ) (j : ℤ) :
    simpleWalkMass (n+2) j-simpleWalkMass n j =
      (simpleWalkMass n (j-2)+simpleWalkMass n (j+2)-2*simpleWalkMass n j)/4 := by
  rw [simpleWalkMass_succ (n+1),simpleWalkMass_succ n,simpleWalkMass_succ n,
    show j-1-1 = j-2 by omega,show j-1+1 = j by omega,
    show j+1-1 = j by omega,show j+1+1 = j+2 by omega]
  ring

/-- The time difference over two steps away from the central columns,
with the same parabolic normalization as the spatial kernel. -/
theorem simpleWalkMass_time_diff_eq (n : ℕ) (j : ℤ) (hj : 2 ≤ j) :
    simpleWalkMass (n+2) j-simpleWalkMass n j =
      (((j:ℝ)^2-(n:ℝ)-2)/(((n:ℝ)+(j:ℝ))*((n:ℝ)+(j:ℝ)+2)))*
        simpleWalkMass n (j-2) := by
  have hjR : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h₀ : 0 < (n:ℝ)+(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ : 0 < (n:ℝ)+(j:ℝ)+2 := by linarith
  have hP := simpleWalkMass_spatial_balance n (j-2) (by omega)
  push_cast at hP
  rw [show j-2+2 = j by omega] at hP
  have hQ := simpleWalkMass_spatial_balance n j (by omega)
  have hP' : simpleWalkMass n j = ((n:ℝ)-(j:ℝ)+2)*simpleWalkMass n (j-2)/((n:ℝ)+(j:ℝ)) := by
    apply (eq_div_iff h₀.ne').2
    linarith only [hP]
  have hQ' : simpleWalkMass n (j+2) = ((n:ℝ)-(j:ℝ))*simpleWalkMass n j/((n:ℝ)+(j:ℝ)+2) := by
    apply (eq_div_iff h₂.ne').2
    rwa [mul_comm]
  rw [simpleWalkMass_time_diff,hQ',hP']
  field_simp [h₀.ne',h₂.ne']
  ring

/-- A Gaussian time increment bound on the parity-preserving time mesh. -/
theorem simpleWalkMass_abs_time_diff_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      |simpleWalkMass (n+2) j-simpleWalkMass n j| ≤
        C/((n:ℝ)*sqrt n)*exp (-((max 0 (|j|-2):ℤ):ℝ)^2/(8*(n:ℝ))) := by
  obtain ⟨C,hC,hGauss⟩ := simpleWalkMass_le_gaussian
  refine ⟨16*C,by positivity,?_⟩
  intro n hn
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hpos (j : ℤ) (hj : 0 ≤ j) :
      |simpleWalkMass (n+2) j-simpleWalkMass n j| ≤
        16*C/((n:ℝ)*sqrt n)*exp (-((max 0 (j-2):ℤ):ℝ)^2/(8*(n:ℝ))) := by
    have hjR : (0:ℝ) ≤ j := by exact_mod_cast hj
    by_cases hj₂ : 2 ≤ j
    · let z : ℤ := j-2
      have hz : 0 ≤ z := by dsimp [z]; omega
      have hzR : (0:ℝ) ≤ z := by exact_mod_cast hz
      have hJ : (j:ℝ) = (z:ℝ)+2 := by dsimp [z]; push_cast; ring
      have hD : (n:ℝ)^2 ≤ ((n:ℝ)+(j:ℝ))*((n:ℝ)+(j:ℝ)+2) := by
        calc
          _ = (n:ℝ)*n := sq _
          _ ≤ _ := by gcongr <;> linarith
      have hZ : 2*(z:ℝ)^2+11*(n:ℝ) ≤ 16*(n:ℝ)*exp ((z:ℝ)^2/(8*(n:ℝ))) := by
        have he := mul_le_mul_of_nonneg_left (add_one_le_exp ((z:ℝ)^2/(8*(n:ℝ))))
          (show 0 ≤ 16*(n:ℝ) by positivity)
        have hEq : 16*(n:ℝ)*((z:ℝ)^2/(8*(n:ℝ))+1) = 2*(z:ℝ)^2+16*(n:ℝ) := by
          field_simp
          ring
        rw [hEq] at he
        linarith only [he,hn₀]
      have hNum : |(j:ℝ)^2-(n:ℝ)-2| ≤ 2*(z:ℝ)^2+11*(n:ℝ) := by
        rw [abs_le,hJ]
        constructor <;> nlinarith only [sq_nonneg ((z:ℝ)-2),sq_nonneg (z:ℝ),hzR,hn₁]
      have hRatio : |(j:ℝ)^2-(n:ℝ)-2|/(((n:ℝ)+(j:ℝ))*((n:ℝ)+(j:ℝ)+2)) ≤
          16/(n:ℝ)*exp ((z:ℝ)^2/(8*(n:ℝ))) := by
        calc
          _ ≤ |(j:ℝ)^2-(n:ℝ)-2|/(n:ℝ)^2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hD
          _ ≤ (16*(n:ℝ)*exp ((z:ℝ)^2/(8*(n:ℝ))))/(n:ℝ)^2 :=
            div_le_div_of_nonneg_right (hNum.trans hZ) (by positivity)
          _ = _ := by field_simp
      rw [max_eq_right hz,simpleWalkMass_time_diff_eq n j hj₂,abs_mul,abs_div,
        abs_of_nonneg (simpleWalkMass_nonneg n _),abs_of_nonneg (by positivity :
          0 ≤ ((n:ℝ)+(j:ℝ))*((n:ℝ)+(j:ℝ)+2))]
      refine (mul_le_mul hRatio (hGauss n hn z) (simpleWalkMass_nonneg n _) (by positivity)).trans_eq ?_
      rw [show ∀ a b u v : ℝ, (a*exp u)*(b*exp v) = (a*b)*exp (u+v) by intros; rw [exp_add]; ring]
      congr 1 <;> ring_nf
    · have hj₁ : j = 0 ∨ j = 1 := by omega
      have hCentral : |simpleWalkMass (n+2) j-simpleWalkMass n j| =
          simpleWalkMass n j/((n:ℝ)+(j:ℝ)+2) := by
        rcases hj₁ with rfl|rfl
        · rw [simpleWalkMass_time_diff,show (0:ℤ)-2 = -2 by norm_num,
            simpleWalkMass_neg,zero_add,show ∀ a b : ℝ, (a+a-2*b)/4 = -(b-a)/2 by intros; ring]
          rw [abs_div,abs_neg,show (2:ℤ) = 0+2 from rfl,simpleWalkMass_spatial_diff_eq n 0 le_rfl,
            abs_of_nonneg (by positivity [simpleWalkMass_nonneg n 0])]
          norm_num
          ring
        · rw [simpleWalkMass_time_diff,show (1:ℤ)-2 = -1 by norm_num,
            simpleWalkMass_neg,show ∀ a b : ℝ, (b+a-2*b)/4 = -(b-a)/4 by intros; ring,
            simpleWalkMass_spatial_diff_eq n 1 (by norm_num)]
          rw [abs_div,abs_neg,abs_of_nonneg (by positivity [simpleWalkMass_nonneg n 1])]
          norm_num
          ring
      rw [hCentral,max_eq_left (by omega : j-2 ≤ 0)]
      simp only [Int.cast_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one]
      calc
        _ ≤ (C/sqrt n)/((n:ℝ)+(j:ℝ)+2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (hGauss n hn j).trans (mul_le_of_le_one_right (by positivity)
            (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
        _ ≤ (C/sqrt n)/(n:ℝ) := div_le_div_of_nonneg_left (by positivity) hn₀ (by linarith)
        _ ≤ _ := by rw [div_div, mul_comm (sqrt (n:ℝ))]; gcongr; linarith
  intro j
  by_cases hj : 0 ≤ j
  · simpa only [abs_of_nonneg hj] using hpos j hj
  · simpa only [simpleWalkMass_neg,abs_of_nonpos (le_of_not_ge hj)] using hpos (-j) (by omega)

theorem walkTransitionMass_killed_of_nonneg {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (n : ℕ) :
    walkTransitionMass .killed n i j = simpleWalkMass n (j-i)-simpleWalkMass n (j+i) := by
  rcases hi.eq_or_lt with e|hi
  · subst i
    rw [walkTransitionMass_killed_eq_zero_of_start_nonpos le_rfl,sub_zero,add_zero,sub_self]
  rcases hj.eq_or_lt with e|hj
  · subst j
    rw [walkTransitionMass_killed_eq_zero_of_end_nonpos _ le_rfl,zero_sub,zero_add,simpleWalkMass_neg,sub_self]
  exact walkTransitionMass_killed hi hj n

/-- Reflection transfers the full-line spatial increment bound to killed
transitions, including zero as one of the terminal sites. -/
theorem walkTransitionMass_killed_abs_spatial_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
      |walkTransitionMass .killed n i (j+2)-walkTransitionMass .killed n i j| ≤ C/(n:ℝ) := by
  obtain ⟨C,hC,h⟩ := simpleWalkMass_abs_spatial_diff_le_gaussian
  refine ⟨2*C,by positivity,?_⟩
  intro n hn i j hi hj
  have hb (k : ℤ) : |simpleWalkMass n (k+2)-simpleWalkMass n k| ≤ C/(n:ℝ) := by
    apply (h n hn k).trans
    apply mul_le_of_le_one_right (by positivity)
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [walkTransitionMass_killed_of_nonneg hi (by omega),walkTransitionMass_killed_of_nonneg hi hj]
  rw [show j+2-i = j-i+2 by ring,show j+2+i = j+i+2 by ring]
  have h₁ := hb (j-i)
  have h₂ := hb (j+i)
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem walkTransitionMass_killed_abs_time_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
      |walkTransitionMass .killed (n+2) i j-walkTransitionMass .killed n i j| ≤
        C/((n:ℝ)*sqrt n) := by
  obtain ⟨C,hC,h⟩ := simpleWalkMass_abs_time_diff_le_gaussian
  refine ⟨2*C,by positivity,?_⟩
  intro n hn i j hi hj
  have hb (k : ℤ) : |simpleWalkMass (n+2) k-simpleWalkMass n k| ≤ C/((n:ℝ)*sqrt n) := by
    exact (h n hn k).trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  rw [walkTransitionMass_killed_of_nonneg hi hj,walkTransitionMass_killed_of_nonneg hi hj,
    show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add (hb (j-i)) (hb (j+i))).trans_eq (by ring))

end HalfSpaceKPZ.Polymer
