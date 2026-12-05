module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonDurationIncrement
public import HalfSpaceKPZ.Polymer.OConnellYorMovingDurationNormalizer
public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveCompactPin
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Terminal likelihood increments when the coalescing pin duration moves -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem inv_pow_duration_sub (J : ℕ) {δ d d' : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ d) (hd' : δ ≤ d') :
    |(d^J)⁻¹-(d'^J)⁻¹| ≤ ((J:ℝ)/δ^(J+1))*|d-d'| := by
  let F (s : ℝ) := (s^J)⁻¹
  let G (s : ℝ) := -(J:ℝ)/(s^(J+1))
  have hDer (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
    have h := hasDerivAt_zpow (-(J:ℤ)) x (Or.inl hx.ne')
    have hi : -(J:ℤ)-1 = -((J+1:ℕ):ℤ) := by push_cast; omega
    rw [hi,zpow_neg,zpow_natCast,Int.cast_neg,Int.cast_natCast,← div_eq_mul_inv] at h
    simpa only [F,G,zpow_neg,zpow_natCast] using h
  have hAux (x y : ℝ) (hx : δ ≤ x) (hxy : x ≤ y) :
      |F y-F x| ≤ ((J:ℝ)/δ^(J+1))*(y-x) := by
    have hB (v : ℝ) (hv : v ∈ Ico x y) : ‖G v‖ ≤ (J:ℝ)/δ^(J+1) := by
      have hV := hδ.trans_le (hx.trans hv.1)
      dsimp only [G]
      rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (pow_pos hV _)]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hδ _)
        (pow_le_pow_left₀ hδ.le (hx.trans hv.1) _)
    have he := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun v hv ↦ (hDer v (hδ.trans_le (hx.trans hv.1))).hasDerivWithinAt) hB y ⟨hxy,le_rfl⟩
    simpa only [Real.norm_eq_abs] using he
  change |F d-F d'| ≤ _
  rcases le_total d d' with h | h
  · rw [abs_sub_comm (F d),abs_sub_comm d,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hAux d d' hd h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hAux d' d hd' h

/-- Universal duration Lipschitz bound after withdrawing the exit
Vandermonde. The rate is the same as for an integer-pin displacement. -/
theorem exists_oyConsecutiveScaledExitWeight_duration_sub_le {m : ℕ} :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℕ}, 0 < N → ∀ {δ d d' : ℝ},
      0 < δ → δ ≤ 1 → δ ≤ d → δ ≤ d' → ∀ (k : ℕ) (b : OYParticleConfiguration m),
        |oyConsecutiveScaledExitWeight N d k b-oyConsecutiveScaledExitWeight N d' k b| ≤
          (D/δ^(oyConsecutiveExitExponent m+1))*(√(N:ℝ)*|d-d'|) := by
  obtain ⟨A,hA,hSize⟩ := exists_diffusivePoissonAtom_le_inv_sqrt
  obtain ⟨C,hC,hLip⟩ := exists_diffusivePoissonAtom_duration_sub_le_inv
  let J := ∑ i : Fin m, i.val
  let M := max A 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M^m*((m:ℝ)*C+J+1),by positivity,?_⟩
  intro N hN δ d d' hδ hδ₁ hd hd' k b
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hN₁ : 1 ≤ √(N:ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hN)
  let z (j : Fin m) : ℤ := (k:ℤ)+(m-1:ℕ)-(b.level j:ℤ)
  let S (s : ℝ) (j : Fin m) := √(N:ℝ)*oyPoissonAtom ((N:ℝ)*s).toNNReal (z j)
  let Q (s : ℝ) := ∏ j, S s j
  let H (s : ℝ) := (s^J)⁻¹
  let e := √(N:ℝ)*|d-d'|
  let U := M/δ
  have he : 0 ≤ e := by unfold e; positivity
  have hU : 1 ≤ U := (le_div_iff₀ hδ).2 (by simpa only [one_mul] using hδ₁.trans hM)
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hS (s : ℝ) (hds : δ ≤ s) (i : Fin m) : |S s i| ≤ U := by
    rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (oyPoissonAtom_nonneg _ _))]
    have hSq : δ ≤ √s := by
      have h₁ : δ^2 ≤ s := (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)] : δ^2 ≤ δ).trans hds
      exact (Real.le_sqrt hδ.le (hδ.le.trans hds)).mpr h₁
    exact (hSize _ _ hn (hδ.trans_le hds) _).trans
      ((div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left hM₀.le hδ hSq))
  have hQ (s : ℝ) (hds : δ ≤ s) : |Q s| ≤ U^m := by
    rw [show |Q s| = ∏ i, |S s i| from Finset.abs_prod _ _,← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hS s hds i)
  have hQdiff : |Q d-Q d'| ≤ (m:ℝ)*U^m*((C/δ)*e) := by
    have h := abs_prod_sub_prod_le_card univ (S d) (S d') hU (by positivity : 0 ≤ (C/δ)*e)
      (fun i _ ↦ hS d hd i) (fun i _ ↦ hS d' hd' i)
      (fun i _ ↦ hLip hn hδ hd hd' (z i))
    simpa only [card_univ,Fintype.card_fin,Q] using h
  have hH : |H d| ≤ (δ^J)⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (hδ.le.trans hd) _))]
    exact inv_anti₀ (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hd _)
  have hHdiff : |H d-H d'| ≤ ((J:ℝ)/δ^(J+1))*e :=
    (inv_pow_duration_sub J hδ hd hd').trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hN₁) (by positivity))
  have heq (s : ℝ) : oyConsecutiveScaledExitWeight N s k b = H s*Q s := by
    simp only [H,Q,S,z,J,oyConsecutiveScaledExitWeight,prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
  rw [heq,heq,show H d*Q d-H d'*Q d' = H d*(Q d-Q d')+(H d-H d')*Q d' by ring]
  calc
    _ ≤ |H d| * |Q d-Q d'| + |H d-H d'| * |Q d'| := by
      simpa only [abs_mul] using abs_add_le (H d*(Q d-Q d')) ((H d-H d')*Q d')
    _ ≤ (δ^J)⁻¹*((m:ℝ)*U^m*((C/δ)*e))+(((J:ℝ)/δ^(J+1))*e)*U^m :=
      add_le_add (mul_le_mul hH hQdiff (abs_nonneg _) (by positivity))
        (mul_le_mul hHdiff (hQ d' hd') (abs_nonneg _) (by positivity))
    _ = (M^m*((m:ℝ)*C+J)/δ^(oyConsecutiveExitExponent m+1))*e := by
      change _ = (M^m*((m:ℝ)*C+J)/δ^(J+m+1))*e
      unfold U
      rw [pow_succ δ (J+m),pow_add δ J m,pow_succ δ J,div_pow M δ]
      field_simp [hδ.ne']
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (pow_nonneg hM₀.le _))
        (pow_nonneg hδ.le _)) he


private theorem log_one_add_ge_small {u : ℝ} (h : |u| ≤ 1/2) :
    u-2*u^2 ≤ log (1+u) := by
  have hLow : -(1/2:ℝ) ≤ u := (abs_le.mp h).1
  have hPos : 0 < 1+u := by linarith
  have hLog := log_le_sub_one_of_pos (inv_pos.mpr hPos)
  rw [log_inv] at hLog
  have he : -((1+u)⁻¹-1) = u-u^2/(1+u) := by field_simp [hPos.ne']; ring
  have hBound : u^2/(1+u) ≤ 2*u^2 := (div_le_iff₀ hPos).mpr (by
    nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+2*u by linarith)])
  linarith only [hLog,hBound,he]

/-- The exact pinned bridge normalizer is uniformly positive when both the
centered pin and the microscopic duration displacement vary over compacts. -/
theorem exists_eventually_oyConsecutiveScaledPinWeight_duration_lower
    {m : ℕ} {t R B : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (_hB : 0 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (c : ℝ),
      |oyConsecutivePinCenter N t k| ≤ R → |c| ≤ B →
      A ≤ oyConsecutiveScaledPinWeight m N (t+c/√(N:ℝ)) k := by
  obtain ⟨A,hA,hAev⟩ := exists_eventually_oyConsecutiveScaledPinWeight_lower (m := m) ht hR
  let K := (m:ℝ)*(R*(B/t)+2*(t+R)*(B/t)^2)
  refine ⟨exp (-K)*A,mul_pos (exp_pos _) hA,?_⟩
  have hS : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hAev,eventually_gt_atTop (0:ℕ),hS.eventually_ge_atTop (2*B/t)]
    with N hAevN hN hLarge k c hPin hC
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hS₀ : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  have hS₁ : 1 ≤ √(N:ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt (by exact_mod_cast hN)
  let u := (c/t)/√(N:ℝ)
  have hU : |u| ≤ 1/2 := by
    unfold u
    rw [abs_div,abs_div,abs_of_pos ht,abs_of_pos hS₀]
    apply (div_le_iff₀ hS₀).mpr
    have h := div_le_div_of_nonneg_right hC ht.le
    rw [mul_div_assoc] at hLarge
    linarith only [h,hLarge]
  have hα : 0 < 1+u := by linarith only [(abs_le.mp hU).1]
  have hTime : t+c/√(N:ℝ) = (1+u)*t := by unfold u; field_simp
  have hPinEq : (k:ℝ)/N = t+oyConsecutivePinCenter N t k/√(N:ℝ) := by
    unfold oyConsecutivePinCenter
    rw [div_div,mul_self_sqrt hn.le]
    field_simp
    ring
  have hKrate : (k:ℝ)/N ≤ t+R := by
    rw [hPinEq]
    apply add_le_add_right
    exact (div_le_div_of_nonneg_right ((abs_le.mp hPin).2) hS₀.le).trans
      ((div_le_self hR hS₁))
  have huRate : |c/t| ≤ B/t := by
    rw [abs_div,abs_of_pos ht]
    exact div_le_div_of_nonneg_right hC ht.le
  have hLin : -R*(B/t) ≤ ((k:ℝ)-(N:ℝ)*t)*u := by
    have he : |((k:ℝ)-(N:ℝ)*t)*u| = |oyConsecutivePinCenter N t k| * |c/t| := by
      rw [← abs_mul]
      unfold u oyConsecutivePinCenter
      congr 1
      ring
    have h := mul_le_mul hPin huRate (abs_nonneg _) hR
    rw [← he] at h
    simpa only [neg_mul] using (neg_le_neg h).trans (neg_abs_le (((k:ℝ)-(N:ℝ)*t)*u))
  have hQuad : (k:ℝ)*u^2 ≤ (t+R)*(B/t)^2 := by
    unfold u
    rw [div_pow,sq_sqrt hn.le]
    rw [show (k:ℝ)*((c/t)^2/N) = ((k:ℝ)/N)*(c/t)^2 by ring]
    exact mul_le_mul hKrate (by
      rw [← sq_abs (c/t)]
      exact pow_le_pow_left₀ (abs_nonneg _) huRate 2)
      (sq_nonneg _) (add_nonneg ht.le hR)
  have hL : -K ≤ (m:ℝ)*((k:ℝ)*(log (1+u)-u)+((k:ℝ)-(N:ℝ)*t)*u) := by
    have hExp := mul_le_mul_of_nonneg_left (log_one_add_ge_small hU) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    calc
      _ = (m:ℝ)*(-(R*(B/t)+2*(t+R)*(B/t)^2)) := by unfold K; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hExp,hLin,hQuad]) (Nat.cast_nonneg m)
  have hPow : (1+u)^(m*k) = exp (((m*k:ℕ):ℝ)*log (1+u)) := by
    rw [exp_natCast_mul,exp_log hα]
  change exp (-K)*A ≤ oyCoalescingPoissonNormalizer m N k (t+c/√(N:ℝ))
  rw [hTime,oyCoalescingPoissonNormalizer_duration_mul m N k t ht.le hα,hPow,← exp_add,Nat.cast_mul]
  have he : -(m:ℝ)*((N:ℝ)*t*(1+u-1))+(m:ℝ)*(k:ℝ)*log (1+u) =
      (m:ℝ)*((k:ℝ)*(log (1+u)-u)+((k:ℝ)-(N:ℝ)*t)*u) := by ring
  rw [he]
  exact mul_le_mul (exp_le_exp.mpr hL) (hAevN k hPin) hA.le (exp_pos _).le


/-- Uniform elapsed-time increment for the likelihood of a fixed consecutive
terminal block, given a strictly positive normalized pin at each time. -/
theorem exists_oyConsecutiveExitLikelihood_duration_sub_le {m : ℕ} {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ {δ s s' v : ℝ},
      0 < δ → δ ≤ 1 → t/2 ≤ s → t/2 ≤ s' → v ≤ min s s'-δ →
      ∀ k : ℕ, a ≤ oyConsecutiveScaledPinWeight m N s k → a ≤ oyConsecutiveScaledPinWeight m N s' k →
        ∀ b : OYParticleConfiguration m,
          |oyConsecutiveExitLikelihood N s (s-v) k b-oyConsecutiveExitLikelihood N s' (s'-v) k b| ≤
            (C/δ^(oyConsecutiveExitExponent m+1))*(√(N:ℝ)*|s-s'|) := by
  obtain ⟨A,_,hA,_,hSize⟩ := exists_oyConsecutiveScaledExitWeight_bound (m := m)
  obtain ⟨B,hB,hTime⟩ := exists_oyConsecutiveScaledExitWeight_duration_sub_le (m := m)
  let E := oyConsecutiveExitExponent m
  let τ := min (t/2) 1
  let v₀ := oyParticleVandermonde (oyConsecutiveParticleConfiguration m 0)
  let D := v₀*(B/τ^(E+1))
  have hτ : 0 < τ := lt_min (half_pos ht) zero_lt_one
  have hv : 0 < v₀ := oyParticleVandermonde_pos _
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B/a+A*D/a^2,by positivity,?_⟩
  intro N hN δ s s' v hδ hδ₁ hs hs' hv₀ k hk hk' b
  let e := √(N:ℝ)*|s-s'|
  let p := oyConsecutiveScaledPinWeight m N s k
  let q := oyConsecutiveScaledPinWeight m N s' k
  let x := oyConsecutiveScaledExitWeight N (s-v) k b
  let y := oyConsecutiveScaledExitWeight N (s'-v) k b
  have hvs := hv₀.trans (sub_le_sub_right (min_le_left s s') δ)
  have hvs' := hv₀.trans (sub_le_sub_right (min_le_right s s') δ)
  have hds : δ ≤ s-v := by linarith only [hvs]
  have hds' : δ ≤ s'-v := by linarith only [hvs']
  have he : 0 ≤ e := by unfold e; positivity
  have hp : 0 < p := ha.trans_le hk
  have hq : 0 < q := ha.trans_le hk'
  have hPin : |q-p| ≤ D*e := by
    unfold q p
    rw [oyConsecutiveScaledPinWeight_eq_exit hN ((half_pos ht).trans_le hs'),
      oyConsecutiveScaledPinWeight_eq_exit hN ((half_pos ht).trans_le hs)]
    change |v₀*_-v₀*_| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg hv.le]
    have h := hTime hN hτ (min_le_right _ _) ((min_le_left _ _).trans hs')
      ((min_le_left _ _).trans hs) k (oyConsecutiveParticleConfiguration m 0)
    rw [abs_sub_comm s' s] at h
    exact (mul_le_mul_of_nonneg_left h hv.le).trans_eq (by unfold D e E; ring)
  have hDiff : |x-y| ≤ (B/δ^(E+1))*e := by
    have h := hTime hN hδ hδ₁ hds hds' k b
    rwa [show s-v-(s'-v) = s-s' by ring] at h
  have hy : |y| ≤ A/δ^(E+1) := by
    refine (hSize hN hδ hδ₁ hds' k k b).1.trans ?_
    exact div_le_div_of_nonneg_left hA.le (pow_pos hδ _)
      (pow_le_pow_of_le_one hδ.le hδ₁ (Nat.le_succ E))
  change |x/p-y/q| ≤ _
  rw [show x/p-y/q = (x-y)/p+y*((q-p)/(p*q)) by field_simp [hp.ne',hq.ne']; ring]
  calc
    _ ≤ |x-y|/p + |y| * (|q-p|/(p*q)) := by
      simpa only [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (mul_pos hp hq)] using
        abs_add_le ((x-y)/p) (y*((q-p)/(p*q)))
    _ ≤ ((B/δ^(E+1))*e)/a+(A/δ^(E+1))*((D*e)/a^2) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hDiff hp.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg (by positivity) he) ha hk)
      · apply mul_le_mul hy _ (div_nonneg (abs_nonneg _) (mul_pos hp hq).le) (by positivity)
        exact (div_le_div_of_nonneg_right hPin (mul_pos hp hq).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hD.le he) (sq_pos_of_pos ha)
            (by rw [pow_two]; exact mul_le_mul hk hk' ha.le hp.le))
    _ = _ := by change _ = ((B/a+A*D/a^2)/δ^(E+1))*e; ring

/-- Before the nearer endpoint time, the two actual pinned cylinder laws
have identical Dyson prefixes and differ only by the exit time weight. -/
theorem exists_eventually_oyPoissonBridgeCylinderMass_duration_sub_le_dyson
    {m : ℕ} {t R B : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (k : ℕ) (x y : ℝ), |oyConsecutivePinCenter N t k| ≤ R → |x| ≤ B → |y| ≤ B →
      let s := t+x/√(N:ℝ)
      let s' := t+y/√(N:ℝ)
      t/2 ≤ s → t/2 ≤ s' →
      ∀ {r : ℕ} (q : Fin (r+1) → ℝ) (b : Fin (r+1) → OYParticleConfiguration m),
        Monotone q → 0 ≤ q 0 → q (Fin.last r) ≤ min s s'-δ →
        |oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s
            (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) b-
          oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s'
            (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) b| ≤
          (C/δ^(oyConsecutiveExitExponent m+1)) * |x-y| *
            oyPoissonDysonCylinderMass (N:ℝ≥0) q (oyConsecutiveParticleConfiguration m 0) b := by
  obtain ⟨A,hA,hLow⟩ := exists_eventually_oyConsecutiveScaledPinWeight_duration_lower (m := m) ht hR hB
  obtain ⟨C,hC,hExit⟩ := exists_oyConsecutiveExitLikelihood_duration_sub_le (m := m) ht hA
  let a := oyConsecutiveParticleConfiguration m 0
  let v := oyParticleVandermonde a
  have hv : 0 < v := oyParticleVandermonde_pos a
  refine ⟨v*C,mul_pos hv hC,?_⟩
  filter_upwards [hLow,eventually_gt_atTop (0:ℕ)] with N hLowN hN
  intro δ hδ hδ₁ k x y hk hx hy s s' hs hs' r q b hq h₀ hLast
  let Q := oyPoissonDysonCylinderMass (N:ℝ≥0) q a b
  have hQ : 0 ≤ Q := by
    unfold Q oyPoissonDysonCylinderMass
    exact mul_nonneg (oyPoissonDysonTransition_nonneg _ h₀ _ _)
      (prod_nonneg fun j _ ↦ oyPoissonDysonTransition_nonneg _ (sub_nonneg.mpr (hq j.castSucc_le_succ)) _ _)
  have hsT : q (Fin.last r) < s := by
    have h := hLast.trans (sub_le_sub_right (min_le_left s s') δ)
    linarith only [h,hδ]
  have hs'T : q (Fin.last r) < s' := by
    have h := hLast.trans (sub_le_sub_right (min_le_right s s') δ)
    linarith only [h,hδ]
  have h := hExit hN hδ hδ₁ hs hs' hLast k (hLowN k x hk hx) (hLowN k y hk hy) (b (Fin.last r))
  have hS : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have he : √(N:ℝ)*|s-s'| = |x-y| := by
    change √(N:ℝ)*|(t+x/√(N:ℝ))-(t+y/√(N:ℝ))| = _
    rw [show (t+x/√(N:ℝ))-(t+y/√(N:ℝ)) = (x-y)/√(N:ℝ) by ring,
      abs_div,abs_of_pos hS]
    field_simp
  rw [he] at h
  rw [oyPoissonNonintersectingBridgeCylinderMass_eq_dyson_exitLikelihood hN q hsT,
    oyPoissonNonintersectingBridgeCylinderMass_eq_dyson_exitLikelihood hN q hs'T]
  change |Q*v*_-Q*v*_| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hQ hv.le)]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hQ hv.le)).trans_eq (by ring)

end HalfSpaceKPZ.Polymer
