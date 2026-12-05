module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonPrefixDomination

/-! # Terminal likelihood increments for consecutive Poisson bridge pins -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- The double-pin diffusive normalization at particle rank `m`. -/
@[expose] def oyConsecutivePinScale (m N : ℕ) : ℝ :=
  ∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val

/-- The exact exit weight after removing both the Vandermonde of the open
configuration and the double-pin power of the lattice spacing. -/
@[expose] def oyConsecutiveScaledExitWeight {m : ℕ} (N : ℕ) (d : ℝ) (k : ℕ)
    (c : OYParticleConfiguration m) : ℝ :=
  (∏ i : Fin m, (d^i.val)⁻¹) * ∏ j : Fin m,
    √(N:ℝ)*oyPoissonAtom ((N:ℝ)*d).toNNReal ((k:ℤ)+(m-1:ℕ)-(c.level j:ℤ))

/-- The actual normalized pin determinant at the diffusive scale. -/
@[expose] def oyConsecutiveScaledPinWeight (m N : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  oyConsecutivePinScale m N *
    oyPoissonNonintersectingTransition (N:ℝ≥0) t (oyConsecutiveParticleConfiguration m 0)
      (oyConsecutiveParticleConfiguration m k)

/-- The terminal likelihood relative to the Vandermonde Doob prefix. -/
@[expose] def oyConsecutiveExitLikelihood {m : ℕ} (N : ℕ) (t d : ℝ) (k : ℕ)
    (c : OYParticleConfiguration m) : ℝ :=
  oyConsecutiveScaledExitWeight N d k c / oyConsecutiveScaledPinWeight m N t k

/-- The terminal factorization uses zero-extended integer atoms. It holds
also for an intermediate level lying above the whole terminal block. -/
theorem oyConsecutivePinScale_mul_killed_exit {m N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d)
    (k : ℕ) (c : OYParticleConfiguration m) :
    oyConsecutivePinScale m N *
      oyPoissonNonintersectingTransition (N:ℝ≥0) d c (oyConsecutiveParticleConfiguration m k) =
      oyParticleVandermonde c * oyConsecutiveScaledExitWeight N d k c := by
  let R := ((N:ℝ)*d).toNNReal
  let K := k+(m-1)
  let b := oyConsecutiveParticleConfiguration m k
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hN'' : 0 < (N:ℝ≥0) := Nat.cast_pos.mpr hN
  have hR : 0 < R := Real.toNNReal_pos.mpr (mul_pos hN' hd)
  by_cases hGood : ∀ j, c.level j ≤ K
  · have hV : (Matrix.vandermonde fun j : Fin m ↦ ((K-c.level j.rev:ℕ):ℝ)).det = oyParticleVandermonde c := by
      have he : (fun j : Fin m ↦ ((K-c.level j.rev:ℕ):ℝ)) = fun j ↦ (K:ℝ)-(c.level j.rev:ℝ) :=
        funext fun j ↦ Nat.cast_sub (hGood j.rev)
      rw [he,oyParticleVandermonde]
      exact det_vandermonde_reflect_reverse (fun j : Fin m ↦ (c.level j:ℝ)) (K:ℝ)
    have hP : (∏ j : Fin m, (poissonMeasure R).real {K-c.level j.rev}) =
        ∏ j : Fin m, (poissonMeasure R).real {K-c.level j} :=
      Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
    have hExit : oyPoissonNonintersectingTransition (N:ℝ≥0) d c b =
        (∏ i : Fin m, ((R:ℝ)^i.val)⁻¹) * oyParticleVandermonde c *
          (∏ j : Fin m, (poissonMeasure R).real {K-c.level j}) := by
      change (Matrix.of fun i j : Fin m ↦ oyPoissonAtom R ((k+j.val:ℕ)-(c.level i:ℤ))).det = _
      rw [det_oyPoissonAtom_consecutiveEnd_reflect R k c.level hGood,
        det_oyPoissonAtom_consecutiveStart hR (fun j ↦ K-c.level j.rev),hV,hP]
    have hScale : (∏ i : Fin m, (N:ℝ)^i.val) * (∏ i : Fin m, ((R:ℝ)^i.val)⁻¹) =
        ∏ i : Fin m, (d^i.val)⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [show (R:ℝ) = (N:ℝ)*d from Real.coe_toNNReal _ (mul_pos hN' hd).le,mul_pow,mul_inv,
        ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hN'.ne'),one_mul]
    have hAtom (j : Fin m) :
        oyPoissonAtom R ((k:ℤ)+(m-1:ℕ)-(c.level j:ℤ)) = (poissonMeasure R).real {K-c.level j} := by
      rw [show (k:ℤ)+(m-1:ℕ)-(c.level j:ℤ) = ((K-c.level j:ℕ):ℤ) by
        rw [Int.natCast_sub (hGood j)]; simp [K],oyPoissonAtom_natCast]
    change oyConsecutivePinScale m N * oyPoissonNonintersectingTransition (N:ℝ≥0) d c b = _
    rw [hExit]
    simp only [oyConsecutivePinScale,oyConsecutiveScaledExitWeight,← show R = ((N:ℝ)*d).toNNReal from rfl,
      hAtom,Finset.prod_mul_distrib,← hScale]
    ring
  · push Not at hGood
    obtain ⟨j,hj⟩ := hGood
    have hb : b.level j ≤ K := by
      dsimp [b,K,oyConsecutiveParticleConfiguration]
      have := j.isLt
      omega
    have hZero : oyPoissonNonintersectingTransition (N:ℝ≥0) d c b = 0 := by
      have hPos := oyPoissonNonintersectingTransition_pos_iff hN'' (s := 0) (t := d) hd c b
      have hNn := oyPoissonNonintersectingTransition_nonneg (N:ℝ≥0) (s := 0) (t := d) hd.le c b
      rw [sub_zero] at hPos hNn
      exact le_antisymm (le_of_not_gt fun h ↦ (hj.not_ge ((hPos.mp h j).trans hb))) hNn
    have hAtomZero : oyPoissonAtom R ((k:ℤ)+(m-1:ℕ)-(c.level j:ℤ)) = 0 := by
      unfold oyPoissonAtom
      have hLt : (k:ℤ)+(m-1:ℕ)-(c.level j:ℤ) < 0 := by dsimp [K] at hj; omega
      rw [ite_eq_right (not_le.mpr hLt)]
    have hScaling : oyConsecutiveScaledExitWeight N d k c = 0 := by
      unfold oyConsecutiveScaledExitWeight
      have hp : (∏ i : Fin m, √(N:ℝ)*oyPoissonAtom R ((k:ℤ)+(m-1:ℕ)-(c.level i:ℤ))) = 0 :=
        prod_eq_zero (mem_univ j) (by rw [hAtomZero,mul_zero])
      change _ * (∏ i : Fin m, √(N:ℝ)*oyPoissonAtom R ((k:ℤ)+(m-1:ℕ)-(c.level i:ℤ))) = _
      rw [hp,mul_zero]
    change oyConsecutivePinScale m N * oyPoissonNonintersectingTransition (N:ℝ≥0) d c b = _
    rw [hZero,hScaling,mul_zero,mul_zero]

theorem oyConsecutiveScaledPinWeight_eq_exit {m N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    oyConsecutiveScaledPinWeight m N t k =
      oyParticleVandermonde (oyConsecutiveParticleConfiguration m 0) *
        oyConsecutiveScaledExitWeight N t k (oyConsecutiveParticleConfiguration m 0) :=
  oyConsecutivePinScale_mul_killed_exit hN ht k (oyConsecutiveParticleConfiguration m 0)

theorem oyConsecutiveExitLikelihood_eq_transition_ratio {m N : ℕ} (hN : 0 < N)
    {t d : ℝ} (hd : 0 < d) (k : ℕ) (c : OYParticleConfiguration m) :
    oyConsecutiveExitLikelihood N t d k c =
      oyPoissonNonintersectingTransition (N:ℝ≥0) d c (oyConsecutiveParticleConfiguration m k) /
        (oyParticleVandermonde c *
          oyPoissonNonintersectingTransition (N:ℝ≥0) t (oyConsecutiveParticleConfiguration m 0)
            (oyConsecutiveParticleConfiguration m k)) := by
  have hJ : 0 < oyConsecutivePinScale m N := by
    unfold oyConsecutivePinScale
    exact prod_pos fun i _ ↦ mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hN)) (pow_pos (Nat.cast_pos.mpr hN) _)
  have hV := (oyParticleVandermonde_pos c).ne'
  have h := oyConsecutivePinScale_mul_killed_exit hN hd k c
  unfold oyConsecutiveExitLikelihood oyConsecutiveScaledPinWeight
  rw [show oyConsecutiveScaledExitWeight N d k c =
    (oyConsecutivePinScale m N * oyPoissonNonintersectingTransition (N:ℝ≥0) d c
      (oyConsecutiveParticleConfiguration m k))/oyParticleVandermonde c by rw [h]; field_simp [hV]]
  rw [mul_div_assoc,mul_div_mul_left _ _ hJ.ne',div_div]

theorem abs_prod_sub_prod_le_card {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    {A D : ℝ} (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hf : ∀ i ∈ S, |f i| ≤ A) (hg : ∀ i ∈ S, |g i| ≤ A)
    (hd : ∀ i ∈ S, |f i-g i| ≤ D) :
    |(∏ i ∈ S, f i)-(∏ i ∈ S, g i)| ≤ (S.card:ℝ)*A^S.card*D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
    let F := ∏ j ∈ S, f j
    let G := ∏ j ∈ S, g j
    have hA₀ : 0 ≤ A := zero_le_one.trans hA
    have hF : |F| ≤ A^S.card := by
      rw [show |F| = ∏ j ∈ S, |f j| from abs_prod _ _,← prod_const]
      exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j hj ↦ hf j (mem_insert_of_mem hj))
    have hDiff := ih (fun j hj ↦ hf j (mem_insert_of_mem hj))
      (fun j hj ↦ hg j (mem_insert_of_mem hj)) (fun j hj ↦ hd j (mem_insert_of_mem hj))
    change |f i*F-g i*G| ≤ _
    rw [show f i*F-g i*G = (f i-g i)*F+g i*(F-G) by ring]
    calc
      _ ≤ |f i-g i| * |F| + |g i| * |F-G| := by
        simpa only [abs_mul] using abs_add_le ((f i-g i)*F) (g i*(F-G))
      _ ≤ D*A^S.card+A*((S.card:ℝ)*A^S.card*D) :=
        add_le_add (mul_le_mul (hd i (mem_insert_self _ _)) hF (abs_nonneg _) hD)
          (mul_le_mul (hg i (mem_insert_self _ _)) hDiff (abs_nonneg _) hA₀)
      _ ≤ D*A^(S.card+1)+A*((S.card:ℝ)*A^S.card*D) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (Nat.le_succ _)) hD) le_rfl
      _ = _ := by rw [pow_succ]; ring

private theorem diffusive_atom_shift_le_aux {C : ℝ}
    (h : ∀ (u : ℝ≥0), 0 < u → ∀ i j : ℤ,
      |oyPoissonAtom u i-oyPoissonAtom u j| ≤ C*|(i:ℝ)-(j:ℝ)|/(u:ℝ))
    {N d : ℝ} (hN : 0 < N) (hd : 0 < d) (i j : ℤ) :
    |√N*oyPoissonAtom (N*d).toNNReal i-√N*oyPoissonAtom (N*d).toNNReal j| ≤
      (C/d)*(|(i:ℝ)-(j:ℝ)|/√N) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg N)]
  have hR : 0 < (N*d).toNNReal := Real.toNNReal_pos.mpr (mul_pos hN hd)
  refine (mul_le_mul_of_nonneg_left (h _ hR i j) (sqrt_nonneg N)).trans_eq ?_
  rw [Real.coe_toNNReal _ (mul_pos hN hd).le]
  field_simp [hN.ne', (sqrt_pos.mpr hN).ne', hd.ne']
  ring_nf
  rw [Real.sq_sqrt hN.le]
  ring

/-- A convenient inverse-duration exponent for a rank-`m` exit transition. -/
@[expose] def oyConsecutiveExitExponent (m : ℕ) : ℕ :=
  (∑ i : Fin m, i.val)+m

/-- Size and displacement bounds on the scaled exit factor, uniformly over
all ordered intermediate configurations and all terminal grid points. -/
theorem exists_oyConsecutiveScaledExitWeight_bound {m : ℕ} :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ {N : ℕ}, 0 < N → ∀ {δ d : ℝ},
      0 < δ → δ ≤ 1 → δ ≤ d → ∀ (k l : ℕ) (c : OYParticleConfiguration m),
      |oyConsecutiveScaledExitWeight N d k c| ≤ A/δ^oyConsecutiveExitExponent m ∧
      |oyConsecutiveScaledExitWeight N d k c-oyConsecutiveScaledExitWeight N d l c| ≤
        (D/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ)) := by
  obtain ⟨A,hA,hAtom⟩ := exists_diffusivePoissonAtom_le_inv_sqrt
  obtain ⟨D,hD,hDiff⟩ := exists_oyPoissonAtom_sub_le_inv
  let U := max A 1
  have hU : 0 < U := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨U^m,((m:ℝ)+1)*U^m*D,by positivity,by positivity,?_⟩
  intro N hN δ d hδ hδ₁ hδd k l c
  let H := ∏ i : Fin m, (d^i.val)⁻¹
  let J := ∑ i : Fin m, i.val
  let S (k : ℕ) (j : Fin m) := √(N:ℝ)*oyPoissonAtom ((N:ℝ)*d).toNNReal
    ((k:ℤ)+(m-1:ℕ)-(c.level j:ℤ))
  let e := |(k:ℝ)-(l:ℝ)|/√(N:ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  have hd := hδ.trans_le hδd
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hH : 0 ≤ H := by unfold H; positivity
  have hHi : H ≤ δ⁻¹^J := by
    unfold J
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hd.le) (inv_anti₀ hδ hδd) _)
  have hK : 1 ≤ U/δ := (le_div_iff₀ hδ).mpr (by rw [one_mul]; exact hδ₁.trans (le_max_right _ _))
  have hS (k : ℕ) (j : Fin m) : |S k j| ≤ U/δ := by
    have hS₀ : 0 ≤ S k j := mul_nonneg (sqrt_nonneg _) (oyPoissonAtom_nonneg _ _)
    rw [abs_of_nonneg hS₀]
    refine (hAtom _ _ hN' hd _).trans ?_
    have hRoot : δ ≤ √d := (le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_of_le_one_right hδ.le hδ₁)).trans
      (sqrt_le_sqrt hδd)
    exact (div_le_div_of_nonneg_left hA.le hδ hRoot).trans
      (div_le_div_of_nonneg_right (le_max_left A 1) hδ.le)
  have hL (j : Fin m) : |S k j-S l j| ≤ (D/δ)*e := by
    have he' : |(↑((k:ℤ)+(m-1:ℕ)-(c.level j:ℤ)):ℝ)-
        (↑((l:ℤ)+(m-1:ℕ)-(c.level j:ℤ)):ℝ)| = |(k:ℝ)-(l:ℝ)| := by
      congr 1
      push_cast
      ring
    exact (diffusive_atom_shift_le_aux hDiff hN' hd _ _).trans (by
      rw [he']; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD.le hδ hδd) he)
  have hu : 0 ≤ U/δ := by positivity
  have hProd : |∏ j : Fin m, S k j| ≤ (U/δ)^m := by
    rw [abs_prod,← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hS k j)
  have hCoeff : |(∏ j : Fin m, S k j)-(∏ j : Fin m, S l j)| ≤ (m:ℝ)*(U/δ)^m*((D/δ)*e) := by
    simpa only [card_univ,Fintype.card_fin] using abs_prod_sub_prod_le_card univ (S k) (S l) hK
      (mul_nonneg (by positivity) he) (fun _ _ ↦ hS _ _) (fun _ _ ↦ hS _ _) (fun _ _ ↦ hL _)
  change |H*(∏ j, S k j)| ≤ _ ∧ |H*(∏ j, S k j)-H*(∏ j, S l j)| ≤ _
  constructor
  · rw [abs_mul,abs_of_nonneg hH]
    refine (mul_le_mul hHi hProd (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hδ.le) _)).trans_eq ?_
    change δ⁻¹^J*(U/δ)^m = U^m/δ^(J+m)
    rw [div_pow,inv_pow,pow_add]
    field_simp [hδ.ne']
  · rw [← mul_sub,abs_mul,abs_of_nonneg hH]
    refine (mul_le_mul hHi hCoeff (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hδ.le) _)).trans ?_
    calc
      _ = (((m:ℝ)*U^m*D)/δ^(J+m+1))*e := by
        rw [div_pow,inv_pow,pow_succ,pow_add]
        field_simp [hδ.ne']
      _ ≤ _ := by
        change _ ≤ ((((m:ℝ)+1)*U^m*D)/δ^(J+m+1))*e
        gcongr
        linarith

/-- The scaled two-pin determinant has a uniform Lipschitz bound in the
diffusive final grid position at each fixed positive time. -/
theorem exists_oyConsecutiveScaledPinWeight_sub_le {m : ℕ} {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ k l : ℕ,
      |oyConsecutiveScaledPinWeight m N t k-oyConsecutiveScaledPinWeight m N t l| ≤
        C*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ)) := by
  obtain ⟨A,B,hA,hB,hExit⟩ := exists_oyConsecutiveScaledExitWeight_bound (m := m)
  let τ := min t 1
  let c := oyConsecutiveParticleConfiguration m 0
  let v := oyParticleVandermonde c
  have hτ : 0 < τ := lt_min ht zero_lt_one
  have hv := oyParticleVandermonde_pos c
  refine ⟨v*(B/τ^(oyConsecutiveExitExponent m+1)),by positivity,?_⟩
  intro N hN k l
  rw [oyConsecutiveScaledPinWeight_eq_exit hN ht,oyConsecutiveScaledPinWeight_eq_exit hN ht]
  change |v*_-v*_| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hv.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hExit hN hτ (min_le_right _ _) (min_le_left _ _) k l c).2) hv.le

/-- A positive normalized pin lower bound turns the exact terminal
likelihood into a diffusive-Lipschitz function of the terminal grid point. -/
theorem exists_oyConsecutiveExitLikelihood_sub_le {m : ℕ} {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ {δ d : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ d →
      ∀ k l : ℕ, a ≤ oyConsecutiveScaledPinWeight m N t k → a ≤ oyConsecutiveScaledPinWeight m N t l →
        ∀ c : OYParticleConfiguration m,
          |oyConsecutiveExitLikelihood N t d k c-oyConsecutiveExitLikelihood N t d l c| ≤
            (C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ)) := by
  obtain ⟨A,B,hA,hB,hExit⟩ := exists_oyConsecutiveScaledExitWeight_bound (m := m)
  let E := oyConsecutiveExitExponent m
  let τ := min t 1
  let v := oyParticleVandermonde (oyConsecutiveParticleConfiguration m 0)
  let D := v*(B/τ^(E+1))
  have hτ : 0 < τ := lt_min ht zero_lt_one
  have hv : 0 < v := oyParticleVandermonde_pos _
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B/a+A*D/a^2,by positivity,?_⟩
  intro N hN δ d hδ hδ₁ hδd k l hk hl c
  let e := |(k:ℝ)-(l:ℝ)|/√(N:ℝ)
  let p := oyConsecutiveScaledPinWeight m N t k
  let q := oyConsecutiveScaledPinWeight m N t l
  let x := oyConsecutiveScaledExitWeight N d k c
  let y := oyConsecutiveScaledExitWeight N d l c
  have he : 0 ≤ e := by unfold e; positivity
  have hp : 0 < p := ha.trans_le hk
  have hq : 0 < q := ha.trans_le hl
  have hPin : |q-p| ≤ D*e := by
    unfold q p
    rw [oyConsecutiveScaledPinWeight_eq_exit hN ht,oyConsecutiveScaledPinWeight_eq_exit hN ht]
    change |v*_-v*_| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg hv.le]
    exact (mul_le_mul_of_nonneg_left ((hExit hN hτ (min_le_right _ _) (min_le_left _ _) l k _).2) hv.le).trans_eq (by simp only [e,abs_sub_comm (l:ℝ) _,D,E]; ring)
  have hDiff : |x-y| ≤ (B/δ^(E+1))*e := (hExit hN hδ hδ₁ hδd k l c).2
  have hy : |y| ≤ A/δ^(E+1) := by
    refine (hExit hN hδ hδ₁ hδd l k c).1.trans ?_
    change A/δ^E ≤ A/δ^(E+1)
    exact div_le_div_of_nonneg_left hA.le (pow_pos hδ _) (pow_le_pow_of_le_one hδ.le hδ₁ (Nat.le_succ E))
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
            (by rw [pow_two]; exact mul_le_mul hk hl ha.le hp.le))
    _ = _ := by change _ = ((B/a+A*D/a^2)/δ^(E+1))*e; ring

/-- Exact density of a pinned cylinder relative to the unpinned Vandermonde
chain, including intermediate configurations of zero pinned mass. -/
theorem oyPoissonNonintersectingBridgeCylinderMass_eq_dyson_exitLikelihood
    {m r N : ℕ} (hN : 0 < N) {t : ℝ} (q : Fin (r+1) → ℝ)
    (hT : q (Fin.last r) < t) (k : ℕ) (c : Fin (r+1) → OYParticleConfiguration m) :
    oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
      (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) c =
    oyPoissonDysonCylinderMass (N:ℝ≥0) q (oyConsecutiveParticleConfiguration m 0) c *
      oyParticleVandermonde (oyConsecutiveParticleConfiguration m 0) *
      oyConsecutiveExitLikelihood N t (t-q (Fin.last r)) k (c (Fin.last r)) := by
  let a := oyConsecutiveParticleConfiguration m 0
  let b := oyConsecutiveParticleConfiguration m k
  let z := c (Fin.last r)
  let F := oyPoissonNonintersectingTransition (N:ℝ≥0) (q 0) a (c 0) *
    (∏ j : Fin r, oyPoissonNonintersectingTransition (N:ℝ≥0) (q j.succ-q j.castSucc)
      (c j.castSucc) (c j.succ))
  let E := oyPoissonNonintersectingTransition (N:ℝ≥0) (t-q (Fin.last r)) z b
  let P := oyPoissonNonintersectingTransition (N:ℝ≥0) t a b
  let v := oyParticleVandermonde z
  let w := oyParticleVandermonde a
  rw [oyPoissonDysonCylinderMass_eq_killed_product,
    oyConsecutiveExitLikelihood_eq_transition_ratio hN (sub_pos.mpr hT)]
  unfold oyPoissonNonintersectingBridgeCylinderMass
  change F*E/P = F*(v/w)*w*(E/(v*P))
  symm
  calc
    _ = (F*E/P)*((w⁻¹*w)*(v*v⁻¹)) := by simp only [div_eq_mul_inv,mul_inv]; ring
    _ = _ := by rw [inv_mul_cancel₀ (oyParticleVandermonde_pos a).ne',
      mul_inv_cancel₀ (oyParticleVandermonde_pos z).ne',one_mul,mul_one]

/-- On a prefix cut away from the terminal time, the difference of two
pinned cylinder masses is dominated by a terminal-grid increment times the
unpinned cylinder mass. The estimate is uniform in the number of cuts. -/
theorem exists_oyPoissonBridgeCylinderMass_terminal_sub_le_dyson {m : ℕ} {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ k l : ℕ, a ≤ oyConsecutiveScaledPinWeight m N t k → a ≤ oyConsecutiveScaledPinWeight m N t l →
        ∀ {r : ℕ} (q : Fin (r+1) → ℝ) (c : Fin (r+1) → OYParticleConfiguration m),
          Monotone q → 0 ≤ q 0 → q (Fin.last r) ≤ t-δ →
          |oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
              (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) c-
            oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
              (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m l) c| ≤
          (C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))*
            oyPoissonDysonCylinderMass (N:ℝ≥0) q (oyConsecutiveParticleConfiguration m 0) c := by
  obtain ⟨C,hC,hL⟩ := exists_oyConsecutiveExitLikelihood_sub_le (m := m) ht ha
  let b := oyConsecutiveParticleConfiguration m 0
  let v := oyParticleVandermonde b
  have hv := oyParticleVandermonde_pos b
  refine ⟨v*C, mul_pos hv hC,?_⟩
  intro N hN δ hδ hδ₁ k l hk hl r q c hq h₀ hT
  let Q := oyPoissonDysonCylinderMass (N:ℝ≥0) q b c
  have hQ : 0 ≤ Q := by
    unfold Q oyPoissonDysonCylinderMass
    exact mul_nonneg (oyPoissonDysonTransition_nonneg _ h₀ _ _)
      (prod_nonneg fun j _ ↦ oyPoissonDysonTransition_nonneg _ (sub_nonneg.mpr (hq j.castSucc_le_succ)) _ _)
  have hT' : q (Fin.last r) < t := by linarith
  rw [oyPoissonNonintersectingBridgeCylinderMass_eq_dyson_exitLikelihood hN q hT',
    oyPoissonNonintersectingBridgeCylinderMass_eq_dyson_exitLikelihood hN q hT']
  change |Q*v*_-Q*v*_| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hQ hv.le)]
  exact (mul_le_mul_of_nonneg_left (hL hN hδ hδ₁ (by linarith : δ ≤ t-q (Fin.last r))
    k l hk hl _) (mul_nonneg hQ hv.le)).trans_eq (by change Q*v*_ = ((v*C)/_)*_*Q; ring)

end HalfSpaceKPZ.Polymer
