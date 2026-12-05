module

public import HalfSpaceKPZ.Polymer.OConnellYorKrawtchouk
public import HalfSpaceKPZ.Polymer.OConnellYorBinomialPolynomialEnvelope
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Choose.Bounds

/-! # Polynomial growth of each fixed Krawtchouk degree -/

noncomputable section

public section

open Finset Real Set Polynomial

namespace HalfSpaceKPZ.Polymer

private theorem abs_eval_esymm_le_pow_of_powerSums {I : Type*} [Fintype I]
    (a : I → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hPower : ∀ k : ℕ, 0 < k → |∑ i, (a i)^k| ≤ R^k) (d : ℕ) :
    |MvPolynomial.eval a (MvPolynomial.esymm I ℝ d)| ≤ R^d := by
  classical
  let E (k : ℕ) := MvPolynomial.eval a (MvPolynomial.esymm I ℝ k)
  change |E d| ≤ R^d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h₀ : d = 0
    · subst d; simp [E]
    · let A := (Finset.antidiagonal d).filter (fun s ↦ s.1 < d)
      let W (b : ℕ × ℕ) := (-1:ℝ)^b.1 * E b.1 * (∑ i, (a i)^b.2)
      have he : (d:ℝ)*E d = (-1:ℝ)^(d+1)*∑ b ∈ A, W b := by
        have h := congrArg (MvPolynomial.eval a) (MvPolynomial.mul_esymm_eq_sum I ℝ d)
        simpa only [E,A,W,MvPolynomial.psum,map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,MvPolynomial.eval_X] using h
      have hCard : A.card ≤ d := by
        have h := card_le_card_of_injOn Prod.fst (s := A) (t := range d) (fun b hb ↦
          Finset.mem_range.mpr (mem_filter.mp hb).2) (fun u hu v hv hev ↦ by
            have hu' := Finset.mem_antidiagonal.mp (mem_filter.mp hu).1
            have hv' := Finset.mem_antidiagonal.mp (mem_filter.mp hv).1
            exact Prod.ext hev (by omega))
        rwa [card_range] at h
      have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀)
      apply (mul_le_mul_iff_right₀ hD).mp
      calc
        (d:ℝ)*|E d| = |(d:ℝ)*E d| := by rw [abs_mul,abs_of_nonneg hD.le]
        _ = |∑ b ∈ A, W b| := by rw [he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        _ ≤ ∑ b ∈ A, |W b| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ A, R^d := by
          refine sum_le_sum fun b hb ↦ ?_
          have hbd := (mem_filter.mp hb).2
          have hs := Finset.mem_antidiagonal.mp (mem_filter.mp hb).1
          have hb' : 0 < b.2 := by omega
          dsimp only [W]
          rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← hs,pow_add]
          exact mul_le_mul (ih b.1 hbd) (hPower b.2 hb') (abs_nonneg _) (pow_nonneg hR _)
        _ ≤ (d:ℝ)*R^d := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (pow_nonneg hR _)

private theorem eval_esymm_eq_coeff_product {I : Type*} [Fintype I] (a : I → ℝ)
    {d : ℕ} (hd : d ≤ Fintype.card I) :
    MvPolynomial.eval a (MvPolynomial.esymm I ℝ d) =
      (∏ i : I, ((1:ℝ[X])+Polynomial.C (a i)*Polynomial.X)).coeff d := by
  classical
  let P : ℝ[X] := ∏ i : I, (Polynomial.X + Polynomial.C (a i))
  let revHom : ℝ[X] →* ℝ[X] := {
    toFun := Polynomial.reverse
    map_one' := by rw [← Polynomial.C_1,Polynomial.reverse_C]
    map_mul' := Polynomial.reverse_mul_of_domain }
  have hRev : P.reverse = ∏ i : I, ((1:ℝ[X])+Polynomial.C (a i)*Polynomial.X) := by
    change revHom (∏ i : I, (Polynomial.X+Polynomial.C (a i))) = _
    rw [map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    change (Polynomial.X+Polynomial.C (a i)).reverse = _
    rw [Polynomial.reverse,Polynomial.natDegree_X_add_C,Polynomial.reflect_add,
      Polynomial.reflect_one_X,Polynomial.reflect_C,pow_one]
  have hDeg : P.natDegree = Fintype.card I := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_add_C _)]
    simp
  rw [← hRev,Polynomial.coeff_reverse,hDeg,Polynomial.revAt_le hd]
  have hb : Fintype.card I-d ≤ (univ : Finset I).card := by simp
  rw [show P = ∏ i ∈ (univ : Finset I), (Polynomial.X+Polynomial.C (a i)) from rfl,
    Finset.prod_X_add_C_coeff _ a hb]
  simp only [card_univ,Nat.sub_sub_self hd,MvPolynomial.esymm,map_sum,map_prod,MvPolynomial.eval_X]

/-- Each fixed Krawtchouk coefficient grows only polynomially at the
binomial diffusive scale, with constants independent of the binomial cut. -/
theorem abs_oyKrawtchoukValue_le_diffusive_pow {K d x : ℕ} (hd : d ≤ K) (hx : x ≤ K)
    {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hV : 1 ≤ (K:ℝ)*p*(1-p)) :
    |oyKrawtchoukValue K d x p| ≤
      (2*√((K:ℝ)*p*(1-p))*(1+|(x:ℝ)-(K:ℝ)*p|/√((K:ℝ)*p*(1-p))))^d := by
  let I := Fin x ⊕ Fin (K-x)
  let a : I → ℝ := Sum.elim (fun _ ↦ 1-p) (fun _ ↦ -p)
  let V := (K:ℝ)*p*(1-p)
  let D := (x:ℝ)-(K:ℝ)*p
  let R := 1+√V+|D|
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  have hR : 0 ≤ R := by unfold R; positivity
  have hR₁ : 1 ≤ R := by unfold R; linarith [Real.sqrt_nonneg V,abs_nonneg D]
  have hCard : Fintype.card I = K := by simp [I,Nat.add_sub_of_le hx]
  have hSum (k : ℕ) : (∑ i, (a i)^k) = (x:ℝ)*(1-p)^k+((K-x:ℕ):ℝ)*(-p)^k := by
    simp only [I,Fintype.sum_sum_type,a,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h1 : (∑ i, (a i)^1) = D := by rw [hSum,Nat.cast_sub hx]; unfold D; ring
  have h2 : (∑ i, |a i|^2) = V+(1-2*p)*D := by
    simp_rw [sq_abs,hSum,Nat.cast_sub hx]
    unfold V D
    ring
  have hba (i : I) : |a i| ≤ 1 := by
    cases i with
    | inl i => change |1-p| ≤ 1; rw [abs_of_nonneg (sub_nonneg.mpr hp.2.le)]; linarith [hp.1]
    | inr i => change |-p| ≤ 1; rw [abs_neg,abs_of_pos hp.1]; exact hp.2.le
  have hPS (k : ℕ) (hk : 0 < k) : |∑ i, (a i)^k| ≤ R^k := by
    by_cases h : k = 1
    · rw [h,h1,pow_one]
      unfold R
      linarith [Real.sqrt_nonneg V]
    have hk' : 2 ≤ k := by omega
    have hAbs : |1-2*p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩
    have hD : (1-2*p)*D ≤ |D| := by
      calc
        _ ≤ |(1-2*p)*D| := le_abs_self _
        _ ≤ 1*|D| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hAbs (abs_nonneg _)
        _ = _ := one_mul _
    calc
      _ ≤ ∑ i, |(a i)^k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a i|^2 := sum_le_sum fun i _ ↦ by rw [abs_pow]; exact pow_le_pow_of_le_one (abs_nonneg _) (hba i) hk'
      _ ≤ V+|D| := by rw [h2]; linarith only [hD]
      _ ≤ R^2 := by unfold R; nlinarith [Real.sq_sqrt hV₀.le,Real.sqrt_nonneg V,abs_nonneg D]
      _ ≤ R^k := pow_le_pow_right₀ hR₁ hk'
  have hCoeff := (eval_esymm_eq_coeff_product a (by rwa [hCard] : d ≤ Fintype.card I)).symm
  have hGen : (∏ i : I, ((1:ℝ[X])+Polynomial.C (a i)*Polynomial.X)) =
      oyKrawtchoukGenerating K x (Polynomial.C p) Polynomial.X := by
    simp only [I,Fintype.prod_sum_type,a,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
      oyKrawtchoukGenerating,map_add,map_one,map_neg,neg_mul,sub_eq_add_neg]
  change |(oyKrawtchoukGenerating K x (Polynomial.C p) Polynomial.X).coeff d| ≤ _
  rw [← hGen,hCoeff]
  have hRoot : 0 < √V := Real.sqrt_pos.mpr hV₀
  have hRoot₁ : 1 ≤ √V := Real.one_le_sqrt.mpr hV
  refine (abs_eval_esymm_le_pow_of_powerSums a hR hPS d).trans ?_
  apply pow_le_pow_left₀ hR
  change R ≤ 2*√V*(1+|D|/√V)
  rw [show (2*√V)*(1+|D|/√V) = 2*√V+2*|D| by field_simp [hRoot.ne']]
  unfold R
  linarith [abs_nonneg D]

/-- A fixed orthonormal Krawtchouk polynomial squared times the binomial
weight has a uniform local bound on the diffusive scale. -/
theorem exists_oyKrawtchoukValue_sq_weighted_le_inv_sqrt (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K x : ℕ}, d ≤ K → x ≤ K →
      ∀ {p : ℝ}, p ∈ Set.Ioo (0:ℝ) 1 → 1 ≤ (K:ℝ)*p*(1-p) →
        oyBinomialCutAtom K x p * (oyKrawtchoukValue K d x p)^2 /
          ((K.choose d:ℝ)*(p*(1-p))^d) ≤ C/√((K:ℝ)*p*(1-p)) := by
  obtain ⟨B,hB,hAtom⟩ := exists_oyBinomialCutAtom_centered_pow_le_inv_sqrt (2*d)
  let H : ℝ := ((d:ℝ)+1)^d*(d.factorial:ℝ)
  have hH : 0 < H := by
    unfold H
    positivity
  refine ⟨4^d*H*B, by positivity, ?_⟩
  intro K x hd hx p hp hV
  let V := (K:ℝ)*p*(1-p)
  let A := 1+|(x:ℝ)-(K:ℝ)*p|/√V
  let D : ℝ := (K.choose d:ℝ)*(p*(1-p))^d
  let w := oyBinomialCutAtom K x p
  have hWeight : 0 ≤ w := oyBinomialCutAtom_nonneg K x ⟨hp.1.le,hp.2.le⟩
  have hA : 0 ≤ A := by unfold A; positivity
  have hVar : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hd)) (pow_pos hVar _)
  have hK : (K:ℝ) ≤ ((d:ℝ)+1)*((K+1-d:ℕ):ℝ) := by
    rw [Nat.cast_sub (hd.trans (Nat.le_succ K)), Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr (Nat.cast_le.mpr hd : (d:ℝ) ≤ K))]
  have hChoose : (((K+1-d:ℕ):ℝ))^d ≤ (K.choose d:ℝ)*(d.factorial:ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp
    simpa only [Nat.cast_pow] using Nat.pow_le_choose (α:=ℝ) d K
  have hVD : V^d ≤ H*D := by
    calc
      V^d = (K:ℝ)^d*(p*(1-p))^d := by unfold V; rw [← mul_pow, mul_assoc]
      _ ≤ (((d:ℝ)+1)*((K+1-d:ℕ):ℝ))^d*(p*(1-p))^d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg K) hK _) (pow_nonneg hVar.le _)
      _ ≤ (((d:ℝ)+1)^d*((K.choose d:ℝ)*(d.factorial:ℝ)))*(p*(1-p))^d := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChoose (by positivity)) (pow_nonneg hVar.le _)
      _ = H*D := by unfold H D; ring
  have hValue : (oyKrawtchoukValue K d x p)^2 ≤ 4^d*V^d*A^(2*d) := by
    rw [← sq_abs (oyKrawtchoukValue K d x p)]
    calc
      |oyKrawtchoukValue K d x p|^2 ≤ ((2*√V*A)^d)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_oyKrawtchoukValue_le_diffusive_pow hd hx hp hV) _
      _ = 4^d*V^d*A^(2*d) := by
        have hSqrt : (√V)^2 = V := Real.sq_sqrt (zero_le_one.trans hV)
        rw [← pow_mul, Nat.mul_comm d 2, pow_mul]
        simp only [mul_pow,hSqrt,show (2:ℝ)^2 = 4 by norm_num,pow_mul A]
  have hWeighted : w*A^(2*d) ≤ B/√V := hAtom hp hV x
  change w * (oyKrawtchoukValue K d x p)^2 / D ≤ _
  calc
    _ ≤ w*(4^d*V^d*A^(2*d))/D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hValue hWeight) hD.le
    _ ≤ w*(4^d*(H*D)*A^(2*d))/D := by
      gcongr
    _ = 4^d*H*(w*A^(2*d)) := by field_simp [hD.ne']
    _ ≤ 4^d*H*B/√V := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hWeighted (by positivity)

/-- The same local bound at every positive binomial variance. The
small-variance case follows from the exact squared norm. -/
theorem exists_oyKrawtchoukValue_sq_weighted_le_inv_sqrt_all (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K x : ℕ}, 0 < K → d ≤ K → x ≤ K →
      ∀ {p : ℝ}, p ∈ Set.Ioo (0:ℝ) 1 →
        oyBinomialCutAtom K x p * (oyKrawtchoukValue K d x p)^2 /
          ((K.choose d:ℝ)*(p*(1-p))^d) ≤ C/√((K:ℝ)*p*(1-p)) := by
  obtain ⟨C,hC,hLarge⟩ := exists_oyKrawtchoukValue_sq_weighted_le_inv_sqrt d
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro K x hK hd hx p hp
  let V := (K:ℝ)*p*(1-p)
  let D : ℝ := (K.choose d:ℝ)*(p*(1-p))^d
  have hVar : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hV : 0 < V := mul_pos (mul_pos (Nat.cast_pos.mpr hK) hp.1) (sub_pos.mpr hp.2)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hd)) (pow_pos hVar _)
  have hRoot : 0 < √V := Real.sqrt_pos.mpr hV
  change _ / D ≤ max C 1 / √V
  by_cases h : 1 ≤ V
  · exact (hLarge hd hx hp h).trans (div_le_div_of_nonneg_right (le_max_left _ _) hRoot.le)
  have hSingle : oyBinomialCutAtom K x p * (oyKrawtchoukValue K d x p)^2 ≤ D := by
    have hSum := sum_oyBinomialCutAtom_mul_krawtchouk K d d p
    simp only [mul_assoc, ← pow_two] at hSum
    change _ = D at hSum
    calc
      _ ≤ ∑ j ∈ range (K+1), oyBinomialCutAtom K j p * (oyKrawtchoukValue K d j p)^2 := by
        apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le hx))
        intro j _
        exact mul_nonneg (oyBinomialCutAtom_nonneg K j ⟨hp.1.le,hp.2.le⟩) (sq_nonneg _)
      _ = D := hSum
  have hRootLe : √V ≤ 1 := Real.sqrt_le_one.mpr (le_of_not_ge h)
  exact ((div_le_one hD).mpr hSingle).trans
    ((le_div_iff₀ hRoot).mpr (by simpa using hRootLe.trans (le_max_right C 1)))

end HalfSpaceKPZ.Polymer
