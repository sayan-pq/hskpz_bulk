module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeMass
public import HalfSpaceKPZ.Polymer.OConnellYorPartition
public import HalfSpaceKPZ.Heat.TimeSimplexProduct
import Mathlib.Order.Fin.InsertNth

/-! # Integrable time envelope for O'Connell–Yor bridge count atoms -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Product of the reciprocal square roots of the ordered time gaps. -/
@[expose] def oyInverseSqrtGapProduct {m : ℕ} (s t : ℝ) (u : Fin m → ℝ) : ℝ :=
  ∏ i : Fin (m+1), gapPower ((1/2:ℝ)-1) (oyPathTimes s t u i.succ-oyPathTimes s t u i.castSucc)

private theorem halfGap_oyJumpSimplex_cons {m : ℕ} (s t v : ℝ) (u : Fin m → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) v u ∈ oyJumpSimplex (m+1) s t ↔
      v ∈ Ioo s t ∧ u ∈ oyJumpSimplex m v t := by
  simp only [oyJumpSimplex,mem_ofPred_eq,Fin.strictMono_cons,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro ⟨⟨hv,hm⟩,hvt,hu⟩
    exact ⟨hvt,hm,fun i ↦ ⟨hv i,(hu i).2⟩⟩
  · rintro ⟨hvt,hm,hu⟩
    exact ⟨⟨fun i ↦ (hu i).1,hm⟩,hvt,fun i ↦ ⟨hvt.1.trans (hu i).1,(hu i).2⟩⟩

private theorem oyInverseSqrtGapProduct_cons {m : ℕ} (s t v : ℝ) (u : Fin m → ℝ) :
    oyInverseSqrtGapProduct s t (Fin.cons (α := fun _ ↦ ℝ) v u) =
      gapPower ((1/2:ℝ)-1) (v-s)*oyInverseSqrtGapProduct v t u := by
  have h : oyPathTimes s t (Fin.cons (α := fun _ ↦ ℝ) v u) =
      Fin.cons (α := fun _ ↦ ℝ) s (oyPathTimes v t u) := by
    simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons v u t]
  simp only [oyInverseSqrtGapProduct, h, Fin.prod_univ_succ, Fin.castSucc_zero,
    Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
  rfl

private theorem indicator_oyInverseSqrtGapProduct_eq_timeGapChain (m : ℕ) (s t : ℝ) (u : Fin m → ℝ) :
    (oyJumpSimplex m s t).indicator (oyInverseSqrtGapProduct s t) u = timeGapChain (1/2) m s t u := by
  induction m generalizing s t with
  | zero =>
    have hu : u ∈ oyJumpSimplex 0 s t := ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
    rw [indicator_of_mem hu]
    simp [oyInverseSqrtGapProduct,oyPathTimes,timeGapChain]
    rw [Fin.snoc_zero]
  | succ m ih =>
    let v := u 0
    let w : Fin m → ℝ := u ∘ Fin.succ
    have he : Fin.cons (α := fun _ ↦ ℝ) v w = u := Fin.cons_self_tail u
    rw [← he, timeGapChain]
    simp only [Fin.cons_zero,Fin.cons_comp_succ]
    rw [← ih v t w]
    by_cases hv : v ∈ Ioo s t
    · rw [ite_eq_left hv]
      by_cases hw : w ∈ oyJumpSimplex m v t
      · rw [indicator_of_mem ((halfGap_oyJumpSimplex_cons s t v w).mpr ⟨hv,hw⟩),
          indicator_of_mem hw,oyInverseSqrtGapProduct_cons]
      · rw [indicator_of_notMem (fun h ↦ hw ((halfGap_oyJumpSimplex_cons s t v w).mp h).2),
          indicator_of_notMem hw,mul_zero]
    · rw [ite_eq_right hv,indicator_of_notMem (fun h ↦ hv ((halfGap_oyJumpSimplex_cons s t v w).mp h).1)]

/-- The product of square-root gap singularities has the exact Dirichlet
integral on the product-measure time simplex. -/
theorem integral_oyInverseSqrtGapProduct (m : ℕ) {s t : ℝ} (hst : s < t) :
    IntegrableOn (oyInverseSqrtGapProduct s t : (Fin m → ℝ) → ℝ) (oyJumpSimplex m s t) ∧
      (∫ u in oyJumpSimplex m s t, oyInverseSqrtGapProduct s t u) =
        (t-s)^(((m:ℝ)+1)/2-1)*
          (Real.Gamma (1/2)^(m+1)/Real.Gamma (((m:ℝ)+1)/2)) := by
  have hEq : (oyJumpSimplex m s t).indicator (oyInverseSqrtGapProduct s t) =
      timeGapChain (1/2) m s t := funext (indicator_oyInverseSqrtGapProduct_eq_timeGapChain m s t)
  obtain ⟨hI,hF⟩ := integrable_timeGapChain (by norm_num : 0 < (1/2:ℝ)) m hst
  refine ⟨(integrable_indicator_iff (isOpen_oyJumpSimplex m s t).measurableSet).mp (hEq ▸ hI),?_⟩
  rw [← integral_indicator (isOpen_oyJumpSimplex m s t).measurableSet,hEq,hF,
    timeGapIntegral_half_eq m (sub_pos.mpr hst)]

/-- The fractions of elapsed time between consecutive cuts. -/
@[expose] def oyCutFractions {m : ℕ} (s t : ℝ) (u : Fin m → ℝ) (i : Fin (m+1)) : ℝ≥0 :=
  ((oyPathTimes s t u i.succ-oyPathTimes s t u i.castSucc)/(t-s)).toNNReal

theorem oyPathTimes_strictMono_of_mem {m : ℕ} {s t : ℝ} (hst : s < t) {u : Fin m → ℝ}
    (hu : u ∈ oyJumpSimplex m s t) : StrictMono (oyPathTimes s t u) := by
  let v := Fin.cons (α := fun _ ↦ ℝ) s u
  have hv : StrictMono v := Fin.strictMono_cons.mpr ⟨fun i ↦ (hu.2 i).1,hu.1⟩
  have hvt : v (Fin.last m) < t := by
    let h (i : Fin (m+1)) : v i < t := Fin.cases hst (fun i ↦ (hu.2 i).2) i
    exact h _
  unfold oyPathTimes
  rw [Fin.cons_snoc_eq_snoc_cons,← Fin.insertNth_last']
  exact Fin.strictMono_insertNth_last hv t hvt

/-- The consecutive time fractions add to one. -/
theorem sum_oyCutFractions {m : ℕ} {s t : ℝ} (hst : s < t) {u : Fin m → ℝ}
    (hu : u ∈ oyJumpSimplex m s t) : ∑ i, oyCutFractions s t u i = 1 := by
  let v := oyPathTimes s t u
  let gap (i : Fin (m+1)) := v i.succ-v i.castSucc
  have hD : 0 < t-s := sub_pos.mpr hst
  have hGap (i : Fin (m+1)) : 0 < gap i :=
    sub_pos.mpr (oyPathTimes_strictMono_of_mem hst hu (Fin.castSucc_lt_succ (i := i)))
  have hR (i : Fin (m+1)) : (oyCutFractions s t u i:ℝ) = gap i/(t-s) :=
    Real.coe_toNNReal _ (div_nonneg (hGap i).le hD.le)
  apply NNReal.eq
  simp only [NNReal.coe_sum,NNReal.coe_one,hR,← Finset.sum_div]
  apply (div_eq_one_iff_eq hD.ne').mpr
  have hp := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  have h₁ := Fin.sum_univ_succ v
  have h₂ := Fin.sum_univ_castSucc v
  rw [show v 0 = s from hp.2.1] at h₁
  rw [show v (Fin.last (m+1)) = t from hp.2.2] at h₂
  unfold gap
  rw [Finset.sum_sub_distrib]
  linarith
/-- The common envelope in unnormalized cut coordinates. -/
@[expose] def oyPoissonBridgeTimeEnvelope {m : ℕ} (C : ℝ) (k : ℕ) (s t : ℝ) (u : Fin m → ℝ) : ℝ :=
  exp 1*√(k:ℝ)*(C*√(t-s)/√(k:ℝ))^(m+1)*oyInverseSqrtGapProduct s t u

theorem integrableOn_oyPoissonBridgeTimeEnvelope (C : ℝ) (m k : ℕ) {s t : ℝ} (hst : s < t) :
    IntegrableOn (oyPoissonBridgeTimeEnvelope C k s t : (Fin m → ℝ) → ℝ) (oyJumpSimplex m s t) :=
  (integral_oyInverseSqrtGapProduct m hst).1.const_mul _

/-- A single constant bounds every vector of bridge increments by an
integrable envelope, including near coincident cuts and the endpoints. -/
theorem exists_oyPoissonBridgeCountMass_le_timeEnvelope :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), 0 < k → ∀ {s t : ℝ}, s < t →
      ∀ u ∈ oyJumpSimplex m s t, ∀ a : Fin (m+1) → ℕ, (∑ i, a i = k) →
        oyPoissonBridgeCountMass k (oyCutFractions s t u) a ≤ oyPoissonBridgeTimeEnvelope C k s t u := by
  obtain ⟨C,hC,hB⟩ := exists_oyPoissonBridgeCountMass_le
  refine ⟨C,hC,?_⟩
  intro m k hk s t hst u hu a ha
  let R := C*√(t-s)/√(k:ℝ)
  let v := oyPathTimes s t u
  let gap (i : Fin (m+1)) := v i.succ-v i.castSucc
  let r := oyCutFractions s t u
  have hD : 0 < t-s := sub_pos.mpr hst
  have hGap (i : Fin (m+1)) : 0 < gap i :=
    sub_pos.mpr (oyPathTimes_strictMono_of_mem hst hu (Fin.castSucc_lt_succ (i := i)))
  have hR (i : Fin (m+1)) : (r i:ℝ) = gap i/(t-s) :=
    Real.coe_toNNReal _ (div_nonneg (hGap i).le hD.le)
  have hPos (i : Fin (m+1)) : 0 < r i := by
    change 0 < (r i:ℝ)
    rw [hR]
    exact div_pos (hGap i) hD
  have hTotal := sum_oyCutFractions hst hu
  refine (hB hk r a hPos hTotal ha).trans_eq ?_
  have hE (i : Fin (m+1)) :
      C/√((k:ℝ)*(r i:ℝ)) = R*gapPower ((1/2:ℝ)-1) (gap i) := by
    rw [hR,sqrt_mul (Nat.cast_nonneg _),sqrt_div (hGap i).le,gapPower_eq _ (hGap i),
      show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.rpow_neg (hGap i).le,← Real.sqrt_eq_rpow]
    unfold R
    field_simp [(sqrt_pos_of_pos hD).ne',(sqrt_pos_of_pos (hGap i)).ne',
      (sqrt_pos_of_pos (Nat.cast_pos.mpr hk)).ne']
  simp_rw [hE]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_assoc _ _ _).symm

/-- For two independent bridge count vectors, the probability of equality
has the same integrable envelope as a single atom. -/
theorem exists_oyPoissonBridgeCollision_le_timeEnvelope :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), 0 < k → ∀ {s t : ℝ}, s < t →
      ∀ u ∈ oyJumpSimplex m s t,
        (∑ a ∈ Finset.piAntidiag Finset.univ k,
          (oyPoissonBridgeCountMass k (oyCutFractions s t u) a)^2) ≤ oyPoissonBridgeTimeEnvelope C k s t u := by
  obtain ⟨C,hC,hB⟩ := exists_oyPoissonBridgeCountMass_le_timeEnvelope
  refine ⟨C,hC,?_⟩
  intro m k hk s t hst u hu
  let p := oyPoissonBridgeCountMass k (oyCutFractions s t u)
  let U := oyPoissonBridgeTimeEnvelope C k s t u
  change (∑ a ∈ Finset.piAntidiag Finset.univ k, (p a)^2) ≤ U
  calc
    _ ≤ ∑ a ∈ Finset.piAntidiag Finset.univ k, p a*U := by
      apply Finset.sum_le_sum
      intro a ha
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left (hB m k hk hst u hu a (Finset.mem_piAntidiag.mp ha).1)
      unfold p oyPoissonBridgeCountMass
      positivity
    _ = _ := by rw [← Finset.sum_mul,sum_oyPoissonBridgeCountMass k _ (sum_oyCutFractions hst hu),one_mul]

/-- The integrated Poisson bridge envelope has the exact square-root
scaling in the number of jumps and the exact Gamma denominator. -/
theorem integral_oyPoissonBridgeTimeEnvelope (C : ℝ) (m k : ℕ) (hk : 0 < k)
    {s t : ℝ} (hst : s < t) :
    (∫ u in oyJumpSimplex m s t, oyPoissonBridgeTimeEnvelope C k s t u) =
      exp 1*C^(m+1)*((t-s)/√(k:ℝ))^m*
        (Real.Gamma (1/2)^(m+1)/Real.Gamma (((m:ℝ)+1)/2)) := by
  unfold oyPoissonBridgeTimeEnvelope
  rw [integral_const_mul,(integral_oyInverseSqrtGapProduct m hst).2]
  let d := t-s
  let N := √(k:ℝ)
  have hd : 0 < d := sub_pos.mpr hst
  have hN : 0 < N := sqrt_pos_of_pos (Nat.cast_pos.mpr hk)
  have hD : (√d)^(m+1)*d^(((m:ℝ)+1)/2-1) = d^m := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast hd.le,← rpow_add hd]
    rw [show (1/2:ℝ)*((m+1:ℕ):ℝ)+(((m:ℝ)+1)/2-1) = m by push_cast; ring,rpow_natCast]
  let G := Real.Gamma (1/2)^(m+1)/Real.Gamma (((m:ℝ)+1)/2)
  have hA :
      N*(C*√d/N)^(m+1)*d^(((m:ℝ)+1)/2-1) = C^(m+1)*(d/N)^m := by
    rw [div_pow,mul_pow,div_pow]
    calc
      _ = C^(m+1)*((√d)^(m+1)*d^(((m:ℝ)+1)/2-1))/N^m := by
        rw [pow_succ N m]
        field_simp [hN.ne']
      _ = _ := by rw [hD]; ring
  change exp 1*N*(C*√d/N)^(m+1)*(d^(((m:ℝ)+1)/2-1)*G) =
    exp 1*C^(m+1)*(d/N)^m*G
  calc
    _ = exp 1*(N*(C*√d/N)^(m+1)*d^(((m:ℝ)+1)/2-1))*G := by ring
    _ = _ := by rw [hA]; ring

end HalfSpaceKPZ.Polymer
