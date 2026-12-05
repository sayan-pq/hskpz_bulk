module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonCoalescingBridge
public import HalfSpaceKPZ.Polymer.OConnellYorBinomialWeightedAtoms

/-! # The exactly normalized two-particle consecutive Poisson bridge -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem det_oyPoissonAtom_consecutiveStart_two {r : ℝ≥0} (hr : 0 < r) (b : Fin 2 → ℕ) :
    (Matrix.of fun i j : Fin 2 ↦ oyPoissonAtom r ((b j:ℤ)-(i.val:ℤ))).det =
      ((b 1:ℝ)-(b 0:ℝ))/(r:ℝ) * (poissonMeasure r).real {b 0} * (poissonMeasure r).real {b 1} := by
  rw [det_oyPoissonAtom_consecutiveStart hr,Fin.prod_univ_two,Fin.prod_univ_two,Matrix.det_fin_two]
  simp [Matrix.vandermonde_apply]
  ring

private theorem oyPoissonNonintersectingTransition_rankTwo_consecutiveStart {rate : ℝ≥0}
    {s : ℝ} (hr : 0 < ((rate:ℝ)*s).toNNReal) (b : ℕ)
    (c : OYParticleConfiguration 2) (hc : ∀ i, b ≤ c.level i) :
    let P := poissonMeasure ((rate:ℝ)*s).toNNReal
    oyPoissonNonintersectingTransition rate s (oyConsecutiveParticleConfiguration 2 b) c =
      ((c.level 1:ℝ)-(c.level 0:ℝ))/(((rate:ℝ)*s).toNNReal:ℝ)*
        P.real {c.level 0-b}*P.real {c.level 1-b} := by
  intro P
  let v (i : Fin 2) := c.level i-b
  have he (i j : Fin 2) : (c.level j:ℤ)-((oyConsecutiveParticleConfiguration 2 b).level i:ℤ) = (v j:ℤ)-(i.val:ℤ) := by
    dsimp only [oyConsecutiveParticleConfiguration,v]
    rw [Int.natCast_add,Int.natCast_sub (hc j)]
    ring
  simp only [oyPoissonNonintersectingTransition,he,det_oyPoissonAtom_consecutiveStart_two hr v]
  have hD : (v 1:ℝ)-(v 0:ℝ) = (c.level 1:ℝ)-(c.level 0:ℝ) := by
    dsimp only [v]
    rw [Nat.cast_sub (hc 0),Nat.cast_sub (hc 1)]
    ring
  rw [hD]

private theorem oyPoissonNonintersectingTransition_rankTwo_consecutiveEnd {rate : ℝ≥0}
    {s : ℝ} (hr : 0 < ((rate:ℝ)*s).toNNReal) (b k : ℕ)
    (c : OYParticleConfiguration 2) (hc : ∀ i, b ≤ c.level i) (hc' : ∀ i, c.level i ≤ b+k+1) :
    let P := poissonMeasure ((rate:ℝ)*s).toNNReal
    oyPoissonNonintersectingTransition rate s c (oyConsecutiveParticleConfiguration 2 (b+k)) =
      ((c.level 1:ℝ)-(c.level 0:ℝ))/(((rate:ℝ)*s).toNNReal:ℝ)*
        P.real {k+1-(c.level 0-b)}*P.real {k+1-(c.level 1-b)} := by
  intro P
  let v (i : Fin 2) := c.level i-b
  let w (i : Fin 2) := k+1-v i.rev
  have hv (i : Fin 2) : v i ≤ k+1 := by dsimp [v]; have := hc' i; omega
  have he (i j : Fin 2) : ((oyConsecutiveParticleConfiguration 2 (b+k)).level j:ℤ)-(c.level i:ℤ) =
      ((k+j.val:ℕ):ℤ)-(v i:ℤ) := by
    dsimp only [oyConsecutiveParticleConfiguration,v]
    rw [Int.natCast_add,Int.natCast_add,Int.natCast_add,Int.natCast_sub (hc i)]
    ring
  simp only [oyPoissonNonintersectingTransition,he]
  rw [det_oyPoissonAtom_consecutiveEnd_reflect _ k v (by simpa using hv)]
  change (Matrix.of fun i j : Fin 2 ↦ oyPoissonAtom _ ((w j:ℤ)-(i.val:ℤ))).det = _
  rw [det_oyPoissonAtom_consecutiveStart_two hr]
  have hw₀ : w 0 = k+1-v 1 := rfl
  have hw₁ : w 1 = k+1-v 0 := rfl
  rw [hw₀,hw₁,Nat.cast_sub (hv 0),Nat.cast_sub (hv 1)]
  have hd : ((k+1:ℕ):ℝ)-(v 0:ℝ)-(((k+1:ℕ):ℝ)-(v 1:ℝ)) = (c.level 1:ℝ)-(c.level 0:ℝ) := by
    dsimp only [v]; rw [Nat.cast_sub (hc 0),Nat.cast_sub (hc 1)]; ring
  rw [hd]
  change _ * P.real {k+1-v 1} * P.real {k+1-v 0} = _
  ring

private theorem oyPoissonNonintersectingTransition_rankTwo_consecutiveBlocks {rate : ℝ≥0}
    {s : ℝ} (hr : 0 < ((rate:ℝ)*s).toNNReal) (b k : ℕ) :
    let P := poissonMeasure ((rate:ℝ)*s).toNNReal
    oyPoissonNonintersectingTransition rate s (oyConsecutiveParticleConfiguration 2 b)
      (oyConsecutiveParticleConfiguration 2 (b+k)) =
        ((((rate:ℝ)*s).toNNReal:ℝ))⁻¹*P.real {k}*P.real {k+1} := by
  intro P
  have hc (i : Fin 2) : b ≤ (oyConsecutiveParticleConfiguration 2 (b+k)).level i := by
    dsimp only [oyConsecutiveParticleConfiguration]; omega
  rw [oyPoissonNonintersectingTransition_rankTwo_consecutiveStart hr b _ hc]
  simp only [oyConsecutiveParticleConfiguration,Fin.val_zero,Fin.val_one,add_zero,Nat.cast_add,Nat.cast_one]
  rw [show (b:ℝ)+(k:ℝ)+1-((b:ℝ)+(k:ℝ)) = 1 by ring,one_div]
  rw [Nat.add_sub_cancel_left,show b+k+1-b = k+1 by omega]

/-- For consecutive pin pairs, the normalized cut law is exactly the
rank-two binomial ensemble with its squared spacing factor. -/
theorem oyPoissonNonintersectingBridgeCutMass_rankTwo_consecutiveBlocks {rate : ℝ≥0}
    (hRate : 0 < rate) {u t : ℝ} (hu : 0 < u) (hut : u < t) (b k : ℕ)
    (c : OYParticleConfiguration 2) (hc : ∀ i, b ≤ c.level i) (hc' : ∀ i, c.level i ≤ b+k+1) :
    let p := u/t
    let K := k+1
    let i := c.level 0-b
    let j := c.level 1-b
    oyPoissonNonintersectingBridgeCutMass rate u t (oyConsecutiveParticleConfiguration 2 b)
      (oyConsecutiveParticleConfiguration 2 (b+k)) c =
        (((j:ℝ)-(i:ℝ))^2/((K:ℝ)*p*(1-p)))*oyBinomialCutAtom K i p*oyBinomialCutAtom K j p := by
  intro p K i j
  let r := (rate:ℝ)
  let A := (r*u).toNNReal
  let B := (r*(t-u)).toNNReal
  let D := (r*t).toNNReal
  have hr : 0 < r := hRate
  have ht : 0 < t := hu.trans hut
  have hA : 0 < A := Real.toNNReal_pos.mpr (mul_pos hr hu)
  have hB : 0 < B := Real.toNNReal_pos.mpr (mul_pos hr (sub_pos.mpr hut))
  have hD : 0 < D := Real.toNNReal_pos.mpr (mul_pos hr ht)
  let P := (poissonMeasure D).real {k}
  let Q := (poissonMeasure D).real {K}
  have hP : 0 < P := poissonMeasure_real_singleton_pos k hD
  have hQ : 0 < Q := poissonMeasure_real_singleton_pos K hD
  have hRateK : (D:ℝ)*P = (K:ℝ)*Q := by
    simpa only [P,Q,K,Nat.cast_add,Nat.cast_one] using rate_mul_poissonMeasure_real_singleton_eq_succ D k
  have hBin (v : ℕ) (hv : v ≤ K) : oyBinomialCutAtom K v p*Q =
      (poissonMeasure A).real {v}*(poissonMeasure B).real {K-v} := by
    have h := oyBinomialBridgeMass_mul_poisson v (K-v) hr hu hut
    rw [Nat.add_sub_of_le hv,← oyBinomialCutAtom_eq_bridgeMass hv ht.ne'] at h
    exact h
  have hi : i ≤ K := by dsimp [i,K]; have := hc' 0; omega
  have hj : j ≤ K := by dsimp [j,K]; have := hc' 1; omega
  have he : (c.level 1:ℝ)-(c.level 0:ℝ) = (j:ℝ)-(i:ℝ) := by
    dsimp only [i,j]
    rw [Nat.cast_sub (hc 0),Nat.cast_sub (hc 1)]
    ring
  unfold oyPoissonNonintersectingBridgeCutMass
  rw [oyPoissonNonintersectingTransition_rankTwo_consecutiveStart hA b c hc,
    oyPoissonNonintersectingTransition_rankTwo_consecutiveEnd hB b k c hc hc',
    oyPoissonNonintersectingTransition_rankTwo_consecutiveBlocks hD b k,he]
  change (((j:ℝ)-(i:ℝ))/(A:ℝ)*(poissonMeasure A).real {i}*(poissonMeasure A).real {j})*
      (((j:ℝ)-(i:ℝ))/(B:ℝ)*(poissonMeasure B).real {K-i}*(poissonMeasure B).real {K-j})/
      (((D:ℝ))⁻¹*P*Q) = _
  have hV : 0 < (K:ℝ)*p*(1-p) := by
    have hp : 0 < p := div_pos hu ht
    have hp' : p < 1 := (div_lt_one ht).mpr hut
    exact mul_pos (mul_pos (by dsimp [K]; positivity) hp) (sub_pos.mpr hp')
  have hA' : 0 < (A:ℝ) := hA
  have hB' : 0 < (B:ℝ) := hB
  have hD' : 0 < (D:ℝ) := hD
  have heR : (A:ℝ)*(B:ℝ) = (D:ℝ)^2*(p*(1-p)) := by
    simp only [A,B,D,Real.coe_toNNReal _ (mul_nonneg hr.le hu.le),
      Real.coe_toNNReal _ (mul_nonneg hr.le (sub_nonneg.mpr hut.le)),
      Real.coe_toNNReal _ (mul_nonneg hr.le ht.le),p]
    field_simp [ht.ne']
  calc
    _ = ((((j:ℝ)-(i:ℝ))^2)/(A*B:ℝ))*
      (oyBinomialCutAtom K i p*Q)*(oyBinomialCutAtom K j p*Q)/(((D:ℝ))⁻¹*P*Q) := by
      rw [hBin i hi,hBin j hj]
      ring
    _ = _ := by
      have hK : 0 < (K:ℝ) := by dsimp [K]; positivity
      have hAux : Q/P = (D:ℝ)/(K:ℝ) := by
        field_simp [hP.ne',hK.ne']
        linarith only [hRateK]
      rw [show (((j:ℝ)-(i:ℝ))^2/((A:ℝ)*B))*(oyBinomialCutAtom K i p*Q)*(oyBinomialCutAtom K j p*Q)/
        (((D:ℝ))⁻¹*P*Q) =
        (((j:ℝ)-(i:ℝ))^2/((A:ℝ)*B))*(oyBinomialCutAtom K i p)*(oyBinomialCutAtom K j p)*
        ((D:ℝ)*(Q/P)) by field_simp [hD'.ne',hQ.ne',hP.ne'],hAux]
      have hC : (D:ℝ)*((D:ℝ)/(K:ℝ))/((A:ℝ)*B) = 1/((K:ℝ)*p*(1-p)) := by
        rw [heR]
        have hp : 0 < p := div_pos hu ht
        have hp' : 0 < 1-p := sub_pos.mpr ((div_lt_one ht).mpr hut)
        field_simp [hD'.ne',hK.ne',hp.ne',hp'.ne']
      calc
        _ = ((j:ℝ)-(i:ℝ))^2*oyBinomialCutAtom K i p*oyBinomialCutAtom K j p*
          ((D:ℝ)*((D:ℝ)/(K:ℝ))/((A:ℝ)*B)) := by ring
        _ = _ := by rw [hC]; ring

end HalfSpaceKPZ.Polymer
