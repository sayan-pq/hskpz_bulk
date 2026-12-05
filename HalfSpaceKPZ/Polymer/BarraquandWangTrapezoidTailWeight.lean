module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidTailIntegral

/-! # Matching the actual tapered trapezoid weight to the recursive tail -/

noncomputable section

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The reciprocal logs strictly after the even diagonal of width `n+1`. -/
@[expose] def bwTrapezoidTailNative {T : ℕ} (X : BWTrapezoidArray T) (n : ℕ) :
    BWTail n :=
  fun p ↦ -log (bwTrapezoidValue X (2*(T-n)+(p.1.val+1)) p.2.val)

theorem bwTrapezoidTailNative_eq_coord {T m : ℕ} (hm : m ≤ T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) :
    let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x))
    bwTrapezoidTailNative X (T-m) = -(bwTrapezoidStripCoordinates T m hm x).2 := by
  intro X
  funext p
  rw [Pi.neg_apply,bwTrapezoidStripCoordinates_tail]
  unfold bwTrapezoidTailNative
  rw [show T-(T-m) = m by omega]

/-- The terminal Laplace and alternating character contributions of
the taper, together with its adjacent-diagonal energies. -/
@[expose] def bwTrapezoidTailExponent {T : ℕ} (m : ℕ) (X : BWTrapezoidArray T)
    (n : ℕ) (a r : ℝ) : ℝ :=
  let d := 2*(T-n);
  -r*(∑ s ∈ range (n+1), bwTrapezoidValue X (d+2*s) (n-s)) -
    a*((∑ s ∈ range (n+1), bwTrapezoidDiagonalLogSum X (d+2*s) (n-s+1)) -
      ∑ s ∈ range n, bwTrapezoidDiagonalLogSum X (d+2*s+1) (n-s)) -
    (∑ e ∈ range (2*n), bwTrapezoidSliceEnergy m X (d+e))

private theorem bwTrapezoidTailExponent_succ {T m n : ℕ} (hn : n+1 ≤ T)
    (X : BWTrapezoidArray T) (a r : ℝ) :
    let d := 2*(T-(n+1))
    bwTrapezoidTailExponent m X (n+1) a r =
      -r*bwTrapezoidValue X d (n+1) -
      a*(bwTrapezoidDiagonalLogSum X d (n+2) - bwTrapezoidDiagonalLogSum X (d+1) (n+1)) -
      bwTrapezoidSliceEnergy m X d - bwTrapezoidSliceEnergy m X (d+1) +
      bwTrapezoidTailExponent m X n a r := by
  intro d
  have hd : d+2 = 2*(T-n) := by dsimp [d]; omega
  let P (e j : ℕ) := bwTrapezoidValue X e j
  let S (e j : ℕ) := bwTrapezoidDiagonalLogSum X e j
  let E (e : ℕ) := bwTrapezoidSliceEnergy m X e
  unfold bwTrapezoidTailExponent
  change -r*(∑ s ∈ range ((n+1)+1), P (d+2*s) ((n+1)-s)) -
      a*((∑ s ∈ range ((n+1)+1), S (d+2*s) ((n+1)-s+1)) -
       (∑ s ∈ range (n+1), S (d+2*s+1) ((n+1)-s))) -
      (∑ e ∈ range (2*(n+1)), E (d+e)) = _
  rw [sum_range_succ' (fun s ↦ P (d+2*s) ((n+1)-s)),
    sum_range_succ' (fun s ↦ S (d+2*s) ((n+1)-s+1)),
    sum_range_succ' (fun s ↦ S (d+2*s+1) ((n+1)-s)),
    show 2*(n+1) = (2*n+1)+1 by omega,
    sum_range_succ' (fun e ↦ E (d+e)),
    sum_range_succ' (fun e ↦ E (d+(e+1)))]
  have hp (s : ℕ) : P (d+2*(s+1)) ((n+1)-(s+1)) = P (2*(T-n)+2*s) (n-s) := by
    congr 1 <;> omega
  have he (s : ℕ) : S (d+2*(s+1)) ((n+1)-(s+1)+1) = S (2*(T-n)+2*s) (n-s+1) := by
    congr 1 <;> omega
  have ho (s : ℕ) : S (d+2*(s+1)+1) ((n+1)-(s+1)) = S (2*(T-n)+2*s+1) (n-s) := by
    congr 1 <;> omega
  have hE (e : ℕ) : E (d+(e+1+1)) = E (2*(T-n)+e) := by
    congr 1
    omega
  simp_rw [hp,he,ho,hE]
  simp only [mul_zero,add_zero,Nat.sub_zero,zero_add,P,S,E]
  ring

private theorem bwTrapezoidTailNative_first {T n : ℕ}
    (X : BWTrapezoidArray T) :
    (bwTailHeadCoordinates n (bwTrapezoidTailNative X (n+1))).1 =
      -bwTrapezoidDiagonalLog X (2*(T-(n+1))+1) (n+1) := by
  funext j
  rw [bwTailHeadCoordinates_first]
  rfl

private theorem bwTrapezoidTailNative_second {T n : ℕ} (hn : n+1 ≤ T)
    (X : BWTrapezoidArray T) :
    (bwTailHeadCoordinates n (bwTrapezoidTailNative X (n+1))).2.1 =
      -bwTrapezoidDiagonalLog X (2*(T-n)) (n+1) := by
  funext j
  rw [bwTailHeadCoordinates_second]
  simp only [bwTrapezoidTailNative,Pi.neg_apply,bwTrapezoidDiagonalLog]
  rw [show 2*(T-(n+1))+(1+1) = 2*(T-n) by omega]

private theorem bwTrapezoidTailNative_rest {T n : ℕ} (hn : n+1 ≤ T)
    (X : BWTrapezoidArray T) :
    (bwTailHeadCoordinates n (bwTrapezoidTailNative X (n+1))).2.2 = bwTrapezoidTailNative X n := by
  funext p
  rw [bwTailHeadCoordinates_rest]
  simp only [bwTrapezoidTailNative]
  rw [show 2*(T-(n+1))+(p.1.val+2+1) = 2*(T-n)+(p.1.val+1) by omega]

private theorem bwTrapezoidTerminalLaplace {T e n : ℕ} (X : BWTrapezoidArray T) (r : ℝ) :
    whittakerTerminalLaplace r (whittakerLogCoordinates (-bwTrapezoidDiagonalLog X e (n+1))) =
      Complex.exp ((-r*bwTrapezoidValue X e n:ℝ):ℂ) := by
  unfold whittakerTerminalLaplace whittakerLogCoordinates bwTrapezoidDiagonalLog
  have h : 0 < bwTrapezoidValue X e n := (X (bwTrapezoidSite T e n)).property
  change Complex.exp ((-r/exp (-log (bwTrapezoidValue X e n)):ℝ):ℂ) = _
  rw [exp_neg, exp_log h, div_inv_eq_mul]

/-- The recursive right tail has exactly the taper's original
reciprocal energy, corner weights and alternating product character. -/
theorem bwRightTailWeight_eq_trapezoidTailExponent {T m : ℕ} (hm : m ≤ T)
    (X : BWTrapezoidArray T) (a r : ℝ) (n : ℕ) (hn : n ≤ T-m) :
    bwRightTailWeight n (a:ℂ) r (-bwTrapezoidDiagonalLog X (2*(T-n)) (n+1))
      (bwTrapezoidTailNative X n) = Complex.exp (bwTrapezoidTailExponent m X n a r:ℂ) := by
  induction n with
  | zero =>
    simp only [bwRightTailWeight,whittakerLogCharacter,bwTrapezoidTailExponent,Nat.sub_zero,
      mul_zero,range_zero,sum_empty,sub_zero]
    rw [bwTrapezoidTerminalLaplace]
    simp only [Pi.neg_apply,sum_neg_distrib,bwTrapezoidDiagonalLogSum,← Complex.exp_add]
    congr 1
    push_cast
    simp only [sum_range_one,Nat.zero_sub]
    ring_nf
  | succ n ih =>
    let d := 2*(T-(n+1))
    have hd : d = 2*m+2*(T-m-(n+1)) := by dsimp [d]; omega
    have hd2 : 2*(T-n) = d+2 := by dsimp [d]; omega
    have h0 : grskTrapezoidDiagonalLength T m d = n+2 := by
      rw [hd,grskTrapezoidDiagonalLength_tail_even hm (by omega)]
      omega
    have h1 : grskTrapezoidDiagonalLength T m (d+1) = n+1 := by
      rw [hd,grskTrapezoidDiagonalLength_tail_odd hm (by omega)]
      omega
    have h2 : grskTrapezoidDiagonalLength T m (d+1+1) = n+1 := by
      rw [show d+1+1 = 2*m+2*(T-m-n) by dsimp [d]; omega,
        grskTrapezoidDiagonalLength_tail_even hm (by omega)]
      omega
    simp only [bwRightTailWeight,bwTrapezoidTailNative_first,
      bwTrapezoidTailNative_second (by omega : n+1 ≤ T),bwTrapezoidTailNative_rest (by omega : n+1 ≤ T)]
    rw [ih (by omega),bwTrapezoidTerminalLaplace,bwTrapezoidTailExponent_succ (by omega : n+1 ≤ T)]
    have hG := bwTrapezoid_rankLink X h0 h1 a
    have hB := bwTrapezoid_sameWidthLink X h1 h2 0
    unfold bwStripLink at hB
    simp only [Complex.ofReal_zero,zero_mul,zero_sub] at hB
    change
      Complex.exp ((-r*bwTrapezoidValue X d (n+1):ℝ):ℂ) *
          (whittakerGiventalLink (a:ℂ)
            (whittakerLogCoordinates (fun i ↦ -bwTrapezoidDiagonalLog X d (n+2) i))
            (whittakerLogCoordinates (fun i ↦ -bwTrapezoidDiagonalLog X (d+1) (n+1) i)) *
          (whittakerBaxterKernel 0
            (whittakerLogCoordinates (fun i ↦ -bwTrapezoidDiagonalLog X (d+1) (n+1) i))
            (whittakerLogCoordinates (fun i ↦ -bwTrapezoidDiagonalLog X (2*(T-n)) (n+1) i)) *
            Complex.exp (bwTrapezoidTailExponent m X n a r:ℂ))) = _
    rw [hd2,hG,hB]
    simp only [← Complex.exp_add,bwTrapezoidDiagonalLogSum]
    congr 1
    push_cast
    ring

end HalfSpaceKPZ.Polymer
