module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidOutputType
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidTailWeight

/-! # The full trapezoid density as a common strip and a recursive tail weight -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private theorem bwTrapezoidStripCharacter_sum (h : ℕ) (D : ℕ → ℝ) :
    (∑ e : Fin h, (D e.castSucc.val-D e.succ.val)) = D 0 - D h := by
  rw [sum_sub_distrib]
  have he := (Fin.sum_univ_succ (fun e : Fin (h+1) ↦ D e.val)).symm.trans
    (Fin.sum_univ_castSucc (fun e : Fin (h+1) ↦ D e.val))
  change D 0 + (∑ e : Fin h, D e.succ.val) =
    (∑ e : Fin h, D e.castSucc.val) + D h at he
  linarith

@[expose] def bwTrapezoidJointWeight {n h : ℕ} (θ α ρ u : ℝ)
    (z : BWStrip n h × BWTail n) : ℂ :=
  bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z.1 0) *
    bwStripWeight (ρ+2*θ) z.1 *
    Complex.exp (((ρ+2*θ)*(∑ i, bwStripDiagonal z.1 (Fin.last h) i):ℝ):ℂ) *
    bwRightTailWeight n ((2*θ:ℝ):ℂ) (2*u) (-bwStripDiagonal z.1 (Fin.last h)) z.2

private theorem bwTrapezoidLeftProfile_eq_native {T m : ℕ} (hm : m ≤ T)
    (X : BWTrapezoidArray T) (θ α ρ : ℝ) :
    bwTrapezoidLeftProfile θ α ρ (bwTrapezoidDiagonalLog X 0 (T-m+1)) =
      Complex.exp (((-1/(2*bwTrapezoidValue X 0 0) -
        (ρ+θ)*bwTrapezoidDiagonalLogSum X 0 (T-m+1) -
        α*grskAlternatingLog X (grskReflectedTrapezoidLastDiagonal
          (T := (T:ℤ)) (m := (m:ℤ)) (Int.natCast_nonneg m) (by exact_mod_cast hm))):ℝ):ℂ) := by
  rw [grskAlternatingLog_eq_bwTrapezoid hm X]
  unfold bwTrapezoidLeftProfile grskWhittakerTrapezoidLeftProfile bwTrapezoidDiagonalLogSum
  congr 1
  have hp : 0 < bwTrapezoidValue X 0 0 := (X (bwTrapezoidSite T 0 0)).property
  rw [show exp (bwTrapezoidDiagonalLog X 0 (T-m+1) 0) = bwTrapezoidValue X 0 0 from exp_log hp]

private theorem bwTrapezoidStripWeight_eq_native {T m : ℕ} (hm : m ≤ T)
    (y : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) (p : ℝ) :
    let X := bwTrapezoidPaddedOutput y
    bwStripWeight p (bwTrapezoidStripCoordinates T m hm y).1 =
      Complex.exp ((p*(bwTrapezoidDiagonalLogSum X 0 (T-m+1) -
        bwTrapezoidDiagonalLogSum X (2*m) (T-m+1)) -
          (∑ e ∈ range (2*m), bwTrapezoidSliceEnergy m X e):ℝ):ℂ) := by
  intro X
  have hd (e : Fin (2*m+1)) :
      bwStripDiagonal (bwTrapezoidStripCoordinates T m hm y).1 e =
        bwTrapezoidDiagonalLog X e.val (T-m+1) :=
    funext (bwTrapezoidStripCoordinates_strip T m hm y e)
  have hl (e : Fin (2*m)) :
      bwStripLink p (bwStripDiagonal (bwTrapezoidStripCoordinates T m hm y).1 e.castSucc)
          (bwStripDiagonal (bwTrapezoidStripCoordinates T m hm y).1 e.succ) =
        Complex.exp ((p*(bwTrapezoidDiagonalLogSum X e.val (T-m+1) -
          bwTrapezoidDiagonalLogSum X (e.val+1) (T-m+1)) -
            bwTrapezoidSliceEnergy m X e.val:ℝ):ℂ) := by
    rw [hd,hd]
    exact bwTrapezoid_sameWidthLink X
      (grsk_lowerDiagonal_common_width (e := e.val) hm (by have := e.isLt; omega)).1
      (grsk_lowerDiagonal_common_width (e := e.val+1) hm (by have := e.isLt; omega)).1 p
  unfold bwStripWeight
  simp_rw [hl,← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun e ↦ bwTrapezoidSliceEnergy m X e)]
  congr 2
  exact congrArg (p*·) (bwTrapezoidStripCharacter_sum (2*m) (fun e ↦ bwTrapezoidDiagonalLogSum X e (T-m+1)))

/-- The exponent of the finite trapezoid density without the constant
arising from the independent Gamma input laws. -/
@[expose] def bwTrapezoidOutputExponent {T m : ℕ} (hm : m ≤ T) (θ α u : ℝ)
    (y : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) : ℝ :=
  let X := bwTrapezoidPaddedOutput y;
  -(grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X)/2 -
    θ*grskTrapezoidLogType (T:ℤ) (m:ℤ) X -
    α*grskAlternatingLog X (grskReflectedTrapezoidLastDiagonal
      (T := (T:ℤ)) (m := (m:ℤ)) (Int.natCast_nonneg m) (by exact_mod_cast hm)) -
    u*grskTrapezoidCornerSum (T := (T:ℤ)) (Int.natCast_nonneg m) y

/-- The original trapezoid reciprocal energy, type characters and corner
test factor into the left boundary, the common strip and the taper. -/
theorem ae_bwTrapezoidJointWeight_eq_outputExponent {T m : ℕ} (hm : m ≤ T) (θ α ρ u : ℝ) :
    ∀ᵐ y ∂(volume : Measure (GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ)),
      (let z := bwTrapezoidStripCoordinates T m hm y
       bwTrapezoidJointWeight θ α ρ u (z.1,-z.2)) =
        Complex.exp (bwTrapezoidOutputExponent hm θ α u y:ℂ) := by
  filter_upwards [ae_grskTrapezoidLogType_eq_bwTrapezoidTypeCharacter hm] with y hT
  let X := bwTrapezoidPaddedOutput y
  let q := bwTrapezoidStripCoordinates T m hm y
  have hE : grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X / 2 =
      1/(2*bwTrapezoidValue X 0 0) + ∑ e ∈ range (2*T), bwTrapezoidSliceEnergy m X e :=
    grskEnergyOn_bwTrapezoid_split hm X (grskTranspose_reflectLower _)
  have hD (e : Fin (2*m+1)) : bwStripDiagonal q.1 e =
      bwTrapezoidDiagonalLog X e.val (T-m+1) :=
    funext (bwTrapezoidStripCoordinates_strip T m hm y e)
  have hR := bwRightTailWeight_eq_trapezoidTailExponent hm X (2*θ) (2*u) (T-m) le_rfl
  have hNative : bwTrapezoidTailNative X (T-m) = -q.2 := bwTrapezoidTailNative_eq_coord hm y
  rw [show 2*(T-(T-m)) = 2*m by omega,hNative] at hR
  have hStrip := bwTrapezoidStripWeight_eq_native hm y (ρ+2*θ)
  dsimp only at hStrip
  change bwTrapezoidJointWeight θ α ρ u (q.1,-q.2) = _
  unfold bwTrapezoidJointWeight
  dsimp only
  rw [hStrip,hD,hD,Fin.val_zero,Fin.val_last,bwTrapezoidLeftProfile_eq_native hm,hR]
  simp only [bwTrapezoidOutputExponent]
  have hK := grskTrapezoidCornerSum_eq_bwTrapezoid hm y
  dsimp only at hK
  change grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) (bwTrapezoidPaddedOutput y) / 2 = _ at hE
  have hEn := congrArg (fun v : ℝ ↦ -v) hE
  simp only [← neg_div] at hEn
  change grskTrapezoidCornerSum (T := (T:ℤ)) (Int.natCast_nonneg m) y =
    2*∑ k ∈ range (T-m+1), bwTrapezoidValue (bwTrapezoidPaddedOutput y) (2*m+2*k) (T-m-k) at hK
  rw [hEn,hT,hK]
  simp only [bwTrapezoidTypeCharacter,bwTrapezoidTailExponent]
  rw [show 2*(T-(T-m)) = 2*m by omega,
    show 2*T = 2*m+2*(T-m) by omega,
    sum_range_add (fun e ↦ bwTrapezoidSliceEnergy m X e) (2*m) (2*(T-m))]
  simp only [← Complex.exp_add,bwTrapezoidDiagonalLogSum]
  congr 1
  push_cast
  ring

end HalfSpaceKPZ.Polymer
