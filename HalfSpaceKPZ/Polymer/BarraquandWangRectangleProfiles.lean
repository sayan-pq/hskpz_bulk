module

public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleEnergy
public import HalfSpaceKPZ.Polymer.BarraquandWangSpectralProfiles
import HalfSpaceKPZ.Polymer.GeometricRSKColumnLogType

/-! # Exact boundary profile factorization of the rectangular gRSK weight -/

noncomputable section

public section

open Finset Real MeasureTheory
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

/-- The Baxter factor between two native rectangular strip diagonals. -/
@[expose] def bwStripLink {n : ℕ} (p : ℝ) (x y : GRSKAnchorDiag (n+1)) : ℂ :=
  whittakerBaxterKernel (p:ℂ) (whittakerLogCoordinates (fun i ↦ -x i))
    (whittakerLogCoordinates (fun i ↦ -y i))

theorem bwRectangleStripLink_eq_exp {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (p : ℝ) (e : Fin h) :
    bwStripLink p (bwRectangleStripLog T e.castSucc) (bwRectangleStripLog T e.succ) =
      Complex.exp ((p*((∑ i, bwRectangleStripLog T e.castSucc i) -
        ∑ i, bwRectangleStripLog T e.succ i)-bwRectangleStripEnergy T e:ℝ):ℂ) := by
  let x := bwRectangleStripLog T e.castSucc
  let y := bwRectangleStripLog T e.succ
  have hx (i : Fin (n+1)) : exp (-x i) = ((T (bwRectangleStripCell e.castSucc i)).val)⁻¹ := by
    unfold x bwRectangleStripLog
    rw [exp_neg,exp_log (T _).property]
  have hy (i : Fin (n+1)) : exp (-y i) = ((T (bwRectangleStripCell e.succ i)).val)⁻¹ := by
    unfold y bwRectangleStripLog
    rw [exp_neg,exp_log (T _).property]
  unfold bwStripLink whittakerBaxterKernel whittakerLogCoordinates
  change Complex.exp ((p:ℂ)*(((∑ i, log (exp (-y i))) - ∑ i, log (exp (-x i)):ℝ):ℂ) -
    ((∑ i, (exp (-y i)/exp (-x i) + if i.val = 0 then 0 else
          exp (-x i)/exp (-y (previousIndex i))):ℝ):ℂ)) = _
  simp only [log_exp,sum_neg_distrib]
  have hE :
      (∑ i : Fin (n+1), (exp (-y i)/exp (-x i) +
        if i.val = 0 then 0 else exp (-x i)/exp (-y (previousIndex i)))) =
        bwRectangleStripEnergy T e := by
    simp only [hx,hy,inv_div_inv, sum_add_distrib,bwRectangleStripEnergy]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,ite_true,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false]
    exact sum_congr rfl (fun i _ ↦ by
      rw [show previousIndex i.succ = i.castSucc from Fin.ext rfl])
  have hEs :
      (∑ i : Fin (n+1), (exp (-y i)/exp (-x i) +
        if i.val = 0 then 0 else exp (-x i)/exp (-y (previousIndex i)))) =
        bwRectangleStripEnergy T e := hE
  rw [hEs]
  congr 1
  change (p:ℂ)*((-(∑ i, y i)- -(∑ i, x i):ℝ):ℂ) - (bwRectangleStripEnergy T e:ℂ) =
    ((p*((∑ i, x i)-∑ i, y i)-bwRectangleStripEnergy T e:ℝ):ℂ)
  push_cast
  ring

private theorem sum_diff_adjacent {h : ℕ} (f : Fin (h+1) → ℝ) :
    (∑ e : Fin h, (f e.castSucc-f e.succ)) = f 0 - f (Fin.last h) := by
  rw [sum_sub_distrib]
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  linarith

private theorem bwRectangleLeftPattern_exponent {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (θ α ρ : ℝ) :
    grskComplexSpectralPatternExponent (bwRectangleNorthShape θ α ρ) (bwRectangleLeftPattern T) =
      (((-grskLowerEnergy (bwRectangleLeftPattern T) -
        (ρ+2*θ)*(∑ i, bwRectangleStripLog T (0 : Fin (h+1)) i) -
        (α-θ)*log (T (0,Fin.last n)).val):ℝ):ℂ) := by
  let L := bwRectangleLeftPattern T
  let p := ρ+2*θ
  have he (i : Fin (n+1)) : bwRectangleNorthShape θ α ρ i *
      (log (grskColumnType L i):ℂ) =
      ((p*log (grskColumnType L i):ℝ):ℂ) +
        if i = 0 then (((α-θ)*log (grskColumnType L 0):ℝ):ℂ) else 0 := by
    by_cases hi : i = 0
    · subst i
      simp only [bwRectangleNorthShape,ite_true,p]
      push_cast
      ring
    · simp [bwRectangleNorthShape,p,hi]
  have hsum := grskColumnLogType_eq_sum_diag L
  change (∑ i, log (grskColumnType L i)) = _ at hsum
  have hzero : log (grskColumnType L 0) = log (T (0,Fin.last n)).val := by
    unfold L bwRectangleLeftPattern grskColumnType grskDiagonalProduct
    simp only [Fin.val_zero,_root_.min_zero,zero_add,ite_true,div_one,range_one,prod_singleton,grskDiagonalCell,Nat.sub_zero]
    rfl
  have hD (i : Fin (n+1)) : log (L (i,i)).val = bwRectangleStripLog T (0 : Fin (h+1)) i := by
    change log (T (Fin.castLE (by omega) i,i)).val = log (T (bwRectangleStripCell (0 : Fin (h+1)) i)).val
    have he : bwRectangleStripCell (0 : Fin (h+1)) i = (Fin.castLE (by omega) i,i) :=
      Prod.ext (Fin.ext (zero_add _)) rfl
    rw [he]
  unfold grskComplexSpectralPatternExponent
  change -(grskLowerEnergy L:ℂ) - ∑ i, bwRectangleNorthShape θ α ρ i * (log (grskColumnType L i):ℂ) = _
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← Complex.ofReal_sum,← mul_sum,hsum,hzero]
  simp_rw [hD]
  unfold L p
  push_cast
  ring

private theorem bwRectangleRightPattern_exponent {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) (ρ : ℝ) :
    grskComplexSpectralPatternExponent (fun _ ↦ -(ρ:ℂ)) (bwRectangleRightPattern T) =
      (((-grskLowerEnergy (bwRectangleRightPattern T) +
        ρ*(∑ i, bwRectangleStripLog T (Fin.last h) i)):ℝ):ℂ) := by
  let R := bwRectangleRightPattern T
  have hsum := grskColumnLogType_eq_sum_diag R
  change (∑ i, log (grskColumnType R i)) = _ at hsum
  unfold grskComplexSpectralPatternExponent
  change -(grskLowerEnergy R:ℂ) - ∑ i, -(ρ:ℂ) * (log (grskColumnType R i):ℂ) = _
  rw [← mul_sum,← Complex.ofReal_sum,hsum]
  have hD (i : Fin (n+1)) : log (R (i,i)).val = bwRectangleStripLog T (Fin.last h) i := rfl
  simp_rw [hD]
  push_cast
  ring

/-- The Laplace-weighted rectangular output weight is exactly the
product of the left triangle, Baxter links, and right triangle. -/
theorem bwRectangle_laplaceWeight_factorization {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (θ α ρ u : ℝ) :
    Complex.exp ((grskRectangularSpectralLogWeight (wallTailRectangleRowParameter (h+n) θ (θ+α))
      (fun _ ↦ θ) T-u*(T (Fin.last (h+n),Fin.last n)).val:ℝ):ℂ) =
      (Complex.exp ((-1/(T (0,0)).val:ℝ):ℂ) *
        Complex.exp (grskComplexSpectralPatternExponent (bwRectangleNorthShape θ α ρ) (bwRectangleLeftPattern T))) *
      (∏ e : Fin h, bwStripLink (ρ+2*θ) (bwRectangleStripLog T e.castSucc) (bwRectangleStripLog T e.succ)) *
      (Complex.exp ((-u*(T (Fin.last (h+n),Fin.last n)).val:ℝ):ℂ) *
        Complex.exp (grskComplexSpectralPatternExponent (fun _ ↦ -(ρ:ℂ)) (bwRectangleRightPattern T))) := by
  rw [grskRectangularSpectralLogWeight_bw,grskReciprocalEnergy_bwRectangle_split,
    bwRectangleLeftPattern_exponent,bwRectangleRightPattern_exponent]
  simp_rw [bwRectangleStripLink_eq_exp,← Complex.exp_sum]
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.ofReal_sum]
  congr 1
  have hs := sum_diff_adjacent (fun e : Fin (h+1) ↦ ∑ i, bwRectangleStripLog T e i)
  rw [sum_sub_distrib,← mul_sum,hs]
  push_cast
  ring

end HalfSpaceKPZ.Polymer
