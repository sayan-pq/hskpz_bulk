module

public import HalfSpaceKPZ.Polymer.ACQBackwardResidueDet
public import HalfSpaceKPZ.Polymer.ACQBackwardResidueKernel

/-! # Exact Fredholm factor of the finite crossed sine residues -/

noncomputable section

public section

open Finset MeasureTheory Matrix

namespace HalfSpaceKPZ.Polymer

theorem fredholmPlusDet_transpose {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (K : E → E → ℂ) :
    fredholmPlusDet μ (fun x y ↦ K y x) = fredholmPlusDet μ K := by
  unfold fredholmPlusDet
  congr 1
  funext n
  unfold fredholmPlusTerm
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ Matrix.det_transpose
    (Matrix.of fun (i j : Fin n) ↦ K (x i) (x j)))

/-- The exact finite higher-sine residue operator has Fredholm
determinant one. -/
theorem fredholmPlusDet_backwardSineResidueSum_eq_one (d J : ℕ) (hd : 0 < d)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) :
    fredholmPlusDet volume (backwardSineResidueSum d J γ r) = 1 := by
  let m (i : Fin J) := i.val+1
  let c (i : Fin J) : ℂ := -((2*(Real.pi:ℂ))⁻¹*(-1:ℂ)^(i.val+1))
  have hpoint (x : ℝ) : residueVerticalPoint (1/2) x = backwardOppositePoint x := by
    norm_num [residueVerticalPoint,backwardOppositePoint]
  have hK : backwardSineResidueSum d J γ r =
      fun x y ↦ acqBackwardResidueKernel d γ r (1/2) m c y x := by
    funext x y
    unfold backwardSineResidueSum acqBackwardResidueKernel
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ backwardSineResidueKernel d (j+1) γ r x y) J]
    apply Finset.sum_congr rfl
    intro j _
    unfold backwardSineResidueKernel m c
    rw [hpoint,hpoint,div_eq_mul_inv,
      show backwardOppositePoint y-((j.val+1:ℕ):ℂ)-backwardOppositePoint x =
        -(backwardOppositePoint x-backwardOppositePoint y+((j.val+1:ℕ):ℂ)) by ring,inv_neg]
    ring
  rw [hK,fredholmPlusDet_transpose]
  exact fredholmPlusDet_acqBackwardResidueKernel_eq_one d hd hγ hr (by norm_num)
    m (fun i ↦ Nat.succ_pos i.val) c

end HalfSpaceKPZ.Polymer
