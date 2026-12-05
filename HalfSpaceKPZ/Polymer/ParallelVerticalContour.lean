module

public import HalfSpaceKPZ.Polymer.VerticalContourShift
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Moving a finite family of vertical contours one at a time -/

public section

open Filter Finset MeasureTheory Set
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

/-- Coordinate points on vertical lines with potentially different real
parts. -/
@[expose] def finiteVerticalPoint {d : ℕ} (a y : Fin d → ℝ) : Fin d → ℂ :=
  fun i ↦ (a i:ℂ)+(y i:ℂ)*Complex.I

private theorem finiteVerticalPoint_insertNth {m : ℕ} (i : Fin (m+1)) (a t : ℝ)
    (x y : Fin m → ℝ) :
    finiteVerticalPoint (i.insertNth a x) (i.insertNth t y) =
      i.insertNth ((a:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · simp only [finiteVerticalPoint,Fin.insertNth_apply_same]
  · simp only [finiteVerticalPoint,Fin.insertNth_apply_succAbove]

private theorem integral_finiteVerticalPoint_insertNth_eq {m : ℕ} (i : Fin (m+1))
    (F : (Fin (m+1) → ℂ) → ℂ) (x : Fin m → ℝ) (a : ℝ)
    (hI : Integrable (fun y : Fin (m+1) → ℝ ↦ F (finiteVerticalPoint (i.insertNth a x) y))) :
    (∫ y : Fin (m+1) → ℝ, F (finiteVerticalPoint (i.insertNth a x) y)) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ, F (i.insertNth ((a:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) i).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) i).symm
  have hComp : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      F (finiteVerticalPoint (i.insertNth a x) (e p))) ((volume : Measure ℝ).prod volume) := by
    change Integrable _ (volume : Measure (ℝ × (Fin m → ℝ)))
    exact he.integrable_comp_of_integrable hI
  have hMap := he.integral_comp' (fun y : Fin (m+1) → ℝ ↦ F (finiteVerticalPoint (i.insertNth a x) y))
  change (∫ p : ℝ × (Fin m → ℝ), F (finiteVerticalPoint (i.insertNth a x) (e p))) = _ at hMap
  rw [← hMap]
  change (∫ p : ℝ × (Fin m → ℝ), F (finiteVerticalPoint (i.insertNth a x) (e p))
    ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm _ hComp]
  change (∫ y : Fin m → ℝ, ∫ t : ℝ, F (finiteVerticalPoint (i.insertNth a x) (i.insertNth t y))) = _
  simp only [finiteVerticalPoint_insertNth]

/-- A single line in a product contour can be shifted if the integrand
is holomorphic in that variable and the two horizontal sides vanish. -/
theorem integral_finiteVerticalPoint_shift_one {m : ℕ} (i : Fin (m+1))
    (F : (Fin (m+1) → ℂ) → ℂ) (x : Fin m → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hD : ∀ y : Fin m → ℝ, DifferentiableOn ℂ (fun z ↦ F (i.insertNth z (finiteVerticalPoint x y)))
      {z | a ≤ z.re ∧ z.re ≤ b})
    (hI₁ : Integrable (fun y : Fin (m+1) → ℝ ↦ F (finiteVerticalPoint (i.insertNth a x) y)))
    (hI₂ : Integrable (fun y : Fin (m+1) → ℝ ↦ F (finiteVerticalPoint (i.insertNth b x) y)))
    (hA : ∀ y : Fin m → ℝ, Integrable (fun t : ℝ ↦
      F (i.insertNth ((a:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y))))
    (hB : ∀ y : Fin m → ℝ, Integrable (fun t : ℝ ↦
      F (i.insertNth ((b:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y))))
    (hLo : ∀ y : Fin m → ℝ, Tendsto (fun n : ℕ ↦ ∫ t in a..b,
      F (i.insertNth ((t:ℂ)+(-(n:ℝ):ℂ)*Complex.I) (finiteVerticalPoint x y))) atTop (𝓝 0))
    (hHi : ∀ y : Fin m → ℝ, Tendsto (fun n : ℕ ↦ ∫ t in a..b,
      F (i.insertNth ((t:ℂ)+(n:ℂ)*Complex.I) (finiteVerticalPoint x y))) atTop (𝓝 0)) :
    (∫ y : Fin (m+1) → ℝ, F (finiteVerticalPoint (i.insertNth b x) y)) =
      ∫ y : Fin (m+1) → ℝ, F (finiteVerticalPoint (i.insertNth a x) y) := by
  rw [integral_finiteVerticalPoint_insertNth_eq i F x b hI₂,
    integral_finiteVerticalPoint_insertNth_eq i F x a hI₁]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ verticalIntegral_limits_eq_of_horizontal_decay hab (hD y) ?_ ?_ (hLo y) (hHi y)
  · exact intervalIntegral_tendsto_integral (hA y) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  · exact intervalIntegral_tendsto_integral (hB y) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop

/-- A box of lines can move through a holomorphic box with a common
integrable bound and decaying horizontal factors. -/
theorem integral_finiteVerticalPoint_shift_box {m : ℕ} (F : (Fin (m+1) → ℂ) → ℂ)
    {a b : ℝ} (hab : a ≤ b) {C : ℝ} {g : ℝ → ℝ} (hg : Integrable g)
    (hLo : Tendsto (fun n : ℕ ↦ g (-(n:ℝ))) atTop (𝓝 0))
    (hHi : Tendsto (fun n : ℕ ↦ g (n:ℝ)) atTop (𝓝 0))
    (hBound : ∀ x : Fin (m+1) → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y : Fin (m+1) → ℝ,
      ‖F (finiteVerticalPoint x y)‖ ≤ C*∏ i, g (y i))
    (hM : ∀ x : Fin (m+1) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      AEStronglyMeasurable (fun y : Fin (m+1) → ℝ ↦ F (finiteVerticalPoint x y)))
    (hD : ∀ (i : Fin (m+1)) (x y : Fin m → ℝ), (∀ j, x j ∈ Set.Icc a b) →
      DifferentiableOn ℂ (fun z ↦ F (i.insertNth z (finiteVerticalPoint x y)))
        {z | a ≤ z.re ∧ z.re ≤ b}) :
    (∫ y : Fin (m+1) → ℝ, F (finiteVerticalPoint (fun _ ↦ b) y)) =
      ∫ y : Fin (m+1) → ℝ, F (finiteVerticalPoint (fun _ ↦ a) y) := by
  classical
  let J (x : Fin (m+1) → ℝ) := ∫ y : Fin (m+1) → ℝ, F (finiteVerticalPoint x y)
  have hI (x : Fin (m+1) → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) :
      Integrable (fun y : Fin (m+1) → ℝ ↦ F (finiteVerticalPoint x y)) :=
    ((Integrable.fintype_prod fun _ ↦ hg).const_mul C).mono' (hM x hx) (ae_of_all _ (hBound x hx))
  have hStep (i : Fin (m+1)) (x : Fin m → ℝ) (hx : ∀ j, x j ∈ Set.Icc a b) :
      J (i.insertNth b x) = J (i.insertNth a x) := by
    have hx' (c : ℝ) (hc : c ∈ Set.Icc a b) : ∀ j, i.insertNth (α := fun _ ↦ ℝ) c x j ∈ Set.Icc a b := by
      intro j
      refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
      · simpa only [Fin.insertNth_apply_same] using hc
      · simpa only [Fin.insertNth_apply_succAbove] using hx k
    have hE (y : Fin m → ℝ) (s t : ℝ) (hs : s ∈ Set.Icc a b) :
        ‖F (i.insertNth ((s:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y))‖ ≤
          (C*∏ j, g (y j))*g t := by
      rw [← finiteVerticalPoint_insertNth]
      refine (hBound (i.insertNth s x) (hx' s hs) (i.insertNth t y)).trans_eq ?_
      rw [Fin.prod_univ_succAbove _ i,Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      ring
    have hSlice (y : Fin m → ℝ) (s : ℝ) (hs : s ∈ Set.Icc a b) :
        Integrable (fun t : ℝ ↦ F (i.insertNth ((s:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y))) := by
      have hCont : Continuous (fun t : ℝ ↦ F (i.insertNth ((s:ℂ)+(t:ℂ)*Complex.I) (finiteVerticalPoint x y))) := by
        have hLine : Continuous (fun t : ℝ ↦ (s:ℂ)+(t:ℂ)*Complex.I) := by fun_prop
        refine (hD i x y hx).continuousOn.comp_continuous hLine ?_
        intro t
        simpa only [mem_ofPred,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
          Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] using And.intro hs.1 hs.2
      exact (hg.const_mul (C*∏ j, g (y j))).mono' hCont.aestronglyMeasurable (ae_of_all _ fun t ↦ hE y s t hs)
    have hHorizontal {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ g (s n)) atTop (𝓝 0)) (y : Fin m → ℝ) :
        Tendsto (fun n ↦ ∫ t in a..b,
          F (i.insertNth ((t:ℂ)+(s n:ℂ)*Complex.I) (finiteVerticalPoint x y))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hT := (hs.const_mul (C*∏ j, g (y j))).mul_const |b-a|
      simp only [mul_zero,zero_mul] at hT
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hT
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hab] at ht
      exact hE y t (s n) ⟨ht.1.le,ht.2⟩
    exact integral_finiteVerticalPoint_shift_one i F x hab (fun y ↦ hD i x y hx)
      (hI _ (hx' _ ⟨le_rfl,hab⟩)) (hI _ (hx' _ ⟨hab,le_rfl⟩))
      (fun y ↦ hSlice y a ⟨le_rfl,hab⟩) (fun y ↦ hSlice y b ⟨hab,le_rfl⟩)
      (fun y ↦ by simpa only [Complex.ofReal_neg] using hHorizontal hLo y)
      (fun y ↦ by simpa only [Complex.ofReal_natCast] using hHorizontal hHi y)
  let u (S : Finset (Fin (m+1))) (i : Fin (m+1)) := if i ∈ S then b else a
  have hAll (S : Finset (Fin (m+1))) : J (u S) = J (fun _ ↦ a) := by
    induction S using Finset.induction_on with
    | empty => simp [u]
    | insert i S hi ih =>
      let x (j : Fin m) := u S (i.succAbove j)
      have hx (j : Fin m) : x j ∈ Set.Icc a b := by
        unfold x u
        split
        · exact ⟨hab,le_rfl⟩
        · exact ⟨le_rfl,hab⟩
      have h₁ : u S = i.insertNth a x := by
        funext j
        refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
        · simp [u,hi]
        · simp [x]
      have h₂ : u (insert i S) = i.insertNth b x := by
        funext j
        refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
        · simp [u]
        · simp [x,u,Fin.succAbove_ne]
      exact (congrArg J h₂).trans ((hStep i x hx).trans ((congrArg J h₁).symm.trans ih))
  simpa only [u,Finset.mem_univ,ite_true,J] using hAll univ

end HalfSpaceKPZ.Polymer
