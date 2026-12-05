module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor

/-! # Equal-volume cells of a finite-dimensional affine lattice -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

variable {ι : Type*} [Fintype ι]

@[expose] def affineLatticePoint (h s : ℝ) (q : ι → ℤ) (i : ι) : ℝ :=
  s+h*(q i:ℝ)

@[expose] def affineLatticeFloor (h s : ℝ) (x : ι → ℝ) (i : ι) : ℤ :=
  ⌊(x i-s)/h⌋

@[expose] def affineLatticeCell (h s : ℝ) (q : ι → ℤ) : Set (ι → ℝ) :=
  univ.pi fun i ↦ Ico (affineLatticePoint h s q i) (affineLatticePoint h s q i+h)

theorem measurableSet_affineLatticeCell (h s : ℝ) (q : ι → ℤ) :
    MeasurableSet (affineLatticeCell h s q) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

omit [Fintype ι] in
theorem mem_affineLatticeCell_iff_floor {h : ℝ} (hh : 0 < h) (s : ℝ)
    (q : ι → ℤ) (x : ι → ℝ) :
    x ∈ affineLatticeCell h s q ↔ affineLatticeFloor h s x = q := by
  rw [affineLatticeCell,mem_univ_pi,funext_iff]
  apply forall_congr'
  intro i
  rw [affineLatticeFloor,Int.floor_eq_iff,mem_Ico,le_div_iff₀ hh,div_lt_iff₀ hh,
    affineLatticePoint]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

omit [Fintype ι] in
theorem affineLatticePoint_floor_bounds {h : ℝ} (hh : 0 < h) (s : ℝ) (x : ι → ℝ) (i : ι) :
    let y := affineLatticePoint h s (affineLatticeFloor h s x) i
    y ≤ x i ∧ x i < y+h :=
  mem_univ_pi.mp ((mem_affineLatticeCell_iff_floor hh s _ x).mpr rfl) i

omit [Fintype ι] in
theorem tendsto_affineLatticePoint_floor {h s : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hzero : Tendsto h atTop (𝓝 0)) (x : ι → ℝ) :
    Tendsto (fun n ↦ affineLatticePoint (h n) (s n) (affineLatticeFloor (h n) (s n) x))
      atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hlo : Tendsto (fun n ↦ x i-h n) atTop (𝓝 (x i)) := by
    simpa only [sub_zero] using hzero.const_sub (x i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro n
    have hb := (affineLatticePoint_floor_bounds (hh n) (s n) x i).2
    linarith
  · exact fun n ↦ (affineLatticePoint_floor_bounds (hh n) (s n) x i).1

theorem volume_affineLatticeCell {h : ℝ} (hh : 0 < h) (s : ℝ) (q : ι → ℤ) :
    volume (affineLatticeCell h s q) = ENNReal.ofReal (h^(Fintype.card ι)) := by
  rw [affineLatticeCell,volume_pi_pi,ENNReal.ofReal_pow hh.le]
  simp only [Real.volume_Ico,add_sub_cancel_left,Finset.prod_const,Finset.card_univ]

open Classical in
@[expose] def affineLatticeCellTest (h s : ℝ) (A : Finset (ι → ℤ)) (f : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : ℝ :=
  let p := affineLatticeFloor h s x
  if p ∈ A then f (affineLatticePoint h s p) else 0

theorem affineLatticeCellTest_eq_sum {h : ℝ} (hh : 0 < h) (s : ℝ)
    (A : Finset (ι → ℤ)) (f : (ι → ℝ) → ℝ) :
    affineLatticeCellTest h s A f = fun x ↦ ∑ q ∈ A,
      (affineLatticeCell h s q).indicator (fun _ ↦ f (affineLatticePoint h s q)) x := by
  classical
  funext x
  let p := affineLatticeFloor h s x
  change (if p ∈ A then f (affineLatticePoint h s p) else 0) = _
  have hSum := Finset.sum_congr (s₁ := A) rfl (fun q _ ↦
    show (affineLatticeCell h s q).indicator (fun _ ↦ f (affineLatticePoint h s q)) x =
      if p=q then f (affineLatticePoint h s q) else 0 by
      rw [indicator_apply,mem_affineLatticeCell_iff_floor hh]
      by_cases he : p=q
      · rw [ite_eq_left (show affineLatticeFloor h s x=q from he),ite_eq_left he]
      · rw [ite_eq_right (show affineLatticeFloor h s x≠q from he),ite_eq_right he])
  rw [hSum]
  by_cases hp : p ∈ A
  · rw [ite_eq_left hp,Finset.sum_eq_single_of_mem p hp]
    · rw [ite_eq_left rfl]
    · intro q _ hq
      rw [ite_eq_right hq.symm]
  · rw [ite_eq_right hp,Finset.sum_eq_zero]
    intro q hq
    rw [ite_eq_right (show p ≠ q from fun e ↦ hp (e.symm ▸ hq))]

theorem measurable_affineLatticeCellTest {h : ℝ} (hh : 0 < h) (s : ℝ)
    (A : Finset (ι → ℤ)) (f : (ι → ℝ) → ℝ) :
    Measurable (affineLatticeCellTest h s A f) := by
  rw [affineLatticeCellTest_eq_sum hh]
  exact Finset.measurable_sum _ fun q _ ↦
    measurable_const.indicator (measurableSet_affineLatticeCell h s q)

theorem integral_affineLatticeCellTest {h : ℝ} (hh : 0 < h) (s : ℝ)
    (A : Finset (ι → ℤ)) (f : (ι → ℝ) → ℝ) :
    (∫ x, affineLatticeCellTest h s A f x) =
      h^(Fintype.card ι) * ∑ q ∈ A, f (affineLatticePoint h s q) := by
  rw [affineLatticeCellTest_eq_sum hh,integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [integral_indicator_const _ (measurableSet_affineLatticeCell h s q)]
    simp only [MeasureTheory.measureReal_def,volume_affineLatticeCell hh,
      ENNReal.toReal_ofReal (pow_nonneg hh.le _),smul_eq_mul]
  · intro q _
    apply (integrable_indicator_iff (measurableSet_affineLatticeCell h s q)).mpr
    exact integrableOn_const (by rw [volume_affineLatticeCell hh]; exact ENNReal.ofReal_ne_top)

end HalfSpaceKPZ
