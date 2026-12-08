import SixVertexJams.StepFredholm
import SixVertexJams.AiryFredholmGap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Prod.Lex

/-! # Multitime Fredholm convergence through upper spatial bands -/

namespace SixVertexJams.GeometricLPP

open Filter Set MeasureTheory SixVertexJams.Airy
open scoped Topology ENNReal

noncomputable section

def pngBandGrid {ι : Type*} (a : ι → ℝ) (ε : ℝ) (i : ι) (k : ℕ) : ℝ :=
  a i + ((k : ℝ)+1)*ε

def pngBandCell {ι : Type*} {N : ℕ} (a : ι → ℝ) (ε : ℝ) (p : ι × Fin (N+1)) : Set (ι × ℝ) :=
  {p.1} ×ˢ Ioc (a p.1+(p.2.val : ℝ)*ε) (pngBandGrid a ε p.1 p.2.val)

private theorem measurable_pngBandCell {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {N : ℕ} (a : ι → ℝ) (ε : ℝ) (p : ι × Fin (N+1)) : MeasurableSet (pngBandCell a ε p) :=
  (measurableSet_singleton _).prod measurableSet_Ioc

private theorem pairwise_disjoint_pngBandCell {ι : Type*} {N : ℕ} (a : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Pairwise fun i j : ι × Fin (N+1) => Disjoint (pngBandCell a ε i) (pngBandCell a ε j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ⟨s,x⟩ hi hj
  have hs : i.1 = j.1 := (Set.mem_singleton_iff.mp hi.1).symm.trans (Set.mem_singleton_iff.mp hj.1)
  have hne : i.2.val ≠ j.2.val := fun h => hij (Prod.ext hs (Fin.ext h))
  have hi' := hi.2
  have hj' := hj.2
  change a i.1+(i.2.val : ℝ)*ε < x ∧ x ≤ pngBandGrid a ε i.1 i.2.val at hi'
  change a j.1+(j.2.val : ℝ)*ε < x ∧ x ≤ pngBandGrid a ε j.1 j.2.val at hj'
  rw [hs] at hi'
  simp only [pngBandGrid] at hi' hj' 
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i.2.val : ℝ)+1 ≤ (j.2.val : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hε.le]
  · have h' : (j.2.val : ℝ)+1 ≤ (i.2.val : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hε.le]

private theorem pngBandCell_mass {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {N : ℕ} (a : ι → ℝ) {L ε : ℝ} (hε : 0 < ε) (hL : ∀ i, L ≤ a i)
    (p : ι × Fin (N+1)) :
    (Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L))) (pngBandCell a ε p) =
      ENNReal.ofReal ε := by
  unfold pngBandCell pngBandGrid
  rw [Measure.prod_prod, Measure.count_singleton, one_mul, Measure.restrict_apply measurableSet_Ioc]
  have hS : Ioc (a p.1 + (p.2.val : ℝ)*ε) (a p.1 + ((p.2.val : ℝ)+1)*ε) ⊆ Ioi L :=
    fun x hx => (hL p.1).trans_lt (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hx.1)
  rw [Set.inter_eq_left.mpr hS, Real.volume_Ioc]
  congr 1
  ring

private theorem exists_eventually_in_pngBandCell {ι : Type*} {M : ℕ → ℕ} (a : ι → ℝ)
    (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N)
    (hCap : Tendsto (fun N : ℕ => ((M N : ℝ)+1)*ε N) atTop atTop)
    {i : ι} {x : ℝ} (hx : a i < x) :
    ∃ k : ∀ N, Fin (M N+1), ∀ᶠ N in atTop, (i,x) ∈ pngBandCell a (ε N) (i,k N) := by
  classical
  let R (N : ℕ) := (x-a i)/ε N
  let j (N : ℕ) := ⌈R N⌉₊-1
  let k (N : ℕ) : Fin (M N+1) := if h : j N < M N+1 then ⟨j N,h⟩ else 0
  refine ⟨k,?_⟩
  filter_upwards [hCap.eventually_ge_atTop (x-a i)] with N hN
  have hp : 0 < R N := div_pos (sub_pos.mpr hx) (hε N)
  have hC : 0 < ⌈R N⌉₊ := Nat.ceil_pos.mpr hp
  have hEq : j N + 1 = ⌈R N⌉₊ := Nat.sub_add_cancel (by omega)
  have hC' : ((⌈R N⌉₊ : ℕ) : ℝ) < R N+1 := Nat.ceil_lt_add_one hp.le
  have hR : R N ≤ ((M N : ℝ)+1) := (div_le_iff₀ (hε N)).mpr hN
  have hCeil : ⌈R N⌉₊ ≤ M N+1 := (Nat.ceil_le).mpr (by simpa only [Nat.cast_succ] using hR)
  have hJ : j N < M N+1 := by omega
  have hK : (k N).val = j N := by simp only [k, dif_pos hJ]
  have hLower : (j N : ℝ) < R N := by
    have hcast : (j N : ℝ)+1 = ((⌈R N⌉₊ : ℕ) : ℝ) := by exact_mod_cast hEq
    linarith
  have hUpper : R N ≤ (j N : ℝ)+1 := by
    have hcast : (j N : ℝ)+1 = ((⌈R N⌉₊ : ℕ) : ℝ) := by exact_mod_cast hEq
    rw [hcast]
    exact Nat.le_ceil _
  constructor
  · exact Set.mem_singleton _
  · change a i+((k N).val : ℝ)*ε N < x ∧ x ≤ pngBandGrid a (ε N) i (k N).val
    rw [hK, pngBandGrid]
    exact ⟨by linarith [(lt_div_iff₀ (hε N)).mp hLower],
      by linarith [(div_le_iff₀ (hε N)).mp hUpper]⟩

private theorem tendsTo_pngBandGrid {ι : Type*} {M : ℕ → ℕ} (a : ι → ℝ) (ε : ℕ → ℝ)
    (hε : ∀ N, 0 < ε N) (he : Tendsto ε atTop (𝓝 0))
    {i : ι} {x : ℝ} {k : ∀ N, Fin (M N+1)}
    (hk : ∀ᶠ N in atTop, (i,x) ∈ pngBandCell a (ε N) (i,k N)) :
    Tendsto (fun N => pngBandGrid a (ε N) i (k N).val) atTop (𝓝 x) := by
  have hLim : Tendsto (fun N => x+ε N) atTop (𝓝 x) := by simpa using he.const_add x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim ?_ ?_
  · exact hk.mono fun _ h => h.2.2
  · filter_upwards [hk] with N h
    have hh := h.2.1
    change a i+((k N).val : ℝ)*ε N < x at hh
    unfold pngBandGrid
    nlinarith

private theorem pngBandStep_exp_bound {ι : Type*} [Fintype ι] {N : ℕ}
    (K : Matrix (ι × Fin (N+1)) (ι × Fin (N+1)) ℝ)
    (a : ι → ℝ) {ε C δ : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hB : ∀ i j,
      |K i j/ε| ≤ C*Real.exp (-δ*pngBandGrid a ε i.1 i.2.val)*
        Real.exp (-δ*pngBandGrid a ε j.1 j.2.val)) (x y : ι × ℝ) :
    |stepKernel K (pngBandCell a ε) ε (x,y)| ≤ C*Real.exp (-δ*x.2)*Real.exp (-δ*y.2) := by
  have hD := pairwise_disjoint_pngBandCell (N := N) a hε
  by_cases hx : ∃ i : ι × Fin (N+1), x ∈ pngBandCell a ε i
  · obtain ⟨i,hi⟩ := hx
    by_cases hy : ∃ j : ι × Fin (N+1), y ∈ pngBandCell a ε j
    · obtain ⟨j,hj⟩ := hy
      rw [stepKernel_eq_on_cells K hD ε hi hj]
      refine (hB i j).trans ?_
      have hX : Real.exp (-δ*pngBandGrid a ε i.1 i.2.val) ≤ Real.exp (-δ*x.2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi.2.2 (neg_nonpos.mpr hδ.le))
      have hY : Real.exp (-δ*pngBandGrid a ε j.1 j.2.val) ≤ Real.exp (-δ*y.2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj.2.2 (neg_nonpos.mpr hδ.le))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hX hC) hY (Real.exp_pos _).le
        (mul_nonneg hC (Real.exp_pos (-δ*x.2)).le)
    · rw [stepKernel_eq_zero_of_outside_right K _ _ (not_exists.mp hy), abs_zero]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos (-δ*x.2)).le) (Real.exp_pos (-δ*y.2)).le
  · rw [stepKernel_eq_zero_of_outside_left K _ _ (not_exists.mp hx), abs_zero]
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos (-δ*x.2)).le) (Real.exp_pos (-δ*y.2)).le

private theorem tendsto_pngBandStep {ι : Type*} {M : ℕ → ℕ} [Fintype ι] [LinearOrder ι]
    (K : ∀ N, Matrix (ι × Fin (M N+1)) (ι × Fin (M N+1)) ℝ)
    (Klim : (ι × ℝ) × (ι × ℝ) → ℝ)
    (a : ι → ℝ)
    (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) (he : Tendsto ε atTop (𝓝 0))
    (hCap : Tendsto (fun N : ℕ => ((M N : ℝ)+1)*ε N) atTop atTop)
    (hPoint : ∀ i j x y (k₁ k₂ : ∀ N, Fin (M N+1)),
      Tendsto (fun N => pngBandGrid a (ε N) i (k₁ N).val) atTop (𝓝 x) →
      Tendsto (fun N => pngBandGrid a (ε N) j (k₂ N).val) atTop (𝓝 y) →
      Tendsto (fun N => K N (i,k₁ N) (j,k₂ N)/ε N) atTop (𝓝 (Klim ((i,x),(j,y))))) (x y : ι × ℝ) :
    Tendsto (fun N => stepKernel (K N) (pngBandCell a (ε N)) (ε N) (x,y)) atTop
      (𝓝 (if a x.1 < x.2 ∧ a y.1 < y.2 then Klim (x,y) else 0)) := by
  have hD (N : ℕ) := pairwise_disjoint_pngBandCell (N := M N) a (hε N)
  have hOutside (N : ℕ) (z : ι × ℝ) (hz : ¬a z.1 < z.2) (p : ι × Fin (M N+1)) :
      z ∉ pngBandCell a (ε N) p := by
    intro h
    have hEq : z.1 = p.1 := Set.mem_singleton_iff.mp h.1
    rw [hEq] at hz
    exact hz ((le_add_of_nonneg_right (show 0 ≤ (p.2.val : ℝ)*ε N from mul_nonneg (Nat.cast_nonneg _) (hε N).le)).trans_lt h.2.1)
  by_cases hx : a x.1 < x.2
  · by_cases hy : a y.1 < y.2
    · rw [if_pos ⟨hx,hy⟩]
      obtain ⟨k,hk⟩ := exists_eventually_in_pngBandCell a ε hε hCap hx
      obtain ⟨l,hl⟩ := exists_eventually_in_pngBandCell a ε hε hCap hy
      have h := hPoint x.1 y.1 x.2 y.2 k l
        (tendsTo_pngBandGrid a ε hε he hk) (tendsTo_pngBandGrid a ε hε he hl)
      apply h.congr'
      filter_upwards [hk,hl] with N hNk hNl
      exact (stepKernel_eq_on_cells (K N) (hD N) (ε N) hNk hNl).symm
    · rw [if_neg (fun h => hy h.2)]
      exact tendsto_const_nhds.congr fun N =>
        (stepKernel_eq_zero_of_outside_right (K N) _ _ (hOutside N y hy)).symm
  · rw [if_neg (fun h => hx h.1)]
    exact tendsto_const_nhds.congr fun N =>
      (stepKernel_eq_zero_of_outside_left (K N) _ _ (hOutside N x hx)).symm

set_option maxHeartbeats 1200000 in
theorem fredholmSeries_pngBandStep_eq_det {ι : Type*} [Fintype ι] [LinearOrder ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {N : ℕ}
    (K : Matrix (ι × Fin (N+1)) (ι × Fin (N+1)) ℝ) (a : ι → ℝ) {ε L : ℝ}
    (hε : 0 < ε) (hL : ∀ i, L ≤ a i) :
    fredholmSeries (Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L)))
      (stepKernel K (pngBandCell a ε) ε) = (1-K).det := by
  let ord : LinearOrder (ι × Fin (N+1)) := LinearOrder.lift'
    (toLex : ι × Fin (N+1) → Lex (ι × Fin (N+1))) toLex.injective
  let μ : Measure (ι × ℝ) := Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L))
  letI hμ : SigmaFinite μ := by unfold μ; infer_instance
  let cell : ι × Fin (N+1) → Set (ι × ℝ) := pngBandCell a ε
  have hc (i : ι × Fin (N+1)) : MeasurableSet (cell i) := measurable_pngBandCell a ε i
  have hd : Pairwise fun i j => Disjoint (cell i) (cell j) := pairwise_disjoint_pngBandCell a hε
  have hm (i : ι × Fin (N+1)) : μ (cell i) = ENNReal.ofReal ε := pngBandCell_mass a hε hL i
  have key := @fredholmSeries_stepKernel (ι × ℝ) (ι × Fin (N+1)) inferInstance ord inferInstance μ hμ K cell
    hc hd ε hε hm
  have hDec : @LinearOrder.toDecidableEq (ι × Fin (N+1)) ord = instDecidableEqProd :=
    Subsingleton.elim _ _
  rw [hDec] at key
  exact key


set_option maxHeartbeats 2000000 in
/-- The finite band determinant converges to the Fredholm series of
the limiting upper-threshold kernel. Matrix entries are unscaled, while
the pointwise and envelope hypotheses concern entries divided by the mesh. -/
theorem tendsto_pngBandFredholm {ι : Type*} {M : ℕ → ℕ} [Fintype ι] [LinearOrder ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (K : ∀ N, Matrix (ι × Fin (M N+1)) (ι × Fin (M N+1)) ℝ)
    (Klim : (ι × ℝ) × (ι × ℝ) → ℝ)
    (a : ι → ℝ) (L : ℝ) (hL : ∀ i, L ≤ a i)
    (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) (he : Tendsto ε atTop (𝓝 0))
    (hCap : Tendsto (fun N : ℕ => ((M N : ℝ)+1)*ε N) atTop atTop)
    (hPoint : ∀ i j x y (k₁ k₂ : ∀ N, Fin (M N+1)),
      Tendsto (fun N => pngBandGrid a (ε N) i (k₁ N).val) atTop (𝓝 x) →
      Tendsto (fun N => pngBandGrid a (ε N) j (k₂ N).val) atTop (𝓝 y) →
      Tendsto (fun N => K N (i,k₁ N) (j,k₂ N)/ε N) atTop (𝓝 (Klim ((i,x),(j,y)))))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hB : ∀ᶠ N in atTop, ∀ i j : ι × Fin (M N+1),
      |K N i j/ε N| ≤ C * Real.exp (-δ*pngBandGrid a (ε N) i.1 i.2.val) *
        Real.exp (-δ*pngBandGrid a (ε N) j.1 j.2.val)) :
    Tendsto (fun N => (1 - K N).det) atTop
      (𝓝 (fredholmSeries (Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L)))
        (fun z => if a z.1.1 < z.1.2 ∧ a z.2.1 < z.2.2 then Klim z else 0))) := by
  classical
  let μ : Measure (ι × ℝ) := Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L))
  let K' (N : ℕ) := stepKernel (K N) (pngBandCell a (ε N)) (ε N)
  let v (z : ι × ℝ) := Real.exp (-δ*z.2)
  have hVp (z : ι × ℝ) : 0 < v z := Real.exp_pos _
  have hVM : Measurable v := by unfold v; fun_prop
  have hVI : Integrable (fun z => v z^2) μ := by
    have hE (x : ℝ) : Real.exp (-δ*x)^2 = Real.exp (-(2*δ)*x) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hR : Integrable (fun x : ℝ => Real.exp (-δ*x)^2) ((volume : Measure ℝ).restrict (Ioi L)) := by
      simp_rw [hE]
      exact integrableOn_exp_mul_Ioi (by linarith) L
    simpa only [v, one_mul] using
      (integrable_const (μ := (Measure.count : Measure ι)) (1 : ℝ)).mul_prod hR
  have hM (N : ℕ) : Measurable (K' N) := measurable_stepKernel _ _ _ (measurable_pngBandCell _ _)
  have hD (N : ℕ) := pairwise_disjoint_pngBandCell (N := M N) a (hε N)
  have hEnvelope : ∀ᶠ N in atTop, ∀ x y : ι × ℝ, |K' N (x,y)| ≤ C*v x*v y :=
    hB.mono fun N hN x y => pngBandStep_exp_bound (K N) a (hε N) hC hδ hN x y
  have hLimit (x y : ι × ℝ) : Tendsto (fun N => K' N (x,y)) atTop
      (𝓝 (if a x.1 < x.2 ∧ a y.1 < y.2 then Klim (x,y) else 0)) :=
    tendsto_pngBandStep K Klim a ε hε he hCap hPoint x y
  let Kr (z : (ι × ℝ) × (ι × ℝ)) := if a z.1.1 < z.1.2 ∧ a z.2.1 < z.2.2 then Klim z else 0
  have h := fredholmSeries_tendsto_of_eventually_product_bound μ K' Kr hM v hVM hVp hVI hC hEnvelope hLimit
  exact h.congr fun N => fredholmSeries_pngBandStep_eq_det (K N) a (hε N) hL

end

end SixVertexJams.GeometricLPP
