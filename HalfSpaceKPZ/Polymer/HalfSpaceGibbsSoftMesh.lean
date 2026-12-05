module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The staggered interaction and its continuum integral -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Subtract the log-gamma parity offset from odd sites and apply the
same deterministic bulk centering to every site. -/
@[expose] noncomputable def centeredZigzagLogLineValue (T : ℕ) (θ c : ℝ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (d k : ℕ) : ℝ :=
  triangularLogLineValue T x d k+c-(if d%2 = 0 then 0 else log θ)

/-- The alternating free energy couples each odd top height to its two
neighboring even lower heights. This quadrature uses their two equal
weights at each spatial cell. -/
@[expose] noncomputable def staggeredInteractionSum (H : ℝ × ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (p (j+1)-p j)*
    ((H (p j,(p j+p (j+1))/2)+H (p (j+1),(p j+p (j+1))/2))/2)

/-- Uniform convergence of the interaction on a fixed spatial window
and a vanishing partition mesh imply convergence of the staggered sum. -/
theorem tendsto_staggeredInteractionSum {ι : Type*} {l : Filter ι}
    {a b : ℝ} (hab : a ≤ b) {H : ℝ × ℝ → ℝ} {K : ι → ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (Icc a b ×ˢ Icc a b)) (hK : TendstoUniformlyOn K H l (Icc a b ×ˢ Icc a b))
    (p : ι → ℕ → ℝ) (n : ι → ℕ) (hp : ∀ i, Monotone (p i))
    (ha : ∀ i, p i 0 = a) (hb : ∀ i, p i (n i) = b)
    (hMesh : ∀ ε > 0, ∀ᶠ i in l, ∀ j < n i, p i (j+1)-p i j < ε) :
    Tendsto (fun i ↦ staggeredInteractionSum (K i) (p i) (n i)) l (𝓝 (∫ x in a..b, H (x,x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let c := ε/(b-a+1)
  have hc : 0 < c := div_pos hε (by linarith)
  obtain ⟨δ,hδ,hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH) (c/2) (half_pos hc)
  filter_upwards [hMesh δ hδ,Metric.tendstoUniformlyOn_iff.mp hK (c/2) (half_pos hc)] with i hiMesh hiK
  let s := p i
  let m := n i
  let D (x : ℝ) := H (x,x)
  let v (j : ℕ) := (K i (s j,(s j+s (j+1))/2)+K i (s (j+1),(s j+s (j+1))/2))/2
  have hLoc (j : ℕ) (hj : j ≤ m) : s j ∈ Icc a b := by
    exact ⟨(ha i) ▸ hp i (Nat.zero_le j),(hb i) ▸ hp i hj⟩
  have hD : ContinuousOn D (Icc a b) :=
    hH.comp (continuous_id.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hx,hx⟩
  have hInt (j : ℕ) (hj : j < m) : IntervalIntegrable D volume (s j) (s (j+1)) := by
    have hOrd : s j ≤ s (j+1) := hp i (Nat.le_succ _)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hOrd]
    exact hD.mono (Icc_subset_Icc (hLoc j hj.le).1 (hLoc (j+1) hj).2)
  have hPoint (j : ℕ) (hj : j < m) (x : ℝ) (hx : x ∈ Icc (s j) (s (j+1))) :
      ‖v j-D x‖ ≤ c := by
    let mid := (s j+s (j+1))/2
    have hLeft := hLoc j hj.le
    have hRight := hLoc (j+1) hj
    have hx' : x ∈ Icc a b := ⟨hLeft.1.trans hx.1,hx.2.trans hRight.2⟩
    have hmid : mid ∈ Icc (s j) (s (j+1)) := by
      constructor <;> dsimp [mid] <;> linarith [hx.1,hx.2]
    have hmid' : mid ∈ Icc a b := ⟨hLeft.1.trans hmid.1,hmid.2.trans hRight.2⟩
    have hNear (q : ℝ) (hq : q ∈ Icc (s j) (s (j+1))) : dist q x < δ := by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [hq.1,hx.2,hiMesh j hj],by linarith [hq.2,hx.1,hiMesh j hj]⟩
    have hBound (q : ℝ) (hq : q ∈ Icc (s j) (s (j+1))) : |K i (q,mid)-D x| < c := by
      have hPair : (q,mid) ∈ Icc a b ×ˢ Icc a b := ⟨⟨hLeft.1.trans hq.1,hq.2.trans hRight.2⟩,hmid'⟩
      have hDist : dist (q,mid) (x,x) < δ := by
        change max (dist q x) (dist mid x) < δ
        exact max_lt (hNear q hq) (hNear mid hmid)
      have hF : dist (K i (q,mid)) (H (q,mid)) < c/2 := by
        rw [dist_comm]
        exact hiK _ hPair
      have hG := hUniform _ hPair _ ⟨hx',hx'⟩ hDist
      have h := (dist_triangle (K i (q,mid)) (H (q,mid)) (H (x,x))).trans_lt (add_lt_add hF hG)
      rw [Real.dist_eq] at h
      change |K i (q,mid)-D x| < c/2+c/2 at h
      linarith
    have hL := abs_lt.mp (hBound (s j) ⟨le_rfl,(hp i) (Nat.le_succ _)⟩)
    have hR := abs_lt.mp (hBound (s (j+1)) ⟨(hp i) (Nat.le_succ _),le_rfl⟩)
    rw [Real.norm_eq_abs,abs_le]
    unfold v
    change -c ≤ (K i (s j,mid)+K i (s (j+1),mid))/2-D x ∧
      (K i (s j,mid)+K i (s (j+1),mid))/2-D x ≤ c
    exact ⟨by linarith [hL.1,hR.1],by linarith [hL.2,hR.2]⟩
  have hCell (j : ℕ) (hj : j < m) :
      ‖(s (j+1)-s j)*v j-(∫ x in s j..s (j+1), D x)‖ ≤ c*(s (j+1)-s j) := by
    have hOrd : s j ≤ s (j+1) := hp i (Nat.le_succ _)
    have hRepr := intervalIntegral.integral_sub (intervalIntegrable_const (c := v j)) (hInt j hj)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hRepr
    rw [← hRepr,← abs_of_nonneg (sub_nonneg.mpr hOrd)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
      hPoint j hj x (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hOrd] using hx))
  have hTel := Finset.sum_range_sub (f := s) m
  have hSum := intervalIntegral.sum_integral_adjacent_intervals hInt
  rw [show s 0 = a from ha i,show s m = b from hb i] at hTel hSum
  change dist (∑ j ∈ Finset.range m, (s (j+1)-s j)*v j) (∫ x in a..b, D x) < ε
  rw [dist_eq_norm,← hSum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ‖(s (j+1)-s j)*v j-(∫ x in s j..s (j+1), D x)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m, c*(s (j+1)-s j) :=
      Finset.sum_le_sum fun j hj ↦ hCell j (Finset.mem_range.mp hj)
    _ = c*(b-a) := by rw [← Finset.mul_sum,hTel]
    _ < ε := by
      have hε' : c*(b-a+1) = ε := div_mul_cancel₀ _ (by linarith)
      linarith

end HalfSpaceKPZ.Polymer
