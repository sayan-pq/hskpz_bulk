import AggarwalHuang.DysonComplexSaddlePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The phase primitive of the height-graph density
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Topology Interval

noncomputable section

private theorem eq_right_of_hasDerivAt_zero_on_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hC : ContinuousOn f (Icc a b)) (hD : ∀ u ∈ Ioo a b, HasDerivAt f 0 u)
    {u : ℝ} (hu : u ∈ Icc a b) : f u=f b := by
  have hL : a ≤ b := hu.1.trans hu.2
  have hDeriv (u : ℝ) (hu : u ∈ interior (Icc a b)) : HasDerivWithinAt f 0 (interior (Icc a b)) u :=
    (hD u (by simpa only [interior_Icc] using hu)).hasDerivWithinAt
  have hMon : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hC hDeriv (fun _ _ => le_rfl)
  have hAnti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hC hDeriv (fun _ _ => le_rfl)
  exact le_antisymm (@hMon u hu b ⟨hL,le_rfl⟩ hu.2) (@hAnti u hu b ⟨hL,le_rfl⟩ hu.2)

/-- At a complex saddle, the imaginary part of the phase is the mass
above its observation coordinate, multiplied by `π/t`. -/
theorem im_finiteDysonPhase_eq_heightGraph_upper_mass {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} {a l b t : ℝ} (ht : 0 < t) (ha : a < l) (hlb : l < b)
    (hx : ∀ i, x i < b) {v f : ℝ → ℝ} (hv : Continuous v) (hvb : v b=0)
    (hGraph : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u)=t⁻¹)
    (hf : Continuous f)
    (hF : ∀ u ∈ Icc l b, f (dysonGraphEdge t x u (v u))=v u/Real.pi)
    {u : ℝ} (hu : u ∈ Icc l b) :
    let y (s : ℝ) := dysonGraphEdge t x s (v s)
    (finiteDysonPhase t (y u) x ((u:ℂ)+(v u:ℂ)*I)).im =
      (Real.pi/t)*(∫ z in y u..y b, f z) := by
  intro y
  let J := Icc l b
  let Z (s : ℝ) := (s:ℂ)+(v s:ℂ)*I
  let H (s : ℝ) := (finiteDysonPhase t (y s) x (Z s)).im
  let F (p : ℝ) := ∫ z in p..y b, f z
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hSlit (u : ℝ) (hu : u ∈ J) (i : Fin n) : Z u-(x i:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases hu.2.eq_or_lt with h | h
    · left
      have hs : 0 < b-x i := sub_pos.mpr (hx i)
      simpa [h,Z,Complex.add_re,Complex.mul_re,Complex.sub_re] using hs
    · right
      obtain ⟨hP,-⟩ := hGraph u ⟨ha.trans_le hu.1,h⟩
      simpa [Z,Complex.add_im,Complex.mul_im,Complex.sub_im] using hP.ne'
  have hDen (u : ℝ) (hu : u ∈ J) (i : Fin n) : dysonDistanceSq (u-x i) (v u) ≠ 0 := by
    have hR : Complex.normSq (Z u-(x i:ℂ))=dysonDistanceSq (u-x i) (v u) := by
      simp [Z,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.sub_re,Complex.sub_im,dysonDistanceSq,pow_two]
    exact hR ▸ (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (hSlit u hu i))).ne'
  have hY : ContinuousOn y J := by
    unfold y dysonGraphEdge dysonHeightFirst
    apply continuousOn_id.add
    apply continuousOn_const.mul
    refine continuousOn_finsetSum Finset.univ
      (f := fun i u => (u - x i) / dysonDistanceSq (u - x i) (v u)) (fun i _ =>
        (continuousOn_id.sub continuousOn_const).div ?_ (fun u hu => hDen u hu i))
    exact ((continuousOn_id.sub continuousOn_const).pow 2).add (hv.continuousOn.pow 2)
  have hH : ContinuousOn H J := by
    unfold H finiteDysonPhase
    apply Complex.continuous_im.comp_continuousOn
    have hGauss : ContinuousOn (fun u => (Z u-(y u:ℂ))^2/((2*t:ℝ):ℂ)) J := by
      exact ((hZ.continuousOn.sub (Complex.continuous_ofReal.comp_continuousOn hY)).pow 2).div_const _
    refine hGauss.add (continuousOn_finsetSum _ fun i _ => ?_)
    exact (hZ.continuousOn.sub continuousOn_const).clog (fun u hu => hSlit u hu i)
  have hFD (p : ℝ) : HasDerivAt F (-f p) p :=
    intervalIntegral.integral_hasDerivAt_left
      (hf.intervalIntegrable (μ := volume) p (y b))
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  let G (u : ℝ) := H u-(Real.pi/t)*F (y u)
  have hC : ContinuousOn G J := hH.sub (continuousOn_const.mul
    ((continuous_iff_continuousAt.mpr (fun p => (hFD p).continuousAt)).comp_continuousOn hY))
  have hG (p : ℝ) (hp : p ∈ Ioo l b) : HasDerivAt G 0 p := by
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ Ioo a b := Ioo_mem_nhds (ha.trans hp.1) hp.2
    have hA := hNear.mono hGraph
    have hV := hasDerivAt_dysonHeightGraph_of_mass_constant x t hA
    obtain ⟨hP,hM⟩ := hGraph p ⟨ha.trans hp.1,hp.2⟩
    let y' := 2*t*((v p)^2*dysonHeightMassSq x p (v p)+
      (dysonHeightFirstSq x p (v p))^2/dysonHeightMassSq x p (v p))
    have hDerivY : HasDerivAt y y' p :=
      hasDerivAt_dysonGraphEdge_of_mass_constant ht hV hP (hA.mono fun _ h => h.2)
    have hDerivH : HasDerivAt H (-(v p*y')/t) p :=
      hasDerivAt_im_finiteDysonPhase_along_heightGraph ht hV hDerivY hP rfl hM
    have hDerivF := ((hFD (y p)).comp p hDerivY).const_mul (Real.pi/t)
    have hK := hDerivH.sub hDerivF
    change HasDerivAt G (-(v p*y')/t-(Real.pi/t)*(-f (y p)*y')) p at hK
    rw [show f (y p)=v p/Real.pi from hF p (Ioo_subset_Icc_self hp)] at hK
    convert hK using 1
    field_simp [ht.ne',Real.pi_ne_zero]
    ring
  have hEq : G u=G b := eq_right_of_hasDerivAt_zero_on_Ioo hC hG hu
  have hHB : H b=0 := by
    unfold H
    have hZB : Z b=(b:ℂ) := by simp [Z,hvb]
    rw [hZB]
    unfold finiteDysonPhase
    rw [show (((b:ℂ)-(y b:ℂ))^2/((2*t:ℝ):ℂ))=(((b-y b)^2/(2*t):ℝ):ℂ) by push_cast; rfl]
    have hLog (i : Fin n) : Complex.log ((b:ℂ)-(x i:ℂ)) = (Real.log (b-x i):ℂ) := by
      rw [← Complex.ofReal_sub,← Complex.ofReal_log (sub_nonneg.mpr (hx i).le)]
    simp_rw [hLog,← Complex.ofReal_sum,← Complex.ofReal_add,Complex.ofReal_im]
  change H u=(Real.pi/t)*F (y u)
  have hB : G b=0 := by simp only [G,hHB,F,intervalIntegral.integral_same,mul_zero,sub_zero]
  rw [hB] at hEq
  exact sub_eq_zero.mp hEq

end
end AggarwalHuang
