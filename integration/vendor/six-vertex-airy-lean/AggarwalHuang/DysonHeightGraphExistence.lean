import AggarwalHuang.DysonPhaseHeightGraph
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Existence and continuity of the positive Dyson height graph
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem strictAntiOn_dysonHeightMass_height {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (s : ℝ) :
    StrictAntiOn (dysonHeightMass x s) (Ioi 0) := by
  intro a ha b hb hab
  unfold dysonHeightMass
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  apply inv_strictAnti₀
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ha)
  · unfold dysonDistanceSq
    exact add_lt_add_right (pow_lt_pow_left₀ hab (show 0 ≤ a from ha.le) (by decide)) _

theorem continuousOn_dysonHeightMass_height {n : ℕ} (x : Fin n → ℝ) (s : ℝ) :
    ContinuousOn (dysonHeightMass x s) (Ioi 0) := by
  unfold dysonHeightMass dysonDistanceSq
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_const.add (continuous_id.pow 2).continuousOn).inv₀ fun q hq =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq)).ne'

theorem continuous_dysonHeightMass_position {n : ℕ} (x : Fin n → ℝ) (h : ℝ)
    (hh : 0 < h) : Continuous (fun s => dysonHeightMass x s h) := by
  unfold dysonHeightMass dysonDistanceSq
  apply continuous_finsetSum
  intro i _
  exact ((((continuous_id.sub continuous_const).pow 2).add continuous_const).inv₀ fun s =>
    (add_pos_of_nonneg_of_pos (sq_nonneg (s-x i)) (sq_pos_of_pos hh)).ne')

theorem existsUnique_dysonHeightMass_eq {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ)
    (s : ℝ) {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 < r)
    (hR : t⁻¹ ≤ dysonHeightMass x s r) :
    ∃! v : ℝ, 0 < v ∧ dysonHeightMass x s v = t⁻¹ := by
  let b := r+((n:ℝ)*t+1)
  have hnt : 0 ≤ (n:ℝ)*t := by positivity
  have hrb : r ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := hr.trans_le hrb
  have hHi : dysonHeightMass x s b ≤ t⁻¹ := by
    have hB : (n:ℝ)*t ≤ b^2 := by
      have hBound : 1+(n:ℝ)*t ≤ b := by dsimp [b]; linarith
      have hS := pow_le_pow_left₀ (by linarith : 0 ≤ 1+(n:ℝ)*t) hBound 2
      nlinarith only [hS,sq_nonneg ((n:ℝ)*t),hnt]
    calc
      dysonHeightMass x s b ≤ ∑ _i : Fin n, (b^2)⁻¹ := by
        unfold dysonHeightMass dysonDistanceSq
        exact Finset.sum_le_sum fun i _ => inv_anti₀ (sq_pos_of_pos hb)
          (le_add_of_nonneg_left (sq_nonneg (s-x i)))
      _ = (n:ℝ)/(b^2) := by simp [div_eq_mul_inv,nsmul_eq_mul]
      _ ≤ t⁻¹ := by
        rw [← one_div,div_le_div_iff₀ (sq_pos_of_pos hb) ht,one_mul]
        exact hB
  obtain ⟨v,hv,hvMass⟩ := intermediate_value_Icc' hrb
    ((continuousOn_dysonHeightMass_height x s).mono fun _ hu => hr.trans_le hu.1)
    ⟨hHi,hR⟩
  refine ⟨v,⟨hr.trans_le hv.1,hvMass⟩,?_⟩
  intro w hw
  exact (strictAntiOn_dysonHeightMass_height x s).injOn hw.1 (hr.trans_le hv.1)
    (hw.2.trans hvMass.symm)

theorem continuousAt_dysonHeightGraph_of_mass_constant {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (t : ℝ) {s : ℝ} {v : ℝ → ℝ}
    (hMass : ∀ᶠ r in 𝓝 s, 0 < v r ∧ dysonHeightMass x r (v r) = t⁻¹) :
    ContinuousAt v s := by
  have hs : 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹ :=
    mem_of_mem_nhds (s := {r | 0 < v r ∧ dysonHeightMass x r (v r) = t⁻¹}) hMass
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let d := min (ε/2) (v s/2)
  have hd : 0 < d := lt_min (half_pos hε) (half_pos hs.1)
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hL : 0 < v s-d := by linarith [min_le_right (ε/2) (v s/2),hs.1]
  have hU : 0 < v s+d := add_pos hs.1 hd
  have hAnti := strictAntiOn_dysonHeightMass_height x s
  have h₁ : t⁻¹ < dysonHeightMass x s (v s-d) := by
    rw [← hs.2]
    exact hAnti hL hs.1 (sub_lt_self _ hd)
  have h₂ : dysonHeightMass x s (v s+d) < t⁻¹ := by
    rw [← hs.2]
    exact hAnti hs.1 hU (lt_add_of_pos_right _ hd)
  have h₁' := (continuous_dysonHeightMass_position x _ hL).continuousAt.tendsto.eventually
    (Ioi_mem_nhds h₁)
  have h₂' := (continuous_dysonHeightMass_position x _ hU).continuousAt.tendsto.eventually
    (Iio_mem_nhds h₂)
  filter_upwards [hMass,h₁',h₂'] with r hr hLo hUp
  have hA := (strictAntiOn_dysonHeightMass_height x r).antitoneOn
  have hLow : v s-d < v r := by
    by_contra! hh
    have h := hA hr.1 hL hh
    rw [hr.2] at h
    exact hLo.not_ge h
  have hHigh : v r < v s+d := by
    by_contra! hh
    have h := hA hU hr.1 hh
    rw [hr.2] at h
    exact hUp.not_ge h
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

theorem hasDerivAt_dysonHeightGraph_of_mass_constant {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (t : ℝ) {s : ℝ} {v : ℝ → ℝ}
    (hMass : ∀ᶠ r in 𝓝 s, 0 < v r ∧ dysonHeightMass x r (v r) = t⁻¹) :
    HasDerivAt v (-dysonHeightFirstSq x s (v s)/(v s*dysonHeightMassSq x s (v s))) s := by
  have hs : 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹ :=
    mem_of_mem_nhds (s := {r | 0 < v r ∧ dysonHeightMass x r (v r) = t⁻¹}) hMass
  have hv := continuousAt_dysonHeightGraph_of_mass_constant x t hMass
  let D (r : ℝ) (i : Fin n) := dysonDistanceSq (r-x i) (v r)
  let P (r : ℝ) := ∑ i : Fin n, (r+s-2*x i)/(D r i*D s i)
  let Q (r : ℝ) := ∑ i : Fin n, (v r+v s)/(D r i*D s i)
  have hPos (r : ℝ) (hr : 0 < v r) (i : Fin n) : 0 < D r i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr)
  have hQpos (r : ℝ) (hr : 0 < v r) : 0 < Q r :=
    Finset.sum_pos (fun i _ => div_pos (add_pos hr hs.1)
      (mul_pos (hPos r hr i) (hPos s hs.1 i))) Finset.univ_nonempty
  have hD (i : Fin n) : ContinuousAt (fun r => D r i) s :=
    ((continuousAt_id.sub continuousAt_const).pow 2).add (hv.pow 2)
  have hP : ContinuousAt P s := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuousAt_id.add continuousAt_const).sub continuousAt_const).div
      ((hD i).mul_const _) (mul_pos (hPos s hs.1 i) (hPos s hs.1 i)).ne'
  have hQ : ContinuousAt Q s := by
    apply tendsto_finsetSum
    intro i _
    exact (hv.add continuousAt_const).div ((hD i).mul_const _)
      (mul_pos (hPos s hs.1 i) (hPos s hs.1 i)).ne'
  have hPs : P s = 2*dysonHeightFirstSq x s (v s) := by
    unfold P dysonHeightFirstSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (s+s-2*x i)/(D s i*D s i) = 2*((s-x i)/(D s i)^2)
    rw [pow_two]
    ring
  have hQs : Q s = 2*v s*dysonHeightMassSq x s (v s) := by
    unfold Q dysonHeightMassSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (v s+v s)/(D s i*D s i) = 2*v s*((D s i)^2)⁻¹
    rw [pow_two]
    ring
  have hValue : -P s/Q s =
      -dysonHeightFirstSq x s (v s)/(v s*dysonHeightMassSq x s (v s)) := by
    rw [hPs,hQs]
    field_simp [hs.1.ne',(dysonHeightMassSq_pos _ _ hs.1).ne']
  rw [hasDerivAt_iff_tendsto_slope,← hValue]
  have hLimit := ((hP.neg.div hQ (hQpos s hs.1).ne').tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({s}ᶜ : Set ℝ)))
  refine hLimit.congr' ?_
  have hNear := hMass.filter_mono (nhdsWithin_le_nhds (s := ({s}ᶜ : Set ℝ)))
  have hNe : ∀ᶠ r in 𝓝[≠] s, r ≠ s := self_mem_nhdsWithin
  filter_upwards [hNear,hNe] with r hr hrne
  have hEq : (r-s)*P r+(v r-v s)*Q r =
      dysonHeightMass x s (v s)-dysonHeightMass x r (v r) := by
    unfold P Q dysonHeightMass
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (r-s)*((r+s-2*x i)/(D r i*D s i))+
      (v r-v s)*((v r+v s)/(D r i*D s i)) = (D s i)⁻¹-(D r i)⁻¹
    field_simp [(hPos r hr.1 i).ne',(hPos s hs.1 i).ne']
    dsimp only [D,dysonDistanceSq]
    ring
  rw [hs.2,hr.2,sub_self] at hEq
  rw [slope_def_field]
  change -P r/Q r = (v r-v s)/(r-s)
  field_simp [(sub_ne_zero.mpr hrne),(hQpos r hr.1).ne']
  linarith only [hEq]

end

end AggarwalHuang
