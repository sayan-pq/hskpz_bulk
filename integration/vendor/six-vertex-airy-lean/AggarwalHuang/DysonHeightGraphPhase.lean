import AggarwalHuang.DysonHeightGraphInterval

/-!
# Monotonicity of the deformed phase on the height graph
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

private theorem dysonDistanceSq_along_pos {n : ℕ} {x : Fin n → ℝ} {a b : ℝ}
    (hx : ∀ i, x i ∈ Ioo a b) {v : ℝ → ℝ}
    (hPos : ∀ s ∈ Ioo a b, 0 < v s) (s : ℝ) (i : Fin n) :
    0 < dysonDistanceSq (s-x i) (v s) := by
  by_cases he : s = x i
  · rw [he]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hPos _ (hx i)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)

theorem dysonGraphEdge_zero_eq {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (hb : ∀ i, b ≠ x i) :
    dysonGraphEdge t x b 0 = b+t*finiteDysonReciprocalMoment x b 1 := by
  unfold dysonGraphEdge dysonHeightFirst finiteDysonReciprocalMoment dysonDistanceSq
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,pow_two,pow_one]
  field_simp [sub_ne_zero.mpr (hb i)]

theorem strictMonoOn_dysonGraphEdge_along {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {a b t : ℝ} (ht : 0 < t) (hx : ∀ i, x i ∈ Ioo a b)
    {v : ℝ → ℝ} (hv : Continuous v)
    (hMass : ∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹) :
    StrictMonoOn (fun s => dysonGraphEdge t x s (v s)) (Icc a b) := by
  have hD (i : Fin n) : Continuous (fun s => dysonDistanceSq (s-x i) (v s)) :=
    ((continuous_id.sub continuous_const).pow 2).add (hv.pow 2)
  have hFirst : ContinuousOn (fun s => dysonHeightFirst x s (v s)) (Icc a b) := by
    unfold dysonHeightFirst
    apply continuousOn_finsetSum
    intro i _
    exact (continuousOn_id.sub continuousOn_const).div (hD i).continuousOn
      fun s _ => (dysonDistanceSq_along_pos hx (fun r hr => (hMass r hr).1) s i).ne'
  have hCont : ContinuousOn (fun s => dysonGraphEdge t x s (v s)) (Icc a b) :=
    continuousOn_id.add (continuousOn_const.mul hFirst)
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hCont
  rw [interior_Icc]
  intro s hs
  have hEvent : ∀ᶠ r in 𝓝 s, r ∈ Ioo a b := Ioo_mem_nhds hs.1 hs.2
  have hNear := hEvent.mono hMass
  have hV := hasDerivAt_dysonHeightGraph_of_mass_constant x t hNear
  rw [(hasDerivAt_dysonGraphEdge_of_mass_constant ht hV (hMass s hs).1
    (hNear.mono fun _ hr => hr.2)).deriv]
  exact mul_pos (mul_pos (by norm_num) ht)
    (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (hMass s hs).1)
      (dysonHeightMassSq_pos x s (hMass s hs).1))
      (div_nonneg (sq_nonneg _) (dysonHeightMassSq_pos x s (hMass s hs).1).le))

theorem strictAntiOn_dysonHeightPhase_along {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {a b t : ℝ} (ht : 0 < t) (hx : ∀ i, x i ∈ Ioo a b)
    {v : ℝ → ℝ} (hv : Continuous v) (hvb : v b = 0)
    (hMass : ∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹) :
    StrictAntiOn (fun s => dysonHeightPhase t (dysonGraphEdge t x b 0) x s (v s)) (Icc a b) := by
  let E := dysonGraphEdge t x b 0
  have hD (i : Fin n) : Continuous (fun s => dysonDistanceSq (s-x i) (v s)) :=
    ((continuous_id.sub continuous_const).pow 2).add (hv.pow 2)
  have hSum : ContinuousOn (fun s => ∑ i, Real.log (dysonDistanceSq (s-x i) (v s))) (Icc a b) := by
    apply continuousOn_finsetSum
    intro i _
    exact (hD i).continuousOn.log fun s _ =>
      (dysonDistanceSq_along_pos hx (fun r hr => (hMass r hr).1) s i).ne'
  have hQ : Continuous (fun s => ((s-E)^2-(v s)^2)/(2*t)) := by fun_prop
  have hCont : ContinuousOn (fun s => dysonHeightPhase t E x s (v s)) (Icc a b) :=
    hQ.continuousOn.add (hSum.div_const 2)
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) hCont
  rw [interior_Icc]
  intro s hs
  have hEvent : ∀ᶠ r in 𝓝 s, r ∈ Ioo a b := Ioo_mem_nhds hs.1 hs.2
  have hNear := hEvent.mono hMass
  have hV := hasDerivAt_dysonHeightGraph_of_mass_constant x t hNear
  have hS := hMass s hs
  rw [(hasDerivAt_dysonHeightPhase_of_mass (E := E) ht hV hS.1 hS.2).deriv]
  apply div_neg_of_neg_of_pos _ ht
  have h := strictMonoOn_dysonGraphEdge_along x ht hx hv hMass
    (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr (hs.1.trans hs.2).le) hs.2
  change dysonGraphEdge t x s (v s) < dysonGraphEdge t x b (v b) at h
  rw [hvb] at h
  exact sub_neg.mpr h

theorem hasDerivAt_dysonHeightPhase_height {n : ℕ} {x : Fin n → ℝ}
    {t E s h : ℝ} (hs : ∀ i, s ≠ x i) (ht : 0 < t) :
    HasDerivAt (dysonHeightPhase t E x s) (h*(dysonHeightMass x s h-t⁻¹)) h := by
  have hQ := ((hasDerivAt_const h ((s-E)^2)).sub ((hasDerivAt_id h).pow 2)).div_const (2*t)
  have hD (i : Fin n) : 0 < dysonDistanceSq (s-x i) h :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (hs i))) (sq_nonneg _)
  have hLog (i : Fin n) :
      HasDerivAt (fun h => Real.log (dysonDistanceSq (s-x i) h))
        (2*h/(dysonDistanceSq (s-x i) h)) h := by
    have hL := (hasDerivAt_const h ((s-x i)^2)).add ((hasDerivAt_id h).pow 2)
    convert hL.log (hD i).ne' using 1
    · rfl
    · simp only [dysonDistanceSq, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        mul_one, zero_add, Pi.add_apply, Pi.pow_apply]
  have hDsum := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hLog i)
  have hRe := hQ.add (hDsum.div_const 2)
  have hSum : (∑ i : Fin n, 2*h/dysonDistanceSq (s-x i) h) = 2*h*dysonHeightMass x s h := by
    unfold dysonHeightMass
    simp only [Finset.mul_sum,div_eq_mul_inv]
  rw [hSum] at hRe
  norm_num only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub] at hRe
  convert hRe using 1
  · rfl
  · field_simp [ht.ne']
    ring

theorem monotoneOn_dysonHeightPhase_below_graph {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} {t E s h : ℝ} (hs : ∀ i, s ≠ x i) (ht : 0 < t)
    (hh : 0 < h) (hMass : dysonHeightMass x s h = t⁻¹) :
    MonotoneOn (dysonHeightPhase t E x s) (Icc 0 h) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
    (f' := fun q => q*(dysonHeightMass x s q-t⁻¹))
  · exact (continuous_iff_continuousAt.mpr fun q =>
      (hasDerivAt_dysonHeightPhase_height (E := E) (h := q) hs ht).continuousAt).continuousOn
  · exact fun q _ => (hasDerivAt_dysonHeightPhase_height hs ht).hasDerivWithinAt
  · rw [interior_Icc]
    intro q hq
    have h := (strictAntiOn_dysonHeightMass_height x s).antitoneOn hq.1 hh hq.2.le
    rw [hMass] at h
    exact mul_nonneg hq.1.le (sub_nonneg.mpr h)

end

end AggarwalHuang
