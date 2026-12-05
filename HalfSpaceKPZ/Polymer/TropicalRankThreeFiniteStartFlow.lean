module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeInactiveKernel
public import HalfSpaceKPZ.Polymer.TropicalRankThreePathStability
public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordSweep

/-! # The finite-start rank-three flow and word insertion at its cuts -/

noncomputable section
public section

open Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Shift to the increments of the driver after a cut. -/
@[expose] def tropicalRankThreeDriverShift (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (i : ℕ) : C(ℝ,ℝ) :=
  (g i).comp ⟨fun v ↦ s+v,continuous_const.add continuous_id⟩ - ContinuousMap.const ℝ (g i s)

private theorem finiteStartPair_cut {f g : ℕ → C(ℝ,ℝ)} {s t : ℝ} (hs : 0≤s) (ht : 0≤t)
    {b j : ℕ} (hb : b+1<3) (hj : j<3) (old : ℝ)
    (h : ∀ i<3, ∀ v≥0, g i v = f i (s+v)) :
    tropicalPitmanPairFromMaximum g b (max old (pitmanRunningMaximum (f (b+1)-f b) 0 s)) j t =
      tropicalPitmanPairFromMaximum f b old j (s+t) := by
  have he := pitmanRunningMaximum_cut_eq (f := f (b+1)-f b) (g := g (b+1)-g b) hs ht
    (fun v hv ↦ by rw [sub_apply,sub_apply,h _ hb v hv,h _ (by omega) v hv])
  simp only [tropicalPitmanPairFromMaximum,ContinuousMap.coe_mk,h j hj t ht,he,max_assoc]

private theorem tropicalRankThreeUpdate_recover (x : TropicalRankThreeState) (g : ℕ → C(ℝ,ℝ)) (s : ℝ) :
    let f₀ (j : ℕ) := g j + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)
    let m := tropicalRankThreeMaxima x
    let f₁ := tropicalPitmanPairFromMaximum f₀ 1 m.1
    let f₂ := tropicalPitmanPairFromMaximum f₁ 0 m.2.1
    let z := tropicalRankThreeUpdate x g s
    (∀ j<3, tropicalRankThreeInputHeight z j = f₀ j s) ∧
      tropicalRankThreeMaxima z =
        (max m.1 (pitmanRunningMaximum (f₀ 2-f₀ 1) 0 s),
          max m.2.1 (pitmanRunningMaximum (f₁ 1-f₁ 0) 0 s),
          max m.2.2 (pitmanRunningMaximum (f₂ 2-f₂ 1) 0 s)) := by
  intro f₀ m f₁ f₂ z
  let A := max m.1 (pitmanRunningMaximum (f₀ 2-f₀ 1) 0 s)
  let B := max m.2.1 (pitmanRunningMaximum (f₁ 1-f₁ 0) 0 s)
  let C := max m.2.2 (pitmanRunningMaximum (f₂ 2-f₂ 1) 0 s)
  have h₀ : z.upper 0 = f₀ 0 s+B := by
    change ((f₀ 0 s+0)+B)+0 = _
    ring
  have h₁ : z.upper 1 = f₀ 1 s+A-B+C := by
    change (f₀ 1 s+A)+ -B+C = _
    ring
  have h₂ : z.upper 2 = f₀ 2 s-A-C := by
    change ((f₀ 2 s+ -A)+0)+ -C = _
    ring
  have hU : z.middle 0 = f₀ 1 s+A := rfl
  have hV : z.middle 1 = f₀ 2 s-A := by change f₀ 2 s+ -A = _; ring
  have hW : z.bottom = f₀ 2 s := rfl
  refine ⟨?_,?_⟩
  · intro j hj
    interval_cases j
    · change z.upper 0+z.upper 1+z.upper 2-z.middle 0-z.middle 1 = _
      rw [h₀,h₁,h₂,hU,hV]
      ring
    · change z.middle 0+z.middle 1-z.bottom = _
      rw [hU,hV,hW]
      ring
    · exact hW
  · change tropicalRankThreeMaxima z = (A,B,C)
    unfold tropicalRankThreeMaxima
    rw [h₁,h₂,hU,hV,hW]
    congr 2 <;> ring

set_option maxHeartbeats 1200000 in
/-- The exact cocycle obtained by cutting any finite-start tropical path.
The new state recovers the current raw inputs and all three stored
regulators, without any condition on how the initial state was sampled. -/
theorem tropicalRankThreeUpdate_cut (x : TropicalRankThreeState) (g : ℕ → C(ℝ,ℝ)) {s t : ℝ}
    (hs : 0≤s) (ht : 0≤t) :
    tropicalRankThreeUpdate (tropicalRankThreeUpdate x g s) (tropicalRankThreeDriverShift g s) t =
      tropicalRankThreeUpdate x g (s+t) := by
  let z := tropicalRankThreeUpdate x g s
  let f₀ (j : ℕ) := g j + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)
  let m := tropicalRankThreeMaxima x
  let f₁ := tropicalPitmanPairFromMaximum f₀ 1 m.1
  let f₂ := tropicalPitmanPairFromMaximum f₁ 0 m.2.1
  let f₃ := tropicalPitmanPairFromMaximum f₂ 1 m.2.2
  let g₀ (j : ℕ) := tropicalRankThreeDriverShift g s j + ContinuousMap.const ℝ (tropicalRankThreeInputHeight z j)
  let n := tropicalRankThreeMaxima z
  let g₁ := tropicalPitmanPairFromMaximum g₀ 1 n.1
  let g₂ := tropicalPitmanPairFromMaximum g₁ 0 n.2.1
  let g₃ := tropicalPitmanPairFromMaximum g₂ 1 n.2.2
  obtain ⟨hInput,hMax⟩ := tropicalRankThreeUpdate_recover x g s
  have hA : n.1 = max m.1 (pitmanRunningMaximum (f₀ 2-f₀ 1) 0 s) := congrArg Prod.fst hMax
  have hB : n.2.1 = max m.2.1 (pitmanRunningMaximum (f₁ 1-f₁ 0) 0 s) :=
    congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hMax
  have hC : n.2.2 = max m.2.2 (pitmanRunningMaximum (f₂ 2-f₂ 1) 0 s) :=
    congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hMax
  have h₀ (j : ℕ) (hj : j<3) (v : ℝ) (_ : 0≤v) : g₀ j v = f₀ j (s+v) := by
    change g j (s+v)-g j s+tropicalRankThreeInputHeight z j =
      g j (s+v)+tropicalRankThreeInputHeight x j
    rw [hInput j hj]
    change _ + (g j s+tropicalRankThreeInputHeight x j) = _
    ring
  have h₁ (j : ℕ) (hj : j<3) (v : ℝ) (hv : 0≤v) : g₁ j v = f₁ j (s+v) := by
    change tropicalPitmanPairFromMaximum g₀ 1 n.1 j v = _
    rw [hA]
    exact finiteStartPair_cut hs hv (by decide) hj m.1 h₀
  have h₂ (j : ℕ) (hj : j<3) (v : ℝ) (hv : 0≤v) : g₂ j v = f₂ j (s+v) := by
    change tropicalPitmanPairFromMaximum g₁ 0 n.2.1 j v = _
    rw [hB]
    exact finiteStartPair_cut hs hv (by decide) hj m.2.1 h₁
  have h₃ (j : ℕ) (hj : j<3) (v : ℝ) (hv : 0≤v) : g₃ j v = f₃ j (s+v) := by
    change tropicalPitmanPairFromMaximum g₂ 1 n.2.2 j v = _
    rw [hC]
    exact finiteStartPair_cut hs hv (by decide) hj m.2.2 h₂
  change TropicalRankThreeState.mk ![g₃ 0 t,g₃ 1 t,g₃ 2 t] ![g₁ 1 t,g₁ 2 t] (g₀ 2 t) =
    TropicalRankThreeState.mk ![f₃ 0 (s+t),f₃ 1 (s+t),f₃ 2 (s+t)] ![f₁ 1 (s+t),f₁ 2 (s+t)] (f₀ 2 (s+t))
  rw [h₃ 0 (by decide) t ht,h₃ 1 (by decide) t ht,h₃ 2 (by decide) t ht,
    h₁ 1 (by decide) t ht,h₁ 2 (by decide) t ht,h₀ 2 (by decide) t ht]

private theorem tropicalRankThreeStateWithin_zero {x y : TropicalRankThreeState}
    (h : tropicalRankThreeStateWithin 0 x y) : x=y := by
  cases x with
  | mk xu xm xb =>
    cases y with
    | mk yu ym yb =>
      obtain ⟨hU,hM,hB⟩ := h
      change (∀ i, |xu i-yu i|≤0) at hU
      change (∀ i, |xm i-ym i|≤0) at hM
      change |xb-yb|≤0 at hB
      have hu : xu=yu := funext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hU i) (abs_nonneg _)))
      have hm : xm=ym := funext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hM i) (abs_nonneg _)))
      have hb : xb=yb := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hB (abs_nonneg _)))
      subst_vars
      rfl

/-- A legal integer initial array and zero initial driver give the same
array at time zero. -/
theorem tropicalRankThreeUpdate_zero_of_interlaces (x : RankThreeIntegralArray)
    (hx : x.Interlaces) (g : ℕ → C(ℝ,ℝ)) (h0 : ∀ j<3, g j 0=0) :
    tropicalRankThreeUpdate x.toTropicalState g 0 = x.toTropicalState := by
  let f : Fin 3 → C(ℝ≥0,ℝ) := fun _ ↦ 0
  let y := x.toTropicalState
  have hStart : Monotone (tropicalRankThreeInactiveStart y) := by
    rw [Fin.monotone_iff_le_succ,Fin.forall_fin_two]
    change (0:ℝ) ≤ min ((x.u:ℝ)-x.w) ((x.x₁:ℝ)-x.v) ∧
      min ((x.u:ℝ)-x.w) ((x.x₁:ℝ)-x.v) ≤ min ((x.u:ℝ)-x.w) ((x.x₁:ℝ)-x.v)+((x.x₀:ℝ)-x.u)
    have hu : (x.w:ℝ)≤x.u := by exact_mod_cast hx.2.2.2.2.2
    have hv : (x.v:ℝ)≤x.x₁ := by exact_mod_cast hx.2.1
    have hU : (x.u:ℝ)≤x.x₀ := by exact_mod_cast hx.2.2.2.1
    exact ⟨le_min (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),le_add_of_nonneg_right (sub_nonneg.mpr hU)⟩
  have hInactive := tropicalRankThreeUpdate_eq_inactiveEndpoint_of_monotone y f 0
    (fun t _ ↦ by simpa [f] using hStart)
  have hEnd : tropicalRankThreeInactiveEndpoint y (fun i ↦ tropicalRankThreeInactiveStart y i+f i 0) = y := by
    obtain ⟨u,v,w⟩ := y
    simp only [tropicalRankThreeInactiveEndpoint,f,zero_apply,add_zero,add_sub_cancel_right]
    congr 1
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have hClose : tropicalRankThreeStateWithin 0 y y := by simp [tropicalRankThreeStateWithin]
  have hDriver (j : ℕ) (hj : j<3) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 0) :
      |g j t-tropicalRankThreeBrownianDriver f j t|≤0 := by
    have he : t=0 := le_antisymm ht.2 ht.1
    subst t
    simp [h0 j hj,tropicalRankThreeBrownianDriver,f]
  have hOut := tropicalRankThreeUpdate_uniform_bound y y g (tropicalRankThreeBrownianDriver f)
    (le_refl (0:ℝ)) (le_refl (0:ℝ)) hClose hDriver 0 ⟨le_rfl,le_rfl⟩
  norm_num at hOut
  exact (tropicalRankThreeStateWithin_zero hOut).trans (hInactive.trans hEnd)

/-- Single-letter polygonal drivers realize the full integer insertion
chain at every grid time, including arbitrary legal finite-start fibers. -/
theorem tropicalRankThreeUpdate_eq_wordGrid (x : RankThreeIntegralArray) (hx : x.Interlaces)
    (g : ℕ → C(ℝ,ℝ)) (letter : ℕ → Fin 3) (h0 : ∀ j<3, g j 0=0)
    (hstep : ∀ (k j : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      g j (k+t)-g j k = (if j=(letter k:ℕ) then t else 0)) :
    ∀ k : ℕ, tropicalRankThreeUpdate x.toTropicalState g k = (x.readWord letter k).toTropicalState := by
  have hInter (k : ℕ) : (x.readWord letter k).Interlaces := by
    induction k with
    | zero => exact hx
    | succ k ih => exact RankThreeIntegralArray.insert_interlaces _ _ ih
  intro k
  induction k with
  | zero => simpa only [Nat.cast_zero,RankThreeIntegralArray.readWord] using
      tropicalRankThreeUpdate_zero_of_interlaces x hx g h0
  | succ k ih =>
    rw [Nat.cast_succ,← tropicalRankThreeUpdate_cut _ _ (Nat.cast_nonneg k) (zero_le_one : (0:ℝ)≤1),ih]
    exact tropicalRankThreeUpdate_unitLetter _ (letter k) (hInter k) _
      (fun j t ht ↦ hstep k j t ht)

end HalfSpaceKPZ.Polymer
