module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeMemory

/-! # Uniform stability of the actual finite-start rank-three sweep -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- Coordinatewise uniform distance between two rank-three states. -/
@[expose] def tropicalRankThreeStateWithin (ε : ℝ) (x y : TropicalRankThreeState) : Prop :=
  (∀ i, |x.upper i-y.upper i|≤ε) ∧ (∀ i, |x.middle i-y.middle i|≤ε) ∧ |x.bottom-y.bottom|≤ε

private theorem abs_pitmanRunningMaximum_sub_le (f g : C(ℝ,ℝ)) {a t ε : ℝ} (hat : a≤t)
    (h : ∀ v ∈ Icc a t, |f v-g v|≤ε) :
    |pitmanRunningMaximum f a t-pitmanRunningMaximum g a t|≤ε := by
  obtain ⟨⟨x,hx,hX⟩,hF⟩ := exists_pitmanRunningMaximum_eq f hat
  obtain ⟨⟨y,hy,hY⟩,hG⟩ := exists_pitmanRunningMaximum_eq g hat
  rw [abs_sub_le_iff]
  constructor
  · rw [← hX]
    linarith only [hG x hx,(abs_sub_le_iff.mp (h x hx)).1]
  · rw [← hY]
    linarith only [hF y hy,(abs_sub_le_iff.mp (h y hy)).2]

private theorem abs_difference_sub_le {a b c d ε : ℝ}
    (h₀ : |a-c|≤ε) (h₁ : |b-d|≤ε) : |(a-b)-(c-d)|≤2*ε := by
  rw [show (a-b)-(c-d) = (a-c)+(d-b) by ring]
  have h := abs_add_le (a-c) (d-b)
  rw [abs_sub_comm d b] at h
  linarith only [h,h₀,h₁]

private theorem tropicalPitmanPairFromMaximum_uniform_bound (f g : ℕ → C(ℝ,ℝ))
    {base : ℕ} (hb : base+1<3) {A B E M T : ℝ}
    (hE : 0≤E) (hM : 0≤M) (hOld : |A-B|≤M)
    (hInput : ∀ j<3, ∀ t ∈ Icc (0:ℝ) T, |f j t-g j t|≤E) :
    ∀ j<3, ∀ t ∈ Icc (0:ℝ) T,
      |tropicalPitmanPairFromMaximum f base A j t-tropicalPitmanPairFromMaximum g base B j t|≤3*E+M := by
  intro j hj t ht
  let a := pitmanRunningMaximum (f (base+1)-f base) 0 t
  let b := pitmanRunningMaximum (g (base+1)-g base) 0 t
  have hSup : |a-b|≤2*E := abs_pitmanRunningMaximum_sub_le _ _ ht.1 fun v hv ↦ by
    have hv' : v ∈ Icc (0:ℝ) T := ⟨hv.1,hv.2.trans ht.2⟩
    exact abs_difference_sub_le (hInput _ hb v hv') (hInput _ (by omega) v hv')
  have hMax : |max A a-max B b|≤2*E+M := (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (hOld.trans (by linarith)) (hSup.trans (by linarith)))
  have hDiff₀ : |(f j t+max A a)-(g j t+max B b)|≤3*E+M := by
    rw [show (f j t+max A a)-(g j t+max B b) = (f j t-g j t)+(max A a-max B b) by ring]
    linarith only [abs_add_le (f j t-g j t) (max A a-max B b),hInput j hj t ht,hMax]
  have hDiff₁ : |(f j t+ -(max A a))-(g j t+ -(max B b))|≤3*E+M := by
    rw [show (f j t+ -(max A a))-(g j t+ -(max B b)) =
      (f j t-g j t)+ -(max A a-max B b) by ring]
    have h := abs_add_le (f j t-g j t) (-(max A a-max B b))
    rw [abs_neg] at h
    linarith only [h,hInput j hj t ht,hMax]
  change |(f j t+(if j=base then max A a else if j=base+1 then -(max A a) else 0))-
    (g j t+(if j=base then max B b else if j=base+1 then -(max B b) else 0))|≤3*E+M
  split_ifs
  · exact hDiff₀
  · exact hDiff₁
  · simp only [add_zero]
    linarith only [hInput j hj t ht,hE,hM]

private theorem tropicalRankThreeInputHeight_bound {x y : TropicalRankThreeState} {ε : ℝ}
    (hε : 0≤ε) (h : tropicalRankThreeStateWithin ε x y) (j : ℕ) :
    |tropicalRankThreeInputHeight x j-tropicalRankThreeInputHeight y j|≤5*ε := by
  have h₀ := abs_le.mp (h.1 0)
  have h₁ := abs_le.mp (h.1 1)
  have h₂ := abs_le.mp (h.1 2)
  have hU := abs_le.mp (h.2.1 0)
  have hV := abs_le.mp (h.2.1 1)
  have hW := abs_le.mp h.2.2
  unfold tropicalRankThreeInputHeight
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith only [hε,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,hU.1,hU.2,hV.1,hV.2,hW.1,hW.2]

private theorem tropicalRankThreeMaxima_bound {x y : TropicalRankThreeState} {ε : ℝ}
    (h : tropicalRankThreeStateWithin ε x y) :
    |(tropicalRankThreeMaxima x).1-(tropicalRankThreeMaxima y).1|≤2*ε ∧
    |(tropicalRankThreeMaxima x).2.1-(tropicalRankThreeMaxima y).2.1|≤4*ε ∧
    |(tropicalRankThreeMaxima x).2.2-(tropicalRankThreeMaxima y).2.2|≤2*ε := by
  have h₁ := abs_le.mp (h.1 1)
  have h₂ := abs_le.mp (h.1 2)
  have hU := abs_le.mp (h.2.1 0)
  have hV := abs_le.mp (h.2.1 1)
  have hW := abs_le.mp h.2.2
  simp only [tropicalRankThreeMaxima,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hU.1,hU.2,hV.1,hV.2,hW.1,hW.2]

/-- Uniform perturbation of the initial six coordinates and of the
three driver paths gives uniform perturbation of all six output paths.
The bound holds on every compact time interval starting at zero. -/
theorem tropicalRankThreeUpdate_uniform_bound (x y : TropicalRankThreeState)
    (f g : ℕ → C(ℝ,ℝ)) {ε δ T : ℝ} (hε : 0≤ε) (hδ : 0≤δ)
    (hState : tropicalRankThreeStateWithin ε x y)
    (hDriver : ∀ j<3, ∀ t ∈ Icc (0:ℝ) T, |f j t-g j t|≤δ) :
    ∀ t ∈ Icc (0:ℝ) T, tropicalRankThreeStateWithin (27*δ+167*ε)
      (tropicalRankThreeUpdate x f t) (tropicalRankThreeUpdate y g t) := by
  let f₀ (j : ℕ) := f j+ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)
  let g₀ (j : ℕ) := g j+ContinuousMap.const ℝ (tropicalRankThreeInputHeight y j)
  let m := tropicalRankThreeMaxima x
  let n := tropicalRankThreeMaxima y
  let f₁ := tropicalPitmanPairFromMaximum f₀ 1 m.1
  let g₁ := tropicalPitmanPairFromMaximum g₀ 1 n.1
  let f₂ := tropicalPitmanPairFromMaximum f₁ 0 m.2.1
  let g₂ := tropicalPitmanPairFromMaximum g₁ 0 n.2.1
  let f₃ := tropicalPitmanPairFromMaximum f₂ 1 m.2.2
  let g₃ := tropicalPitmanPairFromMaximum g₂ 1 n.2.2
  let D₀ := δ+5*ε
  let D₁ := 3*D₀+2*ε
  let D₂ := 3*D₁+4*ε
  let D₃ := 3*D₂+2*ε
  have h₀ : ∀ j<3, ∀ t ∈ Icc (0:ℝ) T, |f₀ j t-g₀ j t|≤D₀ := by
    intro j hj t ht
    let u := tropicalRankThreeInputHeight x j
    let v := tropicalRankThreeInputHeight y j
    change |(f j t+u)-(g j t+v)|≤δ+5*ε
    rw [show (f j t+u)-(g j t+v) = (f j t-g j t)+(u-v) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hDriver j hj t ht) (tropicalRankThreeInputHeight_bound hε hState j))
  obtain ⟨hA,hB,hC⟩ := tropicalRankThreeMaxima_bound hState
  have h₁ : ∀ j<3, ∀ t ∈ Icc (0:ℝ) T, |f₁ j t-g₁ j t|≤D₁ :=
    tropicalPitmanPairFromMaximum_uniform_bound _ _ (by decide : (1:ℕ)+1<3) (by dsimp [D₀]; positivity)
      (by positivity) hA h₀
  have h₂ : ∀ j<3, ∀ t ∈ Icc (0:ℝ) T, |f₂ j t-g₂ j t|≤D₂ :=
    tropicalPitmanPairFromMaximum_uniform_bound _ _ (by decide : (0:ℕ)+1<3) (by dsimp [D₁,D₀]; positivity)
      (by positivity) hB h₁
  have h₃ : ∀ j<3, ∀ t ∈ Icc (0:ℝ) T, |f₃ j t-g₃ j t|≤D₃ :=
    tropicalPitmanPairFromMaximum_uniform_bound _ _ (by decide : (1:ℕ)+1<3) (by dsimp [D₂,D₁,D₀]; positivity)
      (by positivity) hC h₂
  have hFinal : D₃ = 27*δ+167*ε := by dsimp [D₃,D₂,D₁,D₀]; ring
  have hMid : D₁≤D₃ := by dsimp [D₃,D₂,D₁,D₀]; linarith only [hε,hδ]
  have hBottom : D₀≤D₃ := by dsimp [D₃,D₂,D₁,D₀]; linarith only [hε,hδ]
  intro t ht
  rw [← hFinal]
  change tropicalRankThreeStateWithin D₃ ⟨![f₃ 0 t,f₃ 1 t,f₃ 2 t],![f₁ 1 t,f₁ 2 t],f₀ 2 t⟩
    ⟨![g₃ 0 t,g₃ 1 t,g₃ 2 t],![g₁ 1 t,g₁ 2 t],g₀ 2 t⟩
  refine ⟨?_,?_,(h₀ 2 (by decide) t ht).trans hBottom⟩
  · intro j
    fin_cases j
    · exact h₃ 0 (by decide) t ht
    · exact h₃ 1 (by decide) t ht
    · exact h₃ 2 (by decide) t ht
  · intro j
    fin_cases j
    · exact (h₁ 1 (by decide) t ht).trans hMid
    · exact (h₁ 2 (by decide) t ht).trans hMid

end HalfSpaceKPZ.Polymer
