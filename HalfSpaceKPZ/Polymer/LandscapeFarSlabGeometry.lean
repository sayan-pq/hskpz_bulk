module

public import HalfSpaceKPZ.Polymer.LandscapeParabolicShear

/-! # Finite shear covers for distant spatial slabs -/

noncomputable section

public section

open Real Set

namespace HalfSpaceKPZ.Polymer

/-- A grid point on a closed time interval, clipped at the right endpoint. -/
@[expose] def landscapeShearGridTime (l r : ℝ) (N : ℕ) (i : Fin (N+1)) : ℝ :=
  min r (l+(i.val:ℝ)/N)

private theorem landscapeShearGridTime_mem {l r : ℝ} (hlr : l ≤ r) (N : ℕ) (i : Fin (N+1)) :
    landscapeShearGridTime l r N i ∈ Icc l r :=
  ⟨le_min hlr (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩

private theorem exists_landscapeShearGridTime_close {l r x : ℝ}
    (hWidth : r-l ≤ 1) (hx : x ∈ Icc l r) {N : ℕ} (hN : 0 < N) :
    ∃ i : Fin (N+1), 0 ≤ x-landscapeShearGridTime l r N i ∧
      x-landscapeShearGridTime l r N i ≤ 1/(N:ℝ) := by
  let k := ⌊(x-l)*(N:ℝ)⌋₊
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hD : 0 ≤ x-l := sub_nonneg.mpr hx.1
  have hlo : (k:ℝ) ≤ (x-l)*(N:ℝ) := Nat.floor_le (mul_nonneg hD hN₀.le)
  have hhi : (x-l)*(N:ℝ) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k ≤ N := by
    have h : (k:ℝ) ≤ (N:ℝ) := hlo.trans ((mul_le_mul_of_nonneg_right
      (show x-l ≤ 1 by linarith [hx.2]) hN₀.le).trans_eq (one_mul _))
    exact_mod_cast h
  let i : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have hx₀ : l+(k:ℝ)/N ≤ x := by
    have h := (div_le_iff₀ hN₀).mpr hlo
    linarith
  refine ⟨i,?_⟩
  have he : landscapeShearGridTime l r N i = l+(k:ℝ)/N := min_eq_right (hx₀.trans hx.2)
  rw [he]
  refine ⟨sub_nonneg.mpr hx₀,?_⟩
  apply (le_div_iff₀ hN₀).2
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hN₀.ne']
  nlinarith

/-- The reference rectangle for shear-transformed endpoint pairs. -/
@[expose] def landscapeShearReference (R l₀ l₁ r₀ r₁ : ℝ) : Set (SHEEndpointDomain univ) :=
  {e | |e.val.1.1| ≤ R ∧ |e.val.2.1| ≤ R ∧
    e.val.1.2 ∈ Icc l₀ l₁ ∧ e.val.2.2 ∈ Icc r₀ r₁}

theorem isCompact_landscapeShearReference (R l₀ l₁ r₀ r₁ : ℝ) (hSep : l₁ < r₀) :
    IsCompact (landscapeShearReference R l₀ l₁ r₀ r₁) := by
  let U := (Icc (-R) R × Icc l₀ l₁) × (Icc (-R) R × Icc r₀ r₁)
  let f (u : U) : SHEEndpointDomain univ :=
    ⟨((u.1.1,u.1.2),(u.2.1,u.2.2)),mem_univ _,mem_univ _,
        u.1.2.property.2.trans_lt (hSep.trans_le u.2.2.property.1)⟩
  have hF : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtypeVal.comp continuous_fst.fst).prodMk
      (continuous_subtypeVal.comp continuous_fst.snd)).prodMk
      ((continuous_subtypeVal.comp continuous_snd.fst).prodMk
        (continuous_subtypeVal.comp continuous_snd.snd))
  have he : range f = landscapeShearReference R l₀ l₁ r₀ r₁ := by
    ext e
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨abs_le.mpr u.1.1.property,abs_le.mpr u.2.1.property,u.1.2.property,u.2.2.property⟩
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨((⟨e.val.1.1,abs_le.mp h₁⟩,⟨e.val.1.2,h₃⟩),
        (⟨e.val.2.1,abs_le.mp h₂⟩,⟨e.val.2.2,h₄⟩)),rfl⟩
  rw [← he]
  exact isCompact_range hF

/-- The shear velocity and intercept sending the center of a distant
target slab to the spatial origin, with the starting center left at zero. -/
@[expose] def landscapeFarSlabShear (l₀ l₁ r₀ r₁ j : ℝ) (N : ℕ) (i k : Fin (N+1)) : ℝ × ℝ :=
  let a := landscapeShearGridTime l₀ l₁ N i
  let b := landscapeShearGridTime r₀ r₁ N k
  let v := -j/(b-a)
  (v,-v*a)

/-- A distant spatial slab can be sent into one fixed compact box by
finitely many shears. The time meshes have at most `N+1` choices each. -/
theorem exists_landscapeFarSlabShear_mem_reference
    {R l₀ l₁ r₀ r₁ j : ℝ} (hR : 0 ≤ R) (hSep : l₁ < r₀)
    (hl : l₁-l₀ ≤ 1) (hr : r₁-r₀ ≤ 1) {N : ℕ} (hN : 0 < N) (hj : |j| ≤ (N:ℝ))
    (e : SHEEndpointDomain univ) (hx : |e.val.1.1| ≤ R)
    (hy : e.val.2.1 ∈ Icc j (j+1)) (hs : e.val.1.2 ∈ Icc l₀ l₁) (ht : e.val.2.2 ∈ Icc r₀ r₁) :
    ∃ i k : Fin (N+1),
      let p := landscapeFarSlabShear l₀ l₁ r₀ r₁ j N i k
      spatialAffineSHEEndpoint 1 p.1 p.2 e ∈
        landscapeShearReference (R+1+1/(r₀-l₁)) l₀ l₁ r₀ r₁ := by
  obtain ⟨i,hi₀,hi₁⟩ := exists_landscapeShearGridTime_close hl hs hN
  obtain ⟨k,hk₀,hk₁⟩ := exists_landscapeShearGridTime_close hr ht hN
  refine ⟨i,k,?_⟩
  let a := landscapeShearGridTime l₀ l₁ N i
  let b := landscapeShearGridTime r₀ r₁ N k
  let g := r₀-l₁
  let v := -j/(b-a)
  have hg : 0 < g := sub_pos.mpr hSep
  have ha := landscapeShearGridTime_mem (hs.1.trans hs.2) N i
  have hb := landscapeShearGridTime_mem (ht.1.trans ht.2) N k
  have hgap : g ≤ b-a := by unfold g; linarith [ha.2,hb.1]
  have hba : 0 < b-a := hg.trans_le hgap
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hv : |v| ≤ (N:ℝ)/g := by
    unfold v
    rw [abs_div,abs_neg,abs_of_pos hba]
    exact (div_le_div_of_nonneg_right hj hba.le).trans
      (div_le_div_of_nonneg_left hN₀.le hg hgap)
  have hu₁ : |v*(e.val.1.2-a)| ≤ 1/g := by
    rw [abs_mul,abs_of_nonneg hi₀]
    exact (mul_le_mul hv hi₁ hi₀ (by positivity)).trans_eq (by field_simp [hN₀.ne',hg.ne'])
  have hu₂ : |v*(e.val.2.2-b)| ≤ 1/g := by
    rw [abs_mul,abs_of_nonneg hk₀]
    exact (mul_le_mul hv hk₁ hk₀ (by positivity)).trans_eq (by field_simp [hN₀.ne',hg.ne'])
  have he : v*(b-a) = -j := div_mul_cancel₀ _ hba.ne'
  have hy₁ : |e.val.2.1-j| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
  simp only [landscapeFarSlabShear,landscapeShearReference,mem_ofPred_eq,spatialAffineSHEEndpoint,
    spatialAffineOnTime,one_mul]
  change |e.val.1.1+v*e.val.1.2+(-v*a)| ≤ R+1+1/g ∧
    |e.val.2.1+v*e.val.2.2+(-v*a)| ≤ R+1+1/g ∧
    e.val.1.2 ∈ Icc l₀ l₁ ∧ e.val.2.2 ∈ Icc r₀ r₁
  refine ⟨?_,?_,hs,ht⟩
  · rw [show e.val.1.1+v*e.val.1.2+(-v*a) = e.val.1.1+v*(e.val.1.2-a) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [show e.val.2.1+v*e.val.2.2+(-v*a) = (e.val.2.1-j)+v*(e.val.2.2-b) by
      linear_combination he]
    exact (abs_add_le _ _).trans (by linarith)

/-- Inverse affine shear on the directed endpoint domain. -/
theorem spatialAffineSHEEndpoint_one_inverse (v r : ℝ) (e : SHEEndpointDomain univ) :
    spatialAffineSHEEndpoint 1 (-v) (-r) (spatialAffineSHEEndpoint 1 v r e) = e := by
  apply Subtype.ext
  simp [spatialAffineSHEEndpoint,spatialAffineOnTime,add_assoc]

end HalfSpaceKPZ.Polymer
