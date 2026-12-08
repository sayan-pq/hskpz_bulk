import AggarwalHuang.TallDensityTopSlice

/-!
# Truncation and short-time transfer of a density witness
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- Classical locations decrease with the rank, including the
extended-valued padding conventions. -/
theorem finiteClassicalLocation_antitone_of_compact_support
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {n : ℕ} (hn : 0 < n)
    (hMass : 0 < μ.real univ) (hSupp : μ (Icc a b)ᶜ=0) :
    Antitone (finiteClassicalLocation μ n) := by
  intro p q hpq
  by_cases hp : p < 1
  · simp only [finiteClassicalLocation,if_pos hp,le_top]
  by_cases hq : (n:ℤ) < q
  · have h₁ : ¬ q<1 := not_lt.mpr ((le_of_not_gt hp).trans hpq)
    simp only [finiteClassicalLocation,if_neg h₁,if_pos hq,bot_le]
  have hq₁ := not_lt.mpr ((le_of_not_gt hp).trans hpq)
  have hpN := not_lt.mpr (hpq.trans (le_of_not_gt hq))
  let T (s : ℝ) := μ.real (Ici s)
  let z (j : ℤ) := μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hGap {j : ℤ} (h₁ : 1 ≤ j) (h₂ : j ≤ n) : 0 < z j ∧ z j ≤ μ.real univ := by
    have h₁' : 1 ≤ (j:ℝ) := by exact_mod_cast h₁
    have h₂' : (j:ℝ) ≤ n := by exact_mod_cast h₂
    change 0 < μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ)) ∧
      μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ)) ≤ μ.real univ
    exact ⟨div_pos (mul_pos hMass (by linarith only [h₁'])) (by positivity),
      (div_le_iff₀ (by positivity)).mpr
        (mul_le_mul_of_nonneg_left (by linarith only [h₂']) hMass.le)⟩
  have hpz := hGap (le_of_not_gt hp) (le_of_not_gt hpN)
  have hqz := hGap (le_of_not_gt hq₁) (le_of_not_gt hq)
  have hpT := upperTailQuantile_levels_of_compact_support hSupp hpz.1 hpz.2
  have hqT := upperTailQuantile_levels_of_compact_support hSupp hqz.1 hqz.2
  have hPQ : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hLevel : z p ≤ z q := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hPQ]) hMass.le) (by positivity)
  simp only [finiteClassicalLocation,if_neg hp,if_neg hq₁,if_neg hpN,if_neg hq,EReal.coe_le_coe_iff]
  exact csSup_le_csSup hpT.2 hqT.1 (fun _ hx => hLevel.trans hx)

/-- A raw fixed-time witness on a larger profile supplies the density
event for the retained rank once its top slice is taken. -/
theorem tallDensityAt_of_raw_rankQuantiles {k N n m : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hnm : n < m)
    {L t β R D : ℝ} (hD : 1 ≤ D)
    (hR : D*(3*D)^(3/4:ℝ) ≤ R) {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hMass : μ.real univ=(m:ℝ)/(k:ℝ))
    (hInt : Integrable ρ) (hSupp : ∀ x ∉ Icc (-R*L) (R*L^(3/4:ℝ)), ρ x=0)
    (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ D*(max 1 (-x))^(3/4:ℝ))
    (hRank : ((-D*(((n+1:ℕ):ℝ)/(k:ℝ))^(2/3:ℝ)-D : ℝ) : EReal) ≤
      finiteClassicalLocation μ m (n+1:ℕ))
    {X : Ensemble}
    (hRaw : ∀ j < n,
      let p := ⌈R*Real.log (N:ℝ)*max (Real.sqrt ((j:ℝ)+1)) (Real.sqrt (k:ℝ))⌉₊
      let e : EReal := (R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ) : ℝ)
      let x : EReal := (X j (t*onScaleTime k)/onScaleTime k^2 : ℝ)
      finiteClassicalLocation μ m ((j:ℤ)+1+(p:ℤ))-e ≤ x ∧
        x ≤ finiteClassicalLocation μ m ((j:ℤ)+1-(p:ℤ))+e) :
    X ∈ tallDensityAt k N n L t β R := by
  obtain ⟨ν,r,hM,hI,hMeas,hCap,hSupp',hQuantile⟩ :=
    exists_finiteDensity_topSlice hk hkn hnm hD hμ hMass hInt hSupp hρ hRank
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hMeas,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hI.lintegral_lt_top⟩
  refine ⟨ν,r,hI,hMeas,?_,?_,hSupp',?_⟩
  · rw [← hM,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro x
    exact ⟨(hCap x).1,(hCap x).2.trans
      (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _))⟩
  · intro j hj p e x
    have hBX := hRaw j hj
    have hJ : (j:ℤ)+1 ≤ (n:ℤ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hP : (0:ℤ) ≤ (p:ℤ) := Int.natCast_nonneg _
    have hp : (1:ℤ) ≤ (j:ℤ)+1+(p:ℤ) := by
      have h : (0:ℤ) ≤ j := Int.natCast_nonneg _
      omega
    constructor
    · by_cases hLower : (n:ℤ) < (j:ℤ)+1+(p:ℤ)
      · simp only [finiteClassicalLocation,not_lt.mpr hp,if_false,if_pos hLower,EReal.bot_sub,bot_le]
      exact (hQuantile _ hp (le_of_not_gt hLower)).symm ▸ hBX.1
    · have hUp : (j:ℤ)+1-(p:ℤ) ≤ (n:ℤ) := by omega
      by_cases hUpper : (j:ℤ)+1-(p:ℤ) < 1
      · rw [finiteClassicalLocation,if_pos hUpper]
        simp only [e,EReal.top_add_coe,le_top]
      exact (hQuantile _ (le_of_not_gt hUpper) hUp).symm ▸ hBX.2

private theorem realBound_rounding_lower {z : EReal} {a b e : ℝ}
    (h : z-(e:EReal) ≤ (a:EReal)) (h' : a-e ≤ b) :
    z-((2*e:ℝ):EReal) ≤ (b:EReal) := by
  have hNeg : -(↑(2*e:ℝ):EReal) = -(e:EReal)+ -(e:EReal) := by
    rw [← EReal.coe_neg,← EReal.coe_neg e,← EReal.coe_add]
    exact congrArg Real.toEReal (by ring)
  rw [sub_eq_add_neg,hNeg,← add_assoc,← sub_eq_add_neg]
  have h₁ := add_le_add_left h (-(e:EReal))
  refine h₁.trans ?_
  rw [← sub_eq_add_neg,← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.mpr h'

private theorem realBound_rounding_upper {z : EReal} {a b e : ℝ}
    (h : (a:EReal) ≤ z+(e:EReal)) (h' : b ≤ a+e) :
    (b:EReal) ≤ z+((2*e:ℝ):EReal) := by
  rw [show (2*e:ℝ)=e+e by ring,EReal.coe_add,← add_assoc]
  exact (EReal.coe_add a e ▸ EReal.coe_le_coe_iff.mpr h').trans (add_le_add_left h _)

/-- A density witness at a nearby mesh time works throughout its
cell after increasing the constant. -/
theorem tallDensityAt_change_time {k N n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hnN : n ≤ N)
    {L s t β R : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β) (hR : 1 ≤ R)
    {X : Ensemble} (h : X ∈ tallDensityAt k N n L s β R)
    (hNear : ∀ j < n, |X j (t*onScaleTime k)-X j (s*onScaleTime k)| ≤
      onScaleTime k^2*R) :
    X ∈ tallDensityAt k N n L t β (2*R) := by
  rcases h with ⟨μ,ρ,hInt,hμ,hMass,hρ,hSupp,hQ⟩
  haveI : IsFiniteMeasure μ := ⟨by rw [hMass]; exact ENNReal.ofReal_lt_top⟩
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hkn
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hk.trans_le (hkn.trans hnN)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hDin : 1 ≤ (n:ℝ)/(k:ℝ) := (le_div_iff₀ hk₀).mpr
    (by rw [one_mul]; exact_mod_cast hkn)
  have hRpow : 1 ≤ ((n:ℝ)/(k:ℝ))^(2*β/3:ℝ) := Real.one_le_rpow hDin (by positivity)
  have hRv : R ≤ R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ) := (le_mul_iff_one_le_right
    (zero_lt_one.trans_le hR)).mpr hRpow
  have hMass' : 0 < μ.real univ := by
    rw [measureReal_def,hMass,ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hAnti := finiteClassicalLocation_antitone_of_compact_support (hk.trans_le hkn) hMass'
    (density_support_zero hμ hSupp)
  have hR' : R ≤ 2*R := by linarith only [hR₀]
  refine ⟨μ,ρ,hInt,hμ,hMass,?_,?_,?_⟩
  · intro x
    exact ⟨(hρ x).1,(hρ x).2.trans
      (mul_le_mul_of_nonneg_right hR' (Real.sqrt_nonneg _))⟩
  · intro x hx
    apply hSupp
    intro h'
    apply hx
    have hL' := mul_le_mul_of_nonneg_right hR' hL
    have hU' := mul_le_mul_of_nonneg_right hR' (Real.rpow_nonneg hL (3/4:ℝ))
    exact ⟨by linarith only [h'.1,hL'], h'.2.trans hU'⟩
  · intro j hj p e x
    let p₀ := ⌈R*Real.log (N:ℝ)*max (Real.sqrt ((j:ℝ)+1)) (Real.sqrt (k:ℝ))⌉₊
    let v := R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ)
    have hP : p₀ ≤ p := by
      apply Nat.ceil_mono
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR' (Real.log_nonneg hN))
        ((Real.sqrt_nonneg _).trans (le_max_left ..))
    have hP' : (p₀:ℤ) ≤ (p:ℤ) := by exact_mod_cast hP
    obtain ⟨hLo,hHi⟩ := hQ j hj
    have hLow := hAnti (show (j:ℤ)+1+(p₀:ℤ) ≤ (j:ℤ)+1+(p:ℤ) by omega)
    have hHigh := hAnti (show (j:ℤ)+1-(p:ℤ) ≤ (j:ℤ)+1-(p₀:ℤ) by omega)
    have hQ₀ : 0 < onScaleTime k^2 := sq_pos_of_pos (onScaleTime_pos hk)
    let a := X j (s*onScaleTime k)/onScaleTime k^2
    let b := X j (t*onScaleTime k)/onScaleTime k^2
    have hAB : |b-a| ≤ v := by
      dsimp only [a,b]
      rw [← sub_div,abs_div,abs_of_pos hQ₀]
      apply (div_le_iff₀ hQ₀).mpr
      refine (hNear j hj).trans ?_
      rw [mul_comm (onScaleTime k^2)]
      exact mul_le_mul_of_nonneg_right hRv hQ₀.le
    have h₁ : a-v ≤ b := by linarith only [(abs_le.mp hAB).1]
    have h₂ : b ≤ a+v := by linarith only [(abs_le.mp hAB).2]
    have he : e = ((2*v:ℝ):EReal) := by
      change (((2*R)*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ):ℝ):EReal) = _
      rw [mul_assoc]
    rw [he]
    refine ⟨realBound_rounding_lower ?_ h₁,realBound_rounding_upper ?_ h₂⟩
    · exact (show _ - (v:EReal) ≤ _ - (v:EReal) by
        simp only [sub_eq_add_neg]
        exact add_le_add_left hLow _).trans hLo
    · exact hHi.trans (add_le_add_left hHigh _)

end
end AggarwalHuang
