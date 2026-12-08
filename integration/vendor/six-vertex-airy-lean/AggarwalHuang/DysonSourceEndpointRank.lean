import AggarwalHuang.DysonPhaseAscentHeight
import AggarwalHuang.DysonMidquantileHeight
import AggarwalHuang.GUERankRigidity

/-! # The source rank selected by an upper phase band

A fixed imaginary phase between consecutive multiples of pi selects exactly
one node of a strictly ordered source.  Only the genuine upper approach and
source endpoint are used; no curve, graph order, or residue bound is assumed.
-/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

private theorem tendsto_arg_sub_of_upper_source_approach
    {A : Type*} {l : Filter A} {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (i j : Fin n) (hji : j ≠ i)
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    Tendsto (fun q => arg (W q-(x j:ℂ))) l (𝓝 (arg ((x i:ℂ)-(x j:ℂ)))) := by
  have hT := hEnd.sub_const (x j:ℂ)
  have hNZ : (x i:ℂ)-(x j:ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (fun he => hji (hx (Complex.ofReal_injective he)).symm)
  by_cases hSlit : (x i:ℂ)-(x j:ℂ) ∈ slitPlane
  · exact (Complex.continuousAt_arg hSlit).tendsto.comp hT
  · have hData : ((x i:ℂ)-(x j:ℂ)).re < 0 ∧ ((x i:ℂ)-(x j:ℂ)).im=0 := by
      rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_ne_iff] at hSlit
      refine ⟨lt_of_le_of_ne hSlit.1 ?_,hSlit.2⟩
      intro hR
      exact hNZ (Complex.ext hR hSlit.2)
    apply (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hData.1 hData.2).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hT,?_⟩
    filter_upwards [hUpper] with q hq
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hq

theorem dyson_source_phase_sub_arg_tendsto_source_count
    {A : Type*} {l : Filter A} {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (t E : ℝ) (i : Fin n)
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    Tendsto (fun q => (finiteDysonPhase t E x (W q)).im-arg (W q-(x i:ℂ))) l
      (𝓝 (Real.pi*(gueCountAbove (x i) x:ℝ))) := by
  classical
  have hSum := tendsto_finsetSum (Finset.univ.erase i) (fun j hj =>
    tendsto_arg_sub_of_upper_source_approach x hx i j (Finset.mem_erase.mp hj).1 W hUpper hEnd)
  have hDrift : Tendsto (fun q => ((W q).re-E)*(W q).im/t) l (𝓝 0) := by
    have h := ((Complex.continuous_re.continuousAt.tendsto.comp hEnd).sub_const E).mul
      (Complex.continuous_im.continuousAt.tendsto.comp hEnd)
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_div] using h.div_const t
  have hLimit : (∑ j ∈ Finset.univ.erase i,arg ((x i:ℂ)-(x j:ℂ)))=
      Real.pi*(gueCountAbove (x i) x:ℝ) := by
    have h := im_finiteDysonPhase_eq_linear_height_add_args x t E (x i:ℂ)
    rw [im_finiteDysonPhase_ofReal_eq_count] at h
    simpa only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_div,zero_add,
      ←Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,Complex.arg_zero,add_zero] using h.symm
  rw [←hLimit]
  have h := hDrift.add hSum
  simp only [zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun q => by
    dsimp only
    rw [im_finiteDysonPhase_eq_linear_height_add_args,
      ←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring

theorem dyson_source_phase_mem_count_interval_of_upper_limit
    {A : Type*} {l : Filter A} [l.NeBot] {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (t E : ℝ) (i : Fin n) (θ : ℝ)
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=θ)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    Real.pi*(gueCountAbove (x i) x:ℝ) ≤ θ ∧
      θ ≤ Real.pi*((gueCountAbove (x i) x:ℝ)+1) := by
  have hT := dyson_source_phase_sub_arg_tendsto_source_count x hx t E i W hUpper hEnd
  have hLower : θ-Real.pi ≤ Real.pi*(gueCountAbove (x i) x:ℝ) := by
    apply ge_of_tendsto hT
    filter_upwards [hPhase] with q hq
    rw [hq]
    linarith only [Complex.arg_le_pi (W q-(x i:ℂ))]
  have hUpper' : Real.pi*(gueCountAbove (x i) x:ℝ) ≤ θ := by
    apply le_of_tendsto hT
    filter_upwards [hPhase,hUpper] with q hq hU
    rw [hq]
    have hArg : 0 ≤ arg (W q-(x i:ℂ)) := Complex.arg_nonneg_iff.mpr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hU)
    linarith only [hArg]
  exact ⟨hUpper',by linarith only [hLower]⟩

theorem dyson_source_count_eq_of_upper_phase_band_endpoint
    {A : Type*} {l : Filter A} [l.NeBot] {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (t E : ℝ) (i : Fin n) (k : ℕ) (θ : ℝ)
    (hBand : Real.pi*(k:ℝ) < θ ∧ θ < Real.pi*((k:ℝ)+1))
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=θ)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    gueCountAbove (x i) x=k := by
  obtain ⟨hLower,hUpper'⟩ := dyson_source_phase_mem_count_interval_of_upper_limit x hx t E i θ W hUpper hPhase hEnd
  have h₁ : (gueCountAbove (x i) x:ℝ) < (k:ℝ)+1 :=
    (mul_lt_mul_iff_right₀ Real.pi_pos).mp (hLower.trans_lt hBand.2)
  have h₂ : (k:ℝ) < (gueCountAbove (x i) x:ℝ)+1 :=
    (mul_lt_mul_iff_right₀ Real.pi_pos).mp (hBand.1.trans_le hUpper')
  have h₁' : gueCountAbove (x i) x < k+1 := by exact_mod_cast h₁
  have h₂' : k < gueCountAbove (x i) x+1 := by exact_mod_cast h₂
  omega

theorem gueCountAbove_strict_source_node {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (i : Fin n) :
    gueCountAbove (x i) x=n-1-i.val := by
  classical
  rw [gueCountAbove_eq_card_filter,←Fin.card_Ioi i]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi]
  exact hx.lt_iff_lt

theorem dyson_source_index_eq_of_upper_phase_band_endpoint
    {A : Type*} {l : Filter A} [l.NeBot] {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) (t E : ℝ) (i : Fin n) (k : ℕ) (θ : ℝ)
    (hBand : Real.pi*(k:ℝ) < θ ∧ θ < Real.pi*((k:ℝ)+1))
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=θ)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) :
    i.val=n-1-k := by
  have h := dyson_source_count_eq_of_upper_phase_band_endpoint x hx.injective t E i k θ hBand W hUpper hPhase hEnd
  rw [gueCountAbove_strict_source_node x hx i] at h
  have hi := i.isLt
  omega

end
end AggarwalHuang
