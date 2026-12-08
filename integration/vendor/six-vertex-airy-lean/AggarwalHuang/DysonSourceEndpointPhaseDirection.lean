import AggarwalHuang.DysonSourceEndpointRank

/-! # The phase fixes the normalized direction at a source endpoint -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem arg_div_complex_norm (z : ℂ) : arg (z/(‖z‖:ℂ))=arg z := by
  by_cases hz : z=0
  · simp only [hz,norm_zero,Complex.ofReal_zero,zero_div]
  · have h := Complex.arg_mul_real (inv_pos.mpr (norm_pos_iff.mpr hz)) z
    simpa only [div_eq_mul_inv,Complex.ofReal_inv] using h

theorem norm_normalized_complex_limit_eq_one
    {A : Type*} {l : Filter A} [l.NeBot] (V : A → ℂ) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hDir : Tendsto (fun q => V q/(‖V q‖:ℂ)) l (𝓝 ζ)) : ‖ζ‖=1 := by
  have hUnit (q : A) : ‖V q/(‖V q‖:ℂ)‖ ∈ ({0,1}:Set ℝ) := by
    by_cases hq : V q=0
    · simp only [hq,norm_zero,Complex.ofReal_zero,zero_div,Set.mem_insert_iff,Set.mem_singleton_iff,true_or]
    · have hNorm : ‖V q/(‖V q‖:ℂ)‖=1 := by
        simp only [norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr hq)]
      simp only [hNorm,Set.mem_insert_iff,Set.mem_singleton_iff,or_true]
  have hClosed : IsClosed ({0,1}:Set ℝ) := isClosed_singleton.union isClosed_singleton
  have hMem := hClosed.mem_of_tendsto hDir.norm (Eventually.of_forall hUnit)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hMem
  rcases hMem with hZero | hOne
  · have hz : ζ=0 := norm_eq_zero.mp hZero
    rw [hz,Complex.zero_im] at hζ
    exact False.elim (lt_irrefl 0 hζ)
  · exact hOne

theorem dyson_source_phase_eq_count_add_direction_arg
    {A : Type*} {l : Filter A} [l.NeBot] {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (t E : ℝ) (i : Fin n) (θ : ℝ)
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : Tendsto (fun q => (finiteDysonPhase t E x (W q)).im) l (𝓝 θ))
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hDir : Tendsto (fun q => (W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)) l (𝓝 ζ)) :
    θ=Real.pi*(gueCountAbove (x i) x:ℝ)+arg ζ := by
  have hSlit : ζ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hζ.ne')
  have hArg : Tendsto (fun q => arg (W q-(x i:ℂ))) l (𝓝 (arg ζ)) := by
    apply ((Complex.continuousAt_arg hSlit).tendsto.comp hDir).congr'
    exact Eventually.of_forall fun q => arg_div_complex_norm _
  have hBase := dyson_source_phase_sub_arg_tendsto_source_count x hx t E i W hUpper hEnd
  have hSum : Tendsto (fun q => (finiteDysonPhase t E x (W q)).im) l
      (𝓝 (Real.pi*(gueCountAbove (x i) x:ℝ)+arg ζ)) := by
    simpa only [sub_add_cancel] using hBase.add hArg
  exact tendsto_nhds_unique hPhase hSum

theorem dyson_source_unit_direction_eq_I_of_exact_half_phase
    {A : Type*} {l : Filter A} [l.NeBot] {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (t E : ℝ) (i : Fin n) (k : ℕ)
    (W : A → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=Real.pi*((k:ℝ)+1/2))
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hDir : Tendsto (fun q => (W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)) l (𝓝 ζ)) :
    gueCountAbove (x i) x=k ∧ arg ζ=Real.pi/2 ∧ ζ=I := by
  have hBand : Real.pi*(k:ℝ) < Real.pi*((k:ℝ)+1/2) ∧
      Real.pi*((k:ℝ)+1/2) < Real.pi*((k:ℝ)+1) := by
    constructor <;> nlinarith only [Real.pi_pos]
  have hCount := dyson_source_count_eq_of_upper_phase_band_endpoint x hx t E i k _ hBand W hUpper hPhase hEnd
  have hPhaseT : Tendsto (fun q => (finiteDysonPhase t E x (W q)).im) l
      (𝓝 (Real.pi*((k:ℝ)+1/2))) := tendsto_const_nhds.congr' (hPhase.mono fun _ h => h.symm)
  have hAngle := dyson_source_phase_eq_count_add_direction_arg x hx t E i _ W hUpper hPhaseT hEnd hζ hDir
  rw [hCount] at hAngle
  have hArg : arg ζ=Real.pi/2 := by linarith only [hAngle]
  have hNorm := norm_normalized_complex_limit_eq_one (fun q => W q-(x i:ℂ)) hζ hDir
  refine ⟨hCount,hArg,?_⟩
  exact Complex.ext_norm_arg (by simpa only [Complex.norm_I] using hNorm)
    (by simpa only [Complex.arg_I] using hArg)

end
end AggarwalHuang
