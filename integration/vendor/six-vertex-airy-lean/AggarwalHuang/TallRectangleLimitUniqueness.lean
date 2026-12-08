import AggarwalHuang.TallRectangleCenteredEndpoint

/-!
# Uniqueness of the fixed-boundary process

Uniform empirical convergence determines every marginal measure.
This uses actual finite bridge laws along an exact cofinal integer
ratio and continuity from above of inclusive tails.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

/-- Arbitrarily small two-sided Lévy tolerance identifies finite measures. -/
theorem measure_eq_of_tallTailApprox {μ ν : Measure ℝ}
    (hμ : μ univ ≠ ∞) (hν : ν univ ≠ ∞)
    (h : ∀ ε > (0:ℝ), TallTailApprox ε (fun z => μ.real (Ici z))
      (fun z => ν.real (Ici z))) : μ = ν := by
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
  letI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
  have hLe {σ τ : Measure ℝ} [IsFiniteMeasure τ]
      (hST : ∀ ε > (0:ℝ), TallTailApprox ε (fun z => σ.real (Ici z))
        (fun z => τ.real (Ici z))) (z : ℝ) : σ.real (Ici z) ≤ τ.real (Ici z) := by
    by_contra! hBad
    obtain ⟨w,hw,hW⟩ := exists_smaller_height_of_tail_lt
      (θ := 0) (measure_ne_top τ univ) (by simpa only [sub_zero,add_zero] using hBad)
    simp only [sub_zero,add_zero] at hW
    let ε := min ((z-w)/2) ((σ.real (Ici z)-τ.real (Ici w))/2)
    have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hw)) (half_pos (sub_pos.mpr hW))
    have hεw := min_le_left ((z-w)/2) ((σ.real (Ici z)-τ.real (Ici w))/2)
    have hεT := min_le_right ((z-w)/2) ((σ.real (Ici z)-τ.real (Ici w))/2)
    have hZ : w ≤ z-ε := by dsimp [ε]; linarith only [hεw,hw]
    have hTail := measureReal_mono (μ := τ) (Ici_subset_Ici.mpr hZ) (measure_ne_top _ _)
    have hUp := (hST ε hε z).2
    dsimp only [ε] at hUp
    linarith only [hTail,hUp,hW,hεT]
  apply Measure.ext_of_Ici
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact le_antisymm (hLe h z) (hLe (fun ε hε => (h ε hε).swap) z)

theorem freeOrderedBridgeMeasure_isProbability {n : ℕ} {a b : Fin n → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) : IsProbabilityMeasure (freeOrderedBridgeMeasure a b) := by
  constructor
  unfold freeOrderedBridgeMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (freeBridgeOrdered_mass_pos ha hb).ne' (measure_ne_top _ _)]

/-- Just the convergence clause of a fixed-boundary limit. This form
is also convenient for a spatially translated candidate process. -/
def TallReferenceConverges (L : ℝ) (G H : ℝ → ℝ) (ν : UnitTime → Measure ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ ρ > (0:ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, k ≤ n → (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
        (freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)).real Eᶜ ≤ ρ ∧
        ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t,
          TallTailApprox ε (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
            (fun z => (ν t).real (Ici z))

/-- Uniqueness along an exact aspect ratio with integer mass factor. -/
theorem tallReferenceConverges_unique {L : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {μ ν : UnitTime → Measure ℝ}
    (hm : 1 ≤ m) (hL : L^(3/2:ℝ) = (m:ℝ))
    (hG : AntitoneOn G (Icc 0 (L^(3/2:ℝ)))) (hH : AntitoneOn H (Icc 0 (L^(3/2:ℝ))))
    (hμ : ∀ t, μ t univ ≠ ∞) (hν : ∀ t, ν t univ ≠ ∞)
    (hConvμ : TallReferenceConverges L G H μ) (hConvν : TallReferenceConverges L G H ν) :
    μ = ν := by
  funext t
  apply measure_eq_of_tallTailApprox (hμ t) (hν t)
  intro ε hε
  have hμ' := hConvμ (ε/2) (half_pos hε) (1/4) (by norm_num)
  have hν' := hConvν (ε/2) (half_pos hε) (1/4) (by norm_num)
  obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and (hμ'.and hν')).exists
  let n := m*k
  have hkn : k ≤ n := Nat.le_mul_of_pos_left _ hm
  have hRatio : (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) := by simp only [n,Nat.cast_mul,hL]
  have hMass : (n:ℝ)/k = L^(3/2:ℝ) :=
    (div_eq_iff (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)).mpr hRatio
  obtain ⟨E₁,_,hPr₁,hGood₁⟩ := h₁ n hkn hRatio
  obtain ⟨E₂,_,hPr₂,hGood₂⟩ := h₂ n hkn hRatio
  let Q := freeOrderedBridgeMeasure (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)
  have hOrder (J : ℝ → ℝ) (hJ : AntitoneOn J (Icc 0 (L^(3/2:ℝ)))) :
      StrictAnti (tallFixedBridgeEndpoint J k n) :=
    fun _ _ hij => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk hMass hJ hij)
      (tallBridgeHeightScale_pos hk)
  letI : IsProbabilityMeasure Q := freeOrderedBridgeMeasure_isProbability (hOrder G hG) (hOrder H hH)
  have hPr : Q.real (E₁ ∩ E₂)ᶜ ≤ 1/2 := by
    rw [compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    linarith only [hPr₁,hPr₂]
  have hEx : (E₁ ∩ E₂).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,compl_empty,measureReal_def,measure_univ,
      ENNReal.toReal_one] at hPr
    norm_num at hPr
  obtain ⟨p,hP₁,hP₂⟩ := hEx
  have he := ((hGood₁ p hP₁).2 t).swap.trans ((hGood₂ p hP₂).2 t)
  rwa [show ε/2+ε/2=ε by ring] at he

end

end AggarwalHuang
