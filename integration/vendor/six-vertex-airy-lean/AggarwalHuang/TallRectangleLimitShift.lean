import AggarwalHuang.TallRectangleLimitUniqueness

/-!
# Affine covariance of the tall bridge limit

A common chord shift preserves the ordering event and maps the
empirical process by the same time-dependent translation. Uniqueness
therefore gives the affine covariance used before applying Chapter 9.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

theorem freeBridgeOrdered_chordShift_preimage {n : ℕ} (c : UnitPath) :
    unitBlockChordShift (n := n) c ⁻¹' freeBridgeOrdered n = freeBridgeOrdered n := by
  ext p
  simp only [mem_preimage,mem_freeBridgeOrdered,unitBlockChordShift,ContinuousMap.add_apply,
    add_lt_add_iff_right]

theorem freeOrderedBridgeMeasure_map_chordShift {n : ℕ} (a b : Fin n → ℝ) (c d : ℝ) :
    (freeOrderedBridgeMeasure a b).map (unitBlockChordShift (unitChord c d)) =
      freeOrderedBridgeMeasure (fun i => a i+c) (fun i => b i+d) := by
  let shift := unitBlockChordShift (n := n) (unitChord c d)
  have hShift : Measurable shift := (continuous_unitBlockChordShift _).measurable
  let μ := (independentUnitBridges a b).restrict (freeBridgeOrdered n)
  let η := (independentUnitBridges (fun i => a i+c) (fun i => b i+d)).restrict (freeBridgeOrdered n)
  have hR := Measure.restrict_map (μ := independentUnitBridges a b) hShift (measurableSet_freeBridgeOrdered n)
  rw [show shift = unitBlockChordShift (unitChord c d) from rfl,
    independentUnitBridges_map_chordShift,freeBridgeOrdered_chordShift_preimage] at hR
  have hE : μ.map shift = η := hR.symm
  have hTotal : η univ = μ univ := by
    rw [← hE,Measure.map_apply hShift MeasurableSet.univ,preimage_univ]
  change (((μ univ)⁻¹) • μ).map shift = ((η univ)⁻¹) • η
  rw [Measure.map_smul _ hShift.aemeasurable,hE,hTotal]

theorem unitBlockChordShift_inverse {n : ℕ} (a b : ℝ) (p : BridgeFamily n) :
    unitBlockChordShift (unitChord a b) (unitBlockChordShift (unitChord (-a) (-b)) p) = p := by
  funext i
  ext t
  simp only [unitBlockChordShift,ContinuousMap.add_apply,unitChord_apply]
  ring

theorem tallFixedBridgeEndpoint_translate {G : ℝ → ℝ} {k n : ℕ} (c : ℝ) :
    tallFixedBridgeEndpoint (fun r => G r+c) k n =
      fun i => tallFixedBridgeEndpoint G k n i+tallBridgeHeightScale k*c := by
  funext i
  unfold tallFixedBridgeEndpoint tallRankReferenceSample
  ring

/-- At each time translate the measure by a common chord. -/
def tallTranslatedProcess (ν : UnitTime → Measure ℝ) (c d : ℝ) (t : UnitTime) : Measure ℝ :=
  (ν t).map (fun z => z+unitChord c d t)

theorem tallTranslatedProcess_tail (ν : UnitTime → Measure ℝ) (c d : ℝ) (t : UnitTime) (z : ℝ) :
    (tallTranslatedProcess ν c d t).real (Ici z) = (ν t).real (Ici (z-unitChord c d t)) := by
  have hm : Measurable (fun x : ℝ => x+unitChord c d t) := measurable_id.add_const _
  have he : (fun x : ℝ => x+unitChord c d t) ⁻¹' Ici z = Ici (z-unitChord c d t) := by
    ext x
    change z ≤ x+unitChord c d t ↔ z-unitChord c d t ≤ x
    exact sub_le_iff_le_add.symm
  simp only [tallTranslatedProcess,measureReal_def,Measure.map_apply hm measurableSet_Ici,he]

theorem tallEmpiricalTail_translate {n k : ℕ} (x : Fin n → ℝ) (c z : ℝ) :
    tallEmpiricalTail k (fun i => x i+c) z = tallEmpiricalTail k x (z-c) := by
  classical
  unfold tallEmpiricalTail
  simp only [sub_le_iff_le_add]

private theorem unitChord_mul_endpoints (s c d : ℝ) (t : UnitTime) :
    unitChord (s*c) (s*d) t = s*unitChord c d t := by simp only [unitChord_apply]; ring

/-- Translating the two sampled endpoints induces exactly the limiting
affine shift in the convergence clause. -/
theorem TallReferenceConverges.translate {L : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} (h : TallReferenceConverges L G H ν) (c d : ℝ) :
    TallReferenceConverges L (fun r => G r+c) (fun r => H r+d) (tallTranslatedProcess ν c d) := by
  intro ε hε ρ hρ
  filter_upwards [h ε hε ρ hρ,eventually_gt_atTop (0:ℕ)] with k hK hk n hkn hN
  obtain ⟨E,hE,hP,hG⟩ := hK n hkn hN
  let S := tallBridgeHeightScale k
  let A := unitBlockChordShift (n := n) (unitChord (S*c) (S*d))
  let B := unitBlockChordShift (n := n) (unitChord (-(S*c)) (-(S*d)))
  let Q := freeOrderedBridgeMeasure (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)
  let Q' := freeOrderedBridgeMeasure (tallFixedBridgeEndpoint (fun r => G r+c) k n)
    (tallFixedBridgeEndpoint (fun r => H r+d) k n)
  have hS : 0 < S := tallBridgeHeightScale_pos hk
  have hA : Measurable A := (continuous_unitBlockChordShift _).measurable
  have hB : Measurable B := (continuous_unitBlockChordShift _).measurable
  have hMap : Q.map A = Q' := by
    unfold Q Q'
    rw [tallFixedBridgeEndpoint_translate c,tallFixedBridgeEndpoint_translate d]
    exact freeOrderedBridgeMeasure_map_chordShift _ _ _ _
  refine ⟨B ⁻¹' E,hB hE,?_,?_⟩
  · change Q'.real (B ⁻¹' E)ᶜ ≤ ρ
    rw [← hMap,measureReal_def,Measure.map_apply hA (hB hE).compl]
    have hPre : A ⁻¹' (B ⁻¹' E)ᶜ = Eᶜ := by
      ext p
      have hAB : B (A p) = p := by
        simpa only [neg_neg] using unitBlockChordShift_inverse (-(S*c)) (-(S*d)) p
      simp only [mem_preimage,mem_compl_iff,hAB]
    rw [hPre]
    exact hP
  · intro p hp
    have hBP : B p ∈ E := hp
    have he : A (B p) = p := unitBlockChordShift_inverse (S*c) (S*d) p
    obtain ⟨hOrd,hGood⟩ := hG (B p) hBP
    refine ⟨?_,fun t z => ?_⟩
    · apply (congrArg (fun q => q ∈ freeBridgeOrdered n) he).mp
      have hOrder := freeBridgeOrdered_chordShift_preimage (n := n) (unitChord (S*c) (S*d))
      change B p ∈ unitBlockChordShift (unitChord (S*c) (S*d)) ⁻¹' freeBridgeOrdered n
      rwa [hOrder]
    · have hN : (fun i => p i t / S) = fun i => B p i t/S + unitChord c d t := by
        conv_lhs => rw [← he]
        funext i
        change ((B p i+unitChord (S*c) (S*d)) t)/S = _
        rw [ContinuousMap.add_apply,add_div,unitChord_mul_endpoints,mul_div_cancel_left₀ _ hS.ne']
      have hT := hGood t (z-unitChord c d t)
      dsimp only [TallTailApprox]
      rw [hN,tallEmpiricalTail_translate]
      simp only [tallTranslatedProcess_tail]
      rw [show z+ε-unitChord c d t = z-unitChord c d t+ε by ring,
        show z-ε-unitChord c d t = z-unitChord c d t-ε by ring]
      exact hT

/-- The affine shift of any limiting process agrees with the process for
the shifted boundaries along an exact aspect ratio. -/
theorem tallFixedBridgeLimit_translate_unique {L : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {μ ν : UnitTime → Measure ℝ} {c d : ℝ}
    (hm : 1 ≤ m) (hL : L^(3/2:ℝ) = (m:ℝ))
    (hG : AntitoneOn G (Icc 0 (L^(3/2:ℝ)))) (hH : AntitoneOn H (Icc 0 (L^(3/2:ℝ))))
    (hμ : IsTallFixedBridgeLimit L G H μ)
    (hν : IsTallFixedBridgeLimit L (fun r => G r+c) (fun r => H r+d) ν) :
    tallTranslatedProcess μ c d = ν := by
  apply tallReferenceConverges_unique hm hL
    (fun _ hr _ hs h => add_le_add_left (hG hr hs h) _)
    (fun _ hr _ hs h => add_le_add_left (hH hr hs h) _)
  · intro t
    have hM : Measurable (fun x : ℝ => x+unitChord c d t) := measurable_id.add_const _
    rw [tallTranslatedProcess,Measure.map_apply hM MeasurableSet.univ,preimage_univ,hμ.total]
    exact ENNReal.ofReal_ne_top
  · intro t
    rw [hν.total]
    exact ENNReal.ofReal_ne_top
  · exact TallReferenceConverges.translate hμ.converges c d
  · exact hν.converges

end

end AggarwalHuang
