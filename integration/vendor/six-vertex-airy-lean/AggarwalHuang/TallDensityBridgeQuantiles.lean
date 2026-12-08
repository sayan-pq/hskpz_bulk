import AggarwalHuang.BridgeQuantileCoupling
import AggarwalHuang.TallDensitySnapshotTransfer

/-!
# From bridge quantile brackets to the density event

The top-tail restriction gives a density witness for the exact
retained number of paths. The statement applies directly to any
reattachment of the sampled bridge block to its exterior.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem finiteBridgeQuantileEvent_mono_error {b n : ℕ} {τ : UnitTime} {s e e' : ℝ}
    {γ : ℤ → EReal} {p : ℕ → ℕ} (he : e ≤ e') :
    finiteBridgeQuantileEvent b n τ s γ p e ⊆ finiteBridgeQuantileEvent b n τ s γ p e' := by
  rintro X ⟨hLo,hHi⟩
  have hE : (e:EReal) ≤ (e':EReal) := EReal.coe_le_coe_iff.mpr he
  constructor
  · intro i hi
    exact (EReal.sub_le_sub le_rfl hE).trans (hLo i hi)
  · intro i hi
    exact (hHi i hi).trans (add_le_add_right hE _)

/-- A bridge rank-band event supplies the exact density witness after
reattachment and normalization to the paper's spatial scale. -/
theorem tallDensityAt_of_unitBridgeQuantileEvent
    {k N n m b : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hnm : n < m) (hnb : n ≤ b+1)
    {L t β R D s : ℝ} (hD : 1 ≤ D) (hR : D*(3*D)^(3/4:ℝ) ≤ R)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ}
    (hμ : μ=volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hMass : μ.real univ=(m:ℝ)/(k:ℝ))
    (hInt : Integrable ρ) (hSupp : ∀ x ∉ Icc (-R*L) (R*L^(3/4:ℝ)), ρ x=0)
    (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ D*(max 1 (-x))^(3/4:ℝ))
    (hRank : ((-D*(((n+1:ℕ):ℝ)/(k:ℝ))^(2/3:ℝ)-D:ℝ):EReal) ≤
      finiteClassicalLocation μ m (n+1:ℕ))
    {F : Block b → Ensemble} {τ : UnitTime}
    (hEval : ∀ (X : Block b) (i : Fin (b+1)), i.val < n →
      F X i.val (t*onScaleTime k)/onScaleTime k^2=s*X i τ)
    {X : Block b}
    (hX : X ∈ finiteBridgeQuantileEvent b n τ s (finiteClassicalLocation μ m)
      (fun j => ⌈R*Real.log (N:ℝ)*max (Real.sqrt ((j:ℝ)+1)) (Real.sqrt (k:ℝ))⌉₊)
      (R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ))) :
    F X ∈ tallDensityAt k N n L t β R := by
  apply tallDensityAt_of_raw_rankQuantiles hk hkn hnm hD hR hμ hMass hInt hSupp hρ hRank
  intro j hj p e x
  let i : Fin (b+1) := ⟨j,hj.trans_le hnb⟩
  have hLo := hX.1 i hj
  have hHi := hX.2 i hj
  rw [← hEval X i hj] at hLo hHi
  exact ⟨hLo,hHi⟩

/-- The density failure is bounded by the measurable quantile-band
failure, including for an exterior-dependent reattachment map. -/
theorem measure_tallDensityAt_failure_of_unitBridgeQuantiles
    {k N n m b : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hnm : n < m) (hnb : n ≤ b+1)
    {L t β R D s e : ℝ} (hD : 1 ≤ D) (hR : D*(3*D)^(3/4:ℝ) ≤ R)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ}
    (hμ : μ=volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hMass : μ.real univ=(m:ℝ)/(k:ℝ))
    (hInt : Integrable ρ) (hSupp : ∀ x ∉ Icc (-R*L) (R*L^(3/4:ℝ)), ρ x=0)
    (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ D*(max 1 (-x))^(3/4:ℝ))
    (hRank : ((-D*(((n+1:ℕ):ℝ)/(k:ℝ))^(2/3:ℝ)-D:ℝ):EReal) ≤
      finiteClassicalLocation μ m (n+1:ℕ))
    {F : Block b → Ensemble} {τ : UnitTime}
    (hEval : ∀ (X : Block b) (i : Fin (b+1)), i.val < n →
      F X i.val (t*onScaleTime k)/onScaleTime k^2=s*X i τ)
    (he : e ≤ R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ)) (ν : Measure (Block b)) :
    ν (F ⁻¹' tallDensityAt k N n L t β R)ᶜ ≤
      ν (finiteBridgeQuantileEvent b n τ s (finiteClassicalLocation μ m)
        (fun j => ⌈R*Real.log (N:ℝ)*max (Real.sqrt ((j:ℝ)+1)) (Real.sqrt (k:ℝ))⌉₊) e)ᶜ := by
  apply measure_mono
  exact compl_subset_compl.mpr fun X hX =>
    tallDensityAt_of_unitBridgeQuantileEvent hk hkn hnm hnb hD hR hμ hMass hInt hSupp hρ hRank hEval
      (finiteBridgeQuantileEvent_mono_error he hX)

end
end AggarwalHuang
