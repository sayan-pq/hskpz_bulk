module

public import HalfSpaceKPZ.Polymer.TropicalChronologicalLimit
public import HalfSpaceKPZ.Polymer.TropicalMelonContinuousMap
public import HalfSpaceKPZ.Polymer.TropicalIntegralDysonStaircase

/-! # Arbitrary-width chronological native melon paths and their Brownian limit -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Read the active path coordinates by their natural-number indices. -/
@[expose] def tropicalDriverLineSequence {d : ℕ} (f : C(Fin (d+1) × ℝ,ℝ)) (j : ℕ) : C(ℝ,ℝ) :=
  if h : j<d+1 then f.comp ⟨fun t ↦ (⟨j,h⟩,t),continuous_const.prodMk continuous_id⟩ else 0

private theorem continuous_tropicalDriverLineSequence (d : ℕ) :
    Continuous (tropicalDriverLineSequence (d := d)) := by
  apply continuous_pi
  intro j
  unfold tropicalDriverLineSequence
  split
  · exact ContinuousMap.continuous_precomp _
  · exact continuous_const

/-- Repack the native tropical melon on the active lines. -/
@[expose] def tropicalNativeMelonPath (d : ℕ) (f : C(Fin (d+1) × ℝ,ℝ)) :
    C(Fin (d+1) × ℝ,ℝ) :=
  ⟨fun p ↦ lineEnsembleTropicalMelon (tropicalDriverLineSequence f) 0 d 0 p.1.val p.2,by
    rw [continuous_prod_of_discrete_left]
    intro i
    exact (lineEnsembleTropicalMelon (tropicalDriverLineSequence f) 0 d 0 i.val).continuous⟩

theorem continuous_tropicalNativeMelonPath (d : ℕ) : Continuous (tropicalNativeMelonPath d) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let G (f : C(Fin (d+1) × ℝ,ℝ)) := lineEnsembleTropicalMelon (tropicalDriverLineSequence f) 0 d 0
  have hG : Continuous G := (continuous_lineEnsembleTropicalMelon 0 0 d).comp
    (continuous_tropicalDriverLineSequence d)
  change Continuous (fun p : C(Fin (d+1) × ℝ,ℝ) × (Fin (d+1) × ℝ) ↦ G p.1 p.2.1.val p.2.2)
  have hF : Continuous (fun p : Fin (d+1) × (C(Fin (d+1) × ℝ,ℝ) × ℝ) ↦ G p.2.1 p.1.val p.2.2) := by
    rw [continuous_prod_of_discrete_left]
    intro i
    exact continuous_eval.comp (((continuous_apply i.val).comp (hG.comp continuous_fst)).prodMk continuous_snd)
  exact hF.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

private theorem lineEnsembleTropicalPitmanSequence_congr_active
    {f g : ℕ → C(ℝ,ℝ)} {n : ℕ} (hfg : ∀ i<n, f i=g i) (a : ℝ) (order : List ℕ)
    (hOrder : ∀ i∈order, i+1<n) (j : ℕ) (hj : j<n) :
    lineEnsembleTropicalPitmanSequence f a order j = lineEnsembleTropicalPitmanSequence g a order j := by
  induction order generalizing f g with
  | nil => exact hfg j hj
  | cons i order ih =>
    have hi := hOrder i List.mem_cons_self
    have hStep (k : ℕ) (hk : k<n) :
        lineEnsembleTropicalPitmanPair f i a k = lineEnsembleTropicalPitmanPair g i a k := by
      ext t
      simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,hfg k hk,hfg (i+1) hi,hfg i (by omega)]
    exact ih hStep (fun k hk ↦ hOrder k (List.mem_cons_of_mem _ hk))

/-- The melon on a finite block depends only on its active input paths. -/
theorem lineEnsembleTropicalMelon_congr_active {f g : ℕ → C(ℝ,ℝ)} (d : ℕ) (a : ℝ)
    (hfg : ∀ i<d+1, f i=g i) (j : Fin (d+1)) :
    lineEnsembleTropicalMelon f 0 d a j.val = lineEnsembleTropicalMelon g 0 d a j.val := by
  apply lineEnsembleTropicalPitmanSequence_congr_active hfg a _ _ _ j.isLt
  intro i hi
  have h := (mem_lineEnsembleTropicalMelonOrder 0 d i hi).2
  omega

/-- Before centering, the native melon at a physical edge is the upper row
after actual insertion of the chronological prefix. Empty bins are
included via the continuous nondecreasing clock. -/
theorem lineEnsembleTropicalMelon_chronological_edge {d N m : ℕ} (hN : 0<N)
    (ω : ℕ → TropicalWord d) (k : Fin (m+1)) (i : Fin (d+1)) :
    lineEnsembleTropicalMelon (tropicalChronologicalDriver N m ω) 0 d 0 i.val
        (tropicalMicroEdge N k.val) =
      (((IntegralTropicalTriangle.zero (d+1)).insertWord (tropicalChronologicalLetters ω k.val)).upper i.val:ℝ) := by
  let w := tropicalChronologicalWord ω m
  let φ := tropicalChronologicalClock N m ω
  have hφ := monotone_tropicalChronologicalClock hN m ω
  have h₀ : φ 0=0 := by
    simpa [φ,tropicalMicroEdge,tropicalChronologicalLetters] using tropicalChronologicalClock_edge hN ω (0:Fin (m+1))
  let L := (tropicalChronologicalLetters ω k.val).length
  obtain ⟨hLen,hWord⟩ := tropicalChronologicalWord_prefix ω (show k.val≤m by omega)
  have hWord' : List.ofFn (fun j : Fin L ↦ tropicalWordLetter w j.val) =
      tropicalChronologicalLetters ω k.val := by
    rw [← hWord]
    congr 1
    funext j
    exact dite_eq_left (j.isLt.trans_le hLen)
  have hStep (l j : ℕ) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      tropicalWordDriver w j (0+l+u) = tropicalWordDriver w j (0+l)+(if j=(tropicalWordLetter w l).val then u else 0) := by
    simp only [zero_add]
    linarith only [tropicalWordDriver_unitStep w l j hu]
  change lineEnsembleTropicalMelon (fun j ↦ (tropicalWordDriver w j).comp φ) 0 d 0 i.val
    (tropicalMicroEdge N k.val) = _
  rw [lineEnsembleTropicalMelon_comp _ _ _ _ _ hφ,h₀,ContinuousMap.comp_apply]
  rw [show φ (tropicalMicroEdge N k.val)=(L:ℝ) from tropicalChronologicalClock_edge hN ω k]
  have h := IntegralTropicalTriangle.lineEnsembleTropicalMelon_eq_readWord d (tropicalWordDriver w) 0
    (tropicalWordLetter w) (tropicalWordDriver_zero w) hStep L i
  rw [zero_add,← IntegralTropicalTriangle.insertWord_ofFn_eq_readWord,hWord'] at h
  exact h

/-- The centered packed native melon at a bin edge is exactly the scaled
integral upper row after inserting the observed prefix. -/
theorem tropicalNativeMelonPath_chronological_edge {d N m : ℕ} (hN : 0<N)
    (ω : ℕ → TropicalWord d) (k : Fin (m+1)) (i : Fin (d+1)) :
    tropicalNativeMelonPath d (tropicalCenteredChronologicalDriver N m ω) (i,tropicalMicroEdge N k.val) =
      ((((IntegralTropicalTriangle.zero (d+1)).insertWord (tropicalChronologicalLetters ω k.val)).upper i.val:ℝ)
        -(k.val:ℝ))/Real.sqrt N := by
  let c : ℝ := (Real.sqrt (N:ℝ))⁻¹
  let D : C(ℝ,ℝ) := ⟨fun s ↦ -(N:ℝ)*max 0 s/Real.sqrt N,by fun_prop⟩
  let f := tropicalChronologicalDriver N m ω
  have hAct (j : ℕ) (hj : j<d+1) :
      tropicalDriverLineSequence (tropicalCenteredChronologicalDriver N m ω) j = c • f j+D := by
    ext t
    simp only [tropicalDriverLineSequence,dite_eq_left hj,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      tropicalCenteredChronologicalDriver,add_apply,smul_apply,smul_eq_mul,c,D,f]
    ring
  have hSame := lineEnsembleTropicalMelon_congr_active d 0 hAct i
  change lineEnsembleTropicalMelon (tropicalDriverLineSequence (tropicalCenteredChronologicalDriver N m ω)) 0 d 0 i.val
    (tropicalMicroEdge N k.val) = _
  rw [hSame,lineEnsembleTropicalMelon_affine _ _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) D]
  simp only [add_apply,smul_apply,smul_eq_mul,D,ContinuousMap.coe_mk,f]
  rw [lineEnsembleTropicalMelon_chronological_edge hN]
  have hEdge : 0≤tropicalMicroEdge N k.val := by unfold tropicalMicroEdge; positivity
  rw [max_eq_right hEdge]
  unfold tropicalMicroEdge
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show -(N:ℝ)*((k.val:ℝ)/N)=-(k.val:ℝ) by field_simp]
  ring

/-- The exact sampled chronological melon probability law. -/
@[expose] def tropicalChronologicalMelonLaw (d N m : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  ((tropicalPoissonClockLaw d).map (tropicalCenteredChronologicalDriver N m)).map (tropicalNativeMelonPath d)

/-- The actual native melon of independent Brownian paths. -/
@[expose] def tropicalBrownianMelonLaw (d : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  (brownianRankedDriverLaw d).map (tropicalNativeMelonPath d)

/-- At every finite width the chronological integral melon, at diffusive
scale, converges to the native Brownian melon in compact-open topology. -/
theorem tendsto_tropicalChronologicalMelonLaw (d : ℕ) {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R<m N) :
    Tendsto (fun N ↦ tropicalChronologicalMelonLaw d N (m N)) atTop (𝓝 (tropicalBrownianMelonLaw d)) :=
  (ProbabilityMeasure.continuous_map (continuous_tropicalNativeMelonPath d)).continuousAt.tendsto.comp
    (tendsto_tropicalCenteredChronologicalDriver d hm)

end HalfSpaceKPZ.Polymer
