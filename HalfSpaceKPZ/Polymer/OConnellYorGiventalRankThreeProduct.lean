module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeActionTransport

/-! # Product integration coordinates for the finite three-line transition -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem lintegral_finTwo_constant {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    (f : (Fin 2 → A) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z, f z ∂Measure.pi (fun _ : Fin 2 ↦ μ)) = ∫⁻ q : A × A, f ![q.1,q.2] ∂μ.prod μ := by
  have h := (measurePreserving_finTwoArrow μ).symm (MeasurableEquiv.finTwoArrow (α := A))
  have m : Measurable (fun q : A × A ↦ ![q.1,q.2]) :=
    Measurable.of_eval fun i ↦ Fin.cases measurable_fst
      (fun j ↦ Subsingleton.elim j 0 ▸ measurable_snd) i
  have hMap : (μ.prod μ).map (fun q : A × A ↦ ![q.1,q.2]) = Measure.pi (fun _ : Fin 2 ↦ μ) :=
    h.map_eq
  rw [←lintegral_map mf m,hMap]

theorem lintegral_finThree_constant {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    (f : (Fin 3 → A) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z, f z ∂Measure.pi (fun _ : Fin 3 ↦ μ)) =
      ∫⁻ q : A × (A × A), f ![q.1,q.2.1,q.2.2] ∂μ.prod (μ.prod μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ A) 0
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0).symm e
  have hE (q : A × (Fin 2 → A)) : e.symm q = Fin.cons q.1 q.2 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have m (a : A) : Measurable (fun p : Fin 2 → A ↦ f (e.symm (a,p))) :=
    (mf.comp e.symm.measurable).comp measurable_prodMk_left
  have hm : Measurable (fun q : A × (A × A) ↦ f ![q.1,q.2.1,q.2.2]) := mf.comp
    (Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd.fst
      · exact measurable_snd.snd)
  have m' : Measurable (fun q : A × (Fin 2 → A) ↦ f (e.symm q)) :=
    mf.comp e.symm.measurable
  rw [←h.map_eq,lintegral_map mf e.symm.measurable,lintegral_prod _ m'.aemeasurable,
    lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro a
  have hCons (q : A × A) : Fin.cons a (![q.1,q.2] : Fin 2 → A) = ![a,q.1,q.2] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hE,hCons] using lintegral_finTwo_constant μ _ (m a)

private abbrev Driver := C(ℝ≥0,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

theorem lintegral_oyRankThree_input (f : (Fin 2 → ℝ) × (Fin 3 → C(ℝ≥0,ℝ)) → ℝ≥0∞)
    (mf : Measurable f) :
    (∫⁻ z : Fin 2 → ℝ, ∫⁻ p, f (z,p) ∂Measure.pi (fun _ : Fin 3 ↦ brownianPathLaw)) =
      ∫⁻ b : ℝ, ∫⁻ p₂ : C(ℝ≥0,ℝ), ∫⁻ a : ℝ, ∫⁻ p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ), f (![a,b],![p.1,p.2,p₂])
        ∂brownianPathLaw.prod brownianPathLaw ∂volume ∂brownianPathLaw := by
  let Pπ := Measure.pi (fun _ : Fin 3 ↦ P)
  let g (q : ℝ × ℝ) := ∫⁻ p, f (![q.1,q.2],p) ∂Pπ
  have mg : Measurable g := (mf.comp
    (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable.comp measurable_fst).prodMk
      measurable_snd)).lintegral_prod_right'
  have mF : Measurable (fun z : Fin 2 → ℝ ↦ ∫⁻ p, f (z,p) ∂Pπ) :=
    mf.lintegral_prod_right'
  have hZ : (∫⁻ z : Fin 2 → ℝ, ∫⁻ p, f (z,p) ∂Pπ) =
      ∫⁻ q : ℝ × ℝ, g q ∂(volume : Measure ℝ).prod volume :=
    lintegral_finTwo_constant volume _ mF
  rw [hZ,lintegral_prod_symm _ mg.aemeasurable]
  apply lintegral_congr
  intro b
  have hP (a : ℝ) : (∫⁻ p, f (![a,b],p) ∂Pπ) =
      ∫⁻ p₂ : Driver, ∫⁻ p : Driver × Driver, f (![a,b],![p.1,p.2,p₂]) ∂P.prod P ∂P := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Driver) 2
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ P) 2).symm e
    have hE (q : Driver × (Fin 2 → Driver)) : e.symm q = ![q.2 0,q.2 1,q.1] := by
      funext i
      fin_cases i <;> rfl
    have mF' : Measurable (fun p : Driver × (Fin 2 → Driver) ↦ f (![a,b],e.symm p)) :=
      (mf.comp measurable_prodMk_left).comp e.symm.measurable
    have m' : Measurable (fun p : Fin 3 → Driver ↦ f (![a,b],p)) := mf.comp measurable_prodMk_left
    have hMap : (P.prod (Measure.pi (fun _ : Fin 2 ↦ P))).map e.symm = Pπ := h.map_eq
    rw [←hMap,lintegral_map m' e.symm.measurable,lintegral_prod _ mF'.aemeasurable]
    apply lintegral_congr
    intro p₂
    have m'' : Measurable (fun p : Fin 2 → Driver ↦ f (![a,b], e.symm (p₂,p))) :=
      mF'.comp measurable_prodMk_left
    simpa only [hE,Matrix.cons_val_zero,Matrix.cons_val_one] using lintegral_finTwo_constant P _ m''
  change (∫⁻ a : ℝ, ∫⁻ p, f (![a,b],p) ∂Pπ) = _
  simp_rw [hP]
  have m : Measurable (fun q : (ℝ × Driver) × (Driver × Driver) ↦
      f (![q.1.1,b],![q.2.1,q.2.2,q.1.2])) := mf.comp
    ((Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_fst.fst
      · exact measurable_const).prodMk (Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact measurable_snd.fst
        · exact measurable_snd.snd
        · exact measurable_fst.snd))
  have m' : Measurable (fun q : ℝ × Driver ↦ ∫⁻ p : Driver × Driver,
      f (![q.1,b],![p.1,p.2,q.2]) ∂P.prod P) := m.lintegral_prod_right'
  exact lintegral_lintegral_swap m'.aemeasurable

theorem lintegral_oyRankThree_output (f : (Fin 3 → C(ℝ≥0,ℝ)) × (Fin 2 → ℝ) → ℝ≥0∞)
    (mf : Measurable f) :
    (∫⁻ p, ∫⁻ z : Fin 2 → ℝ, f (p,z) ∂volume ∂Measure.pi (fun _ : Fin 3 ↦ brownianPathLaw)) =
      ∫⁻ p₀ : C(ℝ≥0,ℝ), ∫⁻ y₀ : ℝ, ∫⁻ p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ), (∫⁻ y₁ : ℝ,
        f (![p₀,p.1,p.2],![y₀,y₁])) ∂brownianPathLaw.prod brownianPathLaw ∂volume ∂brownianPathLaw := by
  have m : Measurable (fun p : Fin 3 → Driver ↦ ∫⁻ z : Fin 2 → ℝ, f (p,z)) :=
    mf.lintegral_prod_right'
  rw [lintegral_finThree_constant P _ m]
  have mP : Measurable (fun q : Driver × (Driver × Driver) ↦
      ∫⁻ z : Fin 2 → ℝ, f (![q.1,q.2.1,q.2.2],z)) :=
    m.comp (Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd.fst
      · exact measurable_snd.snd)
  rw [lintegral_prod _ mP.aemeasurable]
  apply lintegral_congr
  intro p₀
  have hZ (p : Driver × Driver) : (∫⁻ z : Fin 2 → ℝ, f (![p₀,p.1,p.2],z)) =
      ∫⁻ y₀ : ℝ, ∫⁻ y₁ : ℝ, f (![p₀,p.1,p.2],![y₀,y₁]) := by
    have m' : Measurable (fun z : Fin 2 → ℝ ↦ f (![p₀,p.1,p.2],z)) :=
      mf.comp measurable_prodMk_left
    have m'' : Measurable (fun q : ℝ × ℝ ↦ f (![p₀,p.1,p.2],![q.1,q.2])) :=
      m'.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable
    exact (lintegral_finTwo_constant volume _ m').trans (lintegral_prod _ m''.aemeasurable)
  simp_rw [hZ]
  have mF : Measurable (fun q : ((Driver × Driver) × ℝ) × ℝ ↦
      f (![p₀,q.1.1.1,q.1.1.2],![q.1.2,q.2])) := mf.comp
    ((Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact measurable_fst.fst.fst
      · exact measurable_fst.fst.snd).prodMk (Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact measurable_fst.snd
        · exact measurable_snd))
  have m' : Measurable (fun q : (Driver × Driver) × ℝ ↦ ∫⁻ y₁ : ℝ,
      f (![p₀,q.1.1,q.1.2],![q.2,y₁])) := mF.lintegral_prod_right'
  exact lintegral_lintegral_swap m'.aemeasurable

end HalfSpaceKPZ.Polymer
