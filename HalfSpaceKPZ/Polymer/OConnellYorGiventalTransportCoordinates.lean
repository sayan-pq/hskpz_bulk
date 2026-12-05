module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTransportProduct

/-! # Unpairing the lower endpoints and Brownian drivers -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem measurePreserving_pi_zip {ι A B : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (fun q : (ι → A) × (ι → B) ↦ (fun i ↦ (q.1 i,q.2 i)))
      ((Measure.pi (fun _ : ι ↦ μ)).prod (Measure.pi (fun _ : ι ↦ ν)))
      (Measure.pi (fun _ : ι ↦ μ.prod ν)) := by
  let Z (q : (ι → A) × (ι → B)) (i : ι) := (q.1 i,q.2 i)
  have mZ : Measurable Z := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mZ,Eq.symm ?_⟩
  let C : Set (Set (A × B)) := image2 (· ×ˢ ·) {s | MeasurableSet s} {s | MeasurableSet s}
  apply Measure.pi_eq_generateFrom (C := fun _ ↦ C)
    (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
    (fun _ ↦ μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn)
  intro s hs
  choose U mU V mV hUV using hs
  have hPre : Z ⁻¹' pi univ s = (pi univ U) ×ˢ (pi univ V) := by
    ext q
    simp only [preimage,mem_ofPred_eq,mem_univ_pi,mem_prod,←hUV,Z,forall_and]
  have mS (i : ι) : MeasurableSet (s i) := by
    rw [←hUV i]
    exact (mU i).prod (mV i)
  rw [Measure.map_apply mZ (MeasurableSet.pi countable_univ fun i _ ↦ mS i),hPre,
    Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [←hUV i,Measure.prod_prod]

theorem lintegral_finSnoc {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ] (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p, f p ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) =
      ∫⁻ p, (∫⁻ a, f (Fin.snoc p a) ∂μ) ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) (Fin.last n)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) (Fin.last n)).symm e
  have hE (p : A × (Fin n → A)) : e.symm p = Fin.snoc p.2 p.1 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_last']
  have m : Measurable (fun p : A × (Fin n → A) ↦ f (e.symm p)) := mf.comp e.symm.measurable
  rw [←h.map_eq,lintegral_map mf e.symm.measurable,lintegral_prod_symm _ m.aemeasurable]
  simp_rw [hE]

private abbrev Driver := C(ℝ≥0,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

theorem lintegral_oyGivental_unpair_initial (n : ℕ)
    (f : C(ℝ≥0,ℝ) × (Fin n → ℝ × C(ℝ≥0,ℝ)) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p : C(ℝ≥0,ℝ), (∫⁻ q, f (p,q) ∂Measure.pi
        (fun _ : Fin n ↦ (volume : Measure ℝ).prod brownianPathLaw)) ∂brownianPathLaw) =
      ∫⁻ z : Fin n → ℝ, (∫⁻ p : Fin (n+1) → C(ℝ≥0,ℝ), f (p 0,fun i ↦ (z i,p i.succ))
        ∂Measure.pi (fun _ ↦ brownianPathLaw)) := by
  let Z (q : (Fin n → ℝ) × (Fin n → Driver)) (i : Fin n) := (q.1 i,q.2 i)
  have hZ : MeasurePreserving Z
      ((volume : Measure (Fin n → ℝ)).prod (Measure.pi (fun _ : Fin n ↦ P)))
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).prod P)) :=
    measurePreserving_pi_zip _ _
  have hL (p : Driver) :
      (∫⁻ q, f (p,q) ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).prod P)) =
        ∫⁻ z : Fin n → ℝ, (∫⁻ r, f (p,Z (z,r)) ∂Measure.pi (fun _ : Fin n ↦ P)) := by
    have m : Measurable (fun q : Fin n → ℝ × Driver ↦ f (p,q)) :=
      mf.comp (measurable_prodMk_left (x := p))
    have m' : Measurable (fun q : (Fin n → ℝ) × (Fin n → Driver) ↦ f (p,Z q)) :=
      m.comp hZ.measurable
    rw [←hZ.map_eq,lintegral_map m hZ.measurable,lintegral_prod _ m'.aemeasurable]
  simp_rw [hL]
  have m : Measurable (fun q : (Driver × (Fin n → ℝ)) × (Fin n → Driver) ↦ f (q.1.1,Z (q.1.2,q.2))) :=
    mf.comp (measurable_fst.fst.prodMk (hZ.measurable.comp (measurable_fst.snd.prodMk measurable_snd)))
  have mi : Measurable (fun q : Driver × (Fin n → ℝ) ↦ ∫⁻ r, f (q.1,Z (q.2,r))
      ∂Measure.pi (fun _ : Fin n ↦ P)) := m.lintegral_prod_right'
  have hSwap :
      (∫⁻ p, ∫⁻ z : Fin n → ℝ, (∫⁻ r, f (p,Z (z,r)) ∂Measure.pi (fun _ : Fin n ↦ P)) ∂volume ∂P) =
      ∫⁻ z : Fin n → ℝ, (∫⁻ p, (∫⁻ r, f (p,Z (z,r)) ∂Measure.pi (fun _ : Fin n ↦ P)) ∂P) :=
    lintegral_lintegral_swap mi.aemeasurable
  rw [hSwap]
  apply lintegral_congr
  intro z
  have mF : Measurable (fun p : Fin (n+1) → Driver ↦ f (p 0,fun i ↦ (z i,p i.succ))) := mf.comp
    ((measurable_pi_apply 0).prodMk (Measurable.of_eval fun i ↦
      measurable_const.prodMk (measurable_pi_apply i.succ)))
  symm
  simpa only [Fin.cons_zero,Fin.cons_succ,Z] using lintegral_finCons P n _ mF

theorem lintegral_oyGivental_unpair_terminal (n : ℕ)
    (f : (Fin n → C(ℝ≥0,ℝ) × ℝ) × C(ℝ≥0,ℝ) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ q, (∫⁻ a : C(ℝ≥0,ℝ), f (q,a) ∂brownianPathLaw)
      ∂Measure.pi (fun _ : Fin n ↦ brownianPathLaw.prod (volume : Measure ℝ))) =
      ∫⁻ p : Fin (n+1) → C(ℝ≥0,ℝ), (∫⁻ z : Fin n → ℝ, f ((fun i ↦ (p i.castSucc,z i)),p (Fin.last n)))
        ∂Measure.pi (fun _ ↦ brownianPathLaw) := by
  let Z (q : (Fin n → Driver) × (Fin n → ℝ)) (i : Fin n) := (q.1 i,q.2 i)
  have hZ : MeasurePreserving Z
      ((Measure.pi (fun _ : Fin n ↦ P)).prod (volume : Measure (Fin n → ℝ)))
      (Measure.pi (fun _ : Fin n ↦ P.prod (volume : Measure ℝ))) :=
    measurePreserving_pi_zip _ _
  let g (q : Fin n → Driver × ℝ) := ∫⁻ a : Driver, f (q,a) ∂P
  have mg : Measurable g := mf.lintegral_prod_right'
  have mg' : Measurable (fun q : (Fin n → Driver) × (Fin n → ℝ) ↦ g (Z q)) :=
    mg.comp hZ.measurable
  change (∫⁻ q, g q ∂Measure.pi (fun _ : Fin n ↦ P.prod (volume : Measure ℝ))) = _
  rw [←hZ.map_eq,lintegral_map mg hZ.measurable,lintegral_prod _ mg'.aemeasurable]
  have mF : Measurable (fun p : Fin (n+1) → Driver ↦ ∫⁻ z : Fin n → ℝ,
      f ((fun i ↦ (p i.castSucc,z i)),p (Fin.last n))) :=
    (show Measurable (fun q : (Fin (n+1) → Driver) × (Fin n → ℝ) ↦
      f ((fun i ↦ (q.1 i.castSucc,q.2 i)),q.1 (Fin.last n))) from mf.comp
      ((Measurable.of_eval fun i ↦ ((measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)).prodMk
          ((measurable_pi_apply (Fin.last n)).comp measurable_fst))).lintegral_prod_right'
  rw [lintegral_finSnoc P n _ mF]
  apply lintegral_congr
  intro r
  simp_rw [Fin.snoc_castSucc,Fin.snoc_last]
  have m : Measurable (fun q : (Fin n → ℝ) × Driver ↦ f (Z (r,q.1),q.2)) :=
    mf.comp ((hZ.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  exact lintegral_lintegral_swap m.aemeasurable

end HalfSpaceKPZ.Polymer
