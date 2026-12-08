import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# The integral four-functions inequality

Apply the finite inequality to finite sorted samples, then pass to the
integrals by the strong law. Product measures follow by Fubini and
induction over coordinates.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Filter Set
open Finset (range)
open scoped BigOperators Topology ENNReal

noncomputable section

private theorem finite_sample_four_functions (a b c d : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x) (hd : ∀ x, 0 ≤ d x)
    (h : ∀ x y, a x * b y ≤ c (min x y) * d (max x y)) (ω : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, a (ω i)) * (∑ i ∈ range n, b (ω i)) ≤
      (∑ i ∈ range n, c (ω i)) * (∑ i ∈ range n, d (ω i)) := by
  let s : Fin n → ℝ := fun i => ω i
  let σ := Tuple.sort s
  let t := s ∘ σ
  have ht : Monotone t := Tuple.monotone_sort s
  have hMin (i j : Fin n) : t (i ⊓ j) = min (t i) (t j) := by
    rcases le_total i j with hij | hji
    · rw [inf_eq_left.mpr hij, min_eq_left (ht hij)]
    · rw [inf_eq_right.mpr hji, min_eq_right (ht hji)]
  have hMax (i j : Fin n) : t (i ⊔ j) = max (t i) (t j) := by
    rcases le_total i j with hij | hji
    · rw [sup_eq_right.mpr hij, max_eq_right (ht hij)]
    · rw [sup_eq_left.mpr hji, max_eq_left (ht hji)]
  have hFour := four_functions_theorem_univ
    (a ∘ t) (b ∘ t) (c ∘ t) (d ∘ t)
    (fun i => ha (t i)) (fun i => hb (t i)) (fun i => hc (t i)) (fun i => hd (t i))
    (by intro i j; simpa only [Function.comp_apply, hMin, hMax] using h (t i) (t j))
  have heq (f : ℝ → ℝ) : (∑ i : Fin n, (f ∘ t) i) = ∑ i ∈ range n, f (ω i) := by
    change (∑ i : Fin n, (f ∘ s) (σ i)) = _
    rw [Equiv.sum_comp σ (f ∘ s)]
    exact Fin.sum_univ_eq_sum_range (fun i => f (ω i)) n
  simpa only [heq] using hFour

/-- The four-functions inequality on an arbitrary real probability measure. -/
theorem integral_four_functions_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a b c d : ℝ → ℝ) (ham : Measurable a) (hbm : Measurable b)
    (hcm : Measurable c) (hdm : Measurable d)
    (hai : Integrable a ν) (hbi : Integrable b ν) (hci : Integrable c ν) (hdi : Integrable d ν)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x) (hd : ∀ x, 0 ≤ d x)
    (h : ∀ x y, a x * b y ≤ c (min x y) * d (max x y)) :
    (∫ x, a x ∂ν) * (∫ x, b x ∂ν) ≤ (∫ x, c x ∂ν) * (∫ x, d x ∂ν) := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  have lim (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable f ν) :
      ∀ᵐ ω : ℕ → ℝ ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (ω i))/(n : ℝ))
        atTop (𝓝 (∫ x, f x ∂ν)) := by
    let X (i : ℕ) (ω : ℕ → ℝ) := f (ω i)
    have hX (i : ℕ) : Measurable (X i) := hf.comp (measurable_pi_apply i)
    have hp (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ => ω i) P ν :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
    have hXi : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => ν)
      (X := fun _ => f) (fun _ => hf)
    have hIdent (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
      refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
      change P.map (f ∘ fun ω => ω i) = P.map (f ∘ fun ω => ω 0)
      rw [← Measure.map_map hf (hp i).measurable, ← Measure.map_map hf (hp 0).measurable,
        (hp i).map_eq, (hp 0).map_eq]
    have hInt : ∫ ω, X 0 ω ∂P = ∫ x, f x ∂ν := by
      rw [← (hp 0).map_eq, integral_map (hp 0).measurable.aemeasurable hf.aestronglyMeasurable]
    have h := strong_law_ae_real X ((hp 0).integrable_comp_of_integrable hfi)
      (fun _ _ hij => hXi.indepFun hij) hIdent
    rwa [hInt] at h
  have hAll := (lim a ham hai).and ((lim b hbm hbi).and ((lim c hcm hci).and (lim d hdm hdi)))
  obtain ⟨ω, h₁,h₂,h₃,h₄⟩ := hAll.exists
  refine le_of_tendsto_of_tendsto (h₁.mul h₂) (h₃.mul h₄) (Eventually.of_forall fun n => ?_)
  dsimp only
  simp only [div_mul_div_comm]
  exact div_le_div_of_nonneg_right (finite_sample_four_functions a b c d ha hb hc hd h ω n)
    (by positivity)

/-- The four-functions inequality for measurable, bounded, nonnegative tests. -/
def HasIntegralFourFunctions {X : Type*} [MeasurableSpace X] [Lattice X] (μ : Measure X) : Prop :=
  ∀ M : ℝ, ∀ a b c d : X → ℝ,
    Measurable a → Measurable b → Measurable c → Measurable d →
    (∀ x, a x ∈ Icc 0 M) → (∀ x, b x ∈ Icc 0 M) →
    (∀ x, c x ∈ Icc 0 M) → (∀ x, d x ∈ Icc 0 M) →
    (∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) →
    (∫ x, a x ∂μ) * (∫ x, b x ∂μ) ≤ (∫ x, c x ∂μ) * (∫ x, d x ∂μ)

private theorem integrable_of_interval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {M : ℝ} {f : X → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc 0 M) :
    Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable <| Eventually.of_forall fun x =>
    (show ‖f x‖ ≤ M by rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2)

theorem hasIntegralFourFunctions_real (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasIntegralFourFunctions ν := by
  intro M a b c d ha hb hc hd haI hbI hcI hdI h
  exact integral_four_functions_real ν a b c d ha hb hc hd
    (integrable_of_interval ha haI) (integrable_of_interval hb hbI)
    (integrable_of_interval hc hcI) (integrable_of_interval hd hdI)
    (fun x => (haI x).1) (fun x => (hbI x).1) (fun x => (hcI x).1) (fun x => (hdI x).1) h

theorem HasIntegralFourFunctions.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Lattice X] [Lattice Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : HasIntegralFourFunctions μ) (hn : HasIntegralFourFunctions ν) :
    HasIntegralFourFunctions (μ.prod ν) := by
  intro M a b c d ha hb hc hd haI hbI hcI hdI h
  let F (f : X × Y → ℝ) (x : X) := ∫ y, f (x,y) ∂ν
  have hSlice (f : X × Y → ℝ) (hf : Measurable f) (x : X) : Measurable (fun y => f (x,y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hF (f : X × Y → ℝ) (hf : Measurable f) : Measurable (F f) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hI (f : X × Y → ℝ) (hf : Measurable f) (hfi : ∀ z, f z ∈ Icc 0 M) (x : X) :
      F f x ∈ Icc 0 M := by
    refine ⟨integral_nonneg (fun y => (hfi (x,y)).1), ?_⟩
    calc
      _ ≤ ∫ _ : Y, M ∂ν := integral_mono
        (integrable_of_interval (hSlice f hf x) (fun y => hfi (x,y))) (integrable_const M)
        fun y => (hfi (x,y)).2
      _ = M := by simp
  rw [integral_prod a (integrable_of_interval ha haI), integral_prod b (integrable_of_interval hb hbI),
    integral_prod c (integrable_of_interval hc hcI), integral_prod d (integrable_of_interval hd hdI)]
  refine hm M (F a) (F b) (F c) (F d) (hF a ha) (hF b hb) (hF c hc) (hF d hd)
    (hI a ha haI) (hI b hb hbI) (hI c hc hcI) (hI d hd hdI) ?_
  intro x x'
  exact hn M (fun y => a (x,y)) (fun y => b (x',y))
    (fun y => c (x ⊓ x',y)) (fun y => d (x ⊔ x',y))
      (hSlice a ha _) (hSlice b hb _) (hSlice c hc _) (hSlice d hd _)
      (fun y => haI (x,y)) (fun y => hbI (x',y)) (fun y => hcI (x ⊓ x',y))
      (fun y => hdI (x ⊔ x',y)) (fun y y' => h (x,y) (x',y'))

theorem HasIntegralFourFunctions.map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Lattice X] [Lattice Y] {μ : Measure X} (hμ : HasIntegralFourFunctions μ)
    (p : LatticeHom X Y) (hp : Measurable p) : HasIntegralFourFunctions (μ.map p) := by
  intro M a b c d ha hb hc hd haI hbI hcI hdI h
  rw [integral_map hp.aemeasurable ha.aestronglyMeasurable,
    integral_map hp.aemeasurable hb.aestronglyMeasurable,
    integral_map hp.aemeasurable hc.aestronglyMeasurable,
    integral_map hp.aemeasurable hd.aestronglyMeasurable]
  refine hμ M (a ∘ p) (b ∘ p) (c ∘ p) (d ∘ p) (ha.comp hp) (hb.comp hp) (hc.comp hp) (hd.comp hp)
    (fun x => haI (p x)) (fun x => hbI (p x)) (fun x => hcI (p x)) (fun x => hdI (p x)) ?_
  intro x y
  change a (p x) * b (p y) ≤ c (p (x ⊓ y)) * d (p (x ⊔ y))
  have hi : p (x ⊓ y) = p x ⊓ p y := p.map_inf' x y
  have hs : p (x ⊔ y) = p x ⊔ p y := p.map_sup' x y
  rw [hi, hs]
  exact h (p x) (p y)

theorem hasIntegralFourFunctions_pi_fin_real {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    HasIntegralFourFunctions (Measure.pi μ) := by
  induction n with
  | zero =>
    intro M a b c d ha hb hc hd haI hbI hcI hdI h
    let x : Fin 0 → ℝ := Fin.elim0
    have hconst (f : (Fin 0 → ℝ) → ℝ) : f = fun _ => f x :=
      funext fun y => congrArg f (Subsingleton.elim y x)
    rw [hconst a, hconst b, hconst c, hconst d]
    simpa using h x x
  | succ n ih =>
    have h := (hasIntegralFourFunctions_real (μ 0)).prod (ih (fun i => μ i.succ))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have he := ((measurePreserving_piFinSuccAbove μ 0).symm).map_eq
    simp only [Fin.zero_succAbove] at he
    rw [← he]
    let p : LatticeHom (ℝ × (Fin n → ℝ)) (Fin (n+1) → ℝ) :=
      { toFun := e
        map_inf' := by
          intro u v
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;>
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        map_sup' := by
          intro u v
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;>
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply] }
    exact h.map p e.measurable

set_option maxHeartbeats 1000000 in
theorem hasIntegralFourFunctions_pi_real {I : Type*} [Fintype I] (ν : I → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] : HasIntegralFourFunctions (Measure.pi ν) := by
  let e := Fintype.equivFin I
  let p : LatticeHom (Fin (Fintype.card I) → ℝ) (I → ℝ) :=
    { toFun := fun f i => f (e i)
      map_inf' := fun _ _ => rfl
      map_sup' := fun _ _ => rfl }
  have h := (measurePreserving_piCongrLeft (fun i => ν (e.symm i)) e).symm.map_eq
  have hp : (Measure.pi (fun i => ν (e.symm i))).map p = Measure.pi ν := by
    simpa only [e.symm_apply_apply] using! h
  rw [← hp]
  exact (hasIntegralFourFunctions_pi_fin_real _).map p
    (Measurable.of_eval fun i => measurable_pi_apply (e i))

private def boxProb (R : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ) (Icc (-R) R))⁻¹ • (volume : Measure ℝ).restrict (Icc (-R) R)

private theorem boxVolume_pos {R : ℝ} (hR : 0 < R) : 0 < (volume : Measure ℝ) (Icc (-R) R) := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (neg_lt_self hR))

private theorem boxVolume_ne_top (R : ℝ) : (volume : Measure ℝ) (Icc (-R) R) ≠ ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private theorem boxProb_isProbability {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (boxProb R) := by
  constructor
  rw [boxProb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (boxVolume_pos hR).ne' (boxVolume_ne_top R)]

private theorem boxProb_pi {I : Type*} [Fintype I] {R : ℝ} (hR : 0 < R) :
    Measure.pi (fun _ : I => boxProb R) =
      (((volume : Measure ℝ) (Icc (-R) R))⁻¹) ^ Fintype.card I •
        (volume : Measure (I → ℝ)).restrict (univ.pi fun _ : I => Icc (-R) R) := by
  haveI := boxProb_isProbability hR
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hS : (univ.pi s : Set (I → ℝ)) ∩ (univ.pi fun _ : I => Icc (-R) R) =
      univ.pi (fun i => s i ∩ Icc (-R) R) := by
    ext x
    simp only [mem_inter_iff, mem_univ_pi]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [hS]
  change _ • (Measure.pi (fun _ : I => (volume : Measure ℝ))) _ = _
  rw [Measure.pi_pi]
  simp only [boxProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The integral four-functions inequality on a finite-dimensional Lebesgue
space. The boundedness assumption is global and each test is integrable. -/
theorem integral_four_functions_volume {I : Type*} [Fintype I] {M : ℝ}
    (a b c d : (I → ℝ) → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d)
    (hai : Integrable a) (hbi : Integrable b) (hci : Integrable c) (hdi : Integrable d)
    (haI : ∀ x, a x ∈ Icc 0 M) (hbI : ∀ x, b x ∈ Icc 0 M)
    (hcI : ∀ x, c x ∈ Icc 0 M) (hdI : ∀ x, d x ∈ Icc 0 M)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫ x, a x) * (∫ x, b x) ≤ (∫ x, c x) * (∫ x, d x) := by
  let B (n : ℕ) : Set (I → ℝ) := univ.pi fun _ : I => Icc (-(n+1 : ℝ)) (n+1)
  have hMono : Monotone B := by
    intro n m hnm x hx i hi
    have h : (n : ℝ) + 1 ≤ m + 1 := add_le_add_left (by exact_mod_cast hnm) 1
    exact ⟨(neg_le_neg h).trans (hx i hi).1, (hx i hi).2.trans h⟩
  have hMeas (n : ℕ) : MeasurableSet (B n) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB : ⋃ n, B n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.mpr ⟨n, fun i _ => ?_⟩
    have hxi := (norm_le_pi_norm x i).trans hn.le
    rw [Real.norm_eq_abs] at hxi
    have hxi' := abs_le.mp hxi
    exact ⟨by linarith only [hxi'.1], by linarith only [hxi'.2]⟩
  have hLim (f : (I → ℝ) → ℝ) (hfi : Integrable f) :
      Tendsto (fun n => ∫ x in B n, f x) atTop (𝓝 (∫ x, f x)) := by
    have hfi' : IntegrableOn f (⋃ n, B n) := hfi.integrableOn
    simpa only [hB, Measure.restrict_univ] using tendsto_setIntegral_of_monotone hMeas hMono hfi'
  apply le_of_tendsto_of_tendsto ((hLim a hai).mul (hLim b hbi)) ((hLim c hci).mul (hLim d hdi))
  apply Eventually.of_forall
  intro n
  let R : ℝ := n+1
  have hR : 0 < R := by dsimp only [R]; positivity
  haveI := boxProb_isProbability hR
  have h' := hasIntegralFourFunctions_pi_real (fun _ : I => boxProb R)
    M a b c d ha hb hc hd haI hbI hcI hdI h
  rw [boxProb_pi hR] at h'
  simp only [integral_smul_measure, smul_eq_mul] at h'
  let q := ((((volume : Measure ℝ) (Icc (-R) R))⁻¹) ^ Fintype.card I).toReal
  have hq : 0 < q := by
    unfold q
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
    exact pow_pos (inv_pos.mpr (ENNReal.toReal_pos (boxVolume_pos hR).ne' (boxVolume_ne_top _))) _
  change (q * ∫ x in B n, a x) * (q * ∫ x in B n, b x) ≤
    (q * ∫ x in B n, c x) * (q * ∫ x in B n, d x) at h'
  have hr (u v : ℝ) : (q*u)*(q*v) = q^2*(u*v) := by ring
  rw [hr, hr] at h'
  exact le_of_mul_le_mul_left h' (sq_pos_of_pos hq)

private theorem measurePreserving_uncurry_real (I J : Type*) [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm volume volume := by
  let e := MeasurableEquiv.curry I J ℝ
  refine ⟨e.symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' univ.pi s = univ.pi (fun i : I => univ.pi (fun j : J => s (i,j))) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.coe_curry_symm, Function.uncurry]
    grind
  rw [he]
  change (Measure.pi (fun _ : I => Measure.pi (fun _ : J => (volume : Measure ℝ)))) _ = _
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun z : I × J => (volume : Measure ℝ) (s z))).symm

/-- The same inequality written for arrays indexed by two finite types. -/
theorem integral_four_functions_volume_array {I J : Type*} [Fintype I] [Fintype J] {M : ℝ}
    (a b c d : (I → J → ℝ) → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d)
    (hai : Integrable a) (hbi : Integrable b) (hci : Integrable c) (hdi : Integrable d)
    (haI : ∀ x, a x ∈ Icc 0 M) (hbI : ∀ x, b x ∈ Icc 0 M)
    (hcI : ∀ x, c x ∈ Icc 0 M) (hdI : ∀ x, d x ∈ Icc 0 M)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    (∫ x, a x) * (∫ x, b x) ≤ (∫ x, c x) * (∫ x, d x) := by
  let e := MeasurableEquiv.curry I J ℝ
  have H : MeasurePreserving e volume volume :=
    (measurePreserving_uncurry_real I J).symm e.symm
  have h' := integral_four_functions_volume (a ∘ e) (b ∘ e) (c ∘ e) (d ∘ e)
    (ha.comp e.measurable) (hb.comp e.measurable) (hc.comp e.measurable) (hd.comp e.measurable)
    (H.integrable_comp_of_integrable hai) (H.integrable_comp_of_integrable hbi)
    (H.integrable_comp_of_integrable hci) (H.integrable_comp_of_integrable hdi)
    (fun v => haI (e v)) (fun v => hbI (e v)) (fun v => hcI (e v)) (fun v => hdI (e v))
    (fun x y => h (e x) (e y))
  change (∫ x, a (e x)) * (∫ x, b (e x)) ≤ (∫ x, c (e x)) * (∫ x, d (e x)) at h'
  rwa [H.integral_comp' a, H.integral_comp' b, H.integral_comp' c, H.integral_comp' d] at h'

end

end AggarwalHuang
