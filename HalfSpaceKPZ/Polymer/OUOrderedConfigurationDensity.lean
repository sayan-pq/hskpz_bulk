module

public import HalfSpaceKPZ.Polymer.OUConfigurationOrderedIncrement
public import HalfSpaceKPZ.Polymer.HermiteOUPathDensity
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathMarkov
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckOrderedBridgeDensity
import Mathlib.Data.Finite.Perm

/-! # Sorting labelled OU configurations into one strict chamber -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

variable {n : ℕ}

/-- Sort the coordinates in ascending order, reversing the ranked display order. -/
@[expose] def ascendingConfiguration (x : Fin n → ℝ) : Fin n → ℝ := orderedConfiguration x ∘ Fin.revPerm

theorem measurable_ascendingConfiguration : Measurable (ascendingConfiguration (n := n)) :=
  Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_orderedConfiguration

private theorem monotone_ascendingConfiguration (x : Fin n → ℝ) : Monotone (ascendingConfiguration x) := by
  intro i j hij
  exact antitone_orderedConfiguration x (Fin.rev_le_rev.mpr hij)

theorem ascendingConfiguration_eq_permute (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ascendingConfiguration x = x ∘ σ :=
  ⟨Tuple.sortDesc x * Fin.revPerm,rfl⟩

private theorem strictMono_ascendingConfiguration {x : Fin n → ℝ} (hx : Function.Injective x) :
    StrictMono (ascendingConfiguration x) := by
  obtain ⟨σ,hσ⟩ := ascendingConfiguration_eq_permute x
  exact (monotone_ascendingConfiguration x).strictMono_iff_injective.mpr (hσ ▸ hx.comp σ.injective)

private theorem ascendingConfiguration_eq_self {x : Fin n → ℝ} (hx : StrictMono x) :
    ascendingConfiguration x = x := by
  obtain ⟨σ,hσ⟩ := ascendingConfiguration_eq_permute x
  have hs : StrictMono σ := by
    intro i j hij
    by_contra! hc
    have h := strictMono_ascendingConfiguration hx.injective hij
    rw [hσ] at h
    exact (not_lt_of_ge (hx.monotone hc)) h
  have hs' : (⇑σ : Fin n → Fin n) = id := hs.eq_id
  rw [hσ,hs',Function.comp_id]

private theorem ascendingConfiguration_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ascendingConfiguration (x ∘ σ) = ascendingConfiguration x := by
  simp only [ascendingConfiguration,orderedConfiguration_perm]

variable {J : Type*} [Fintype J]

/-- Relabel all configuration coordinates independently at each time slice. -/
@[expose] def relabelOUGrid (σ : J → Equiv.Perm (Fin n)) (x : J → Fin n → ℝ) : J → Fin n → ℝ :=
  fun j ↦ x j ∘ σ j

/-- Each finite slice of a strictly ordered configuration grid is increasing. -/
@[expose] def strictOUGridChamber (J : Type*) (n : ℕ) : Set (J → Fin n → ℝ) := {x | ∀ j,StrictMono (x j)}

theorem measurableSet_strictOUGridChamber : MeasurableSet (strictOUGridChamber J n) := by
  have he : strictOUGridChamber J n = ⋂ j : J, ⋂ a : {p : Fin n × Fin n // p.1 < p.2},
      {x : J → Fin n → ℝ | x j a.val.1 < x j a.val.2} := by
    ext x
    simp only [strictOUGridChamber,mem_ofPred_eq,mem_iInter,Subtype.forall]
    exact forall_congr' fun j ↦ ⟨fun h a ha ↦ h ha,fun h i l hil ↦ h (i,l) hil⟩
  rw [he]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun a ↦ measurableSet_lt
    ((measurable_pi_apply a.val.1).comp (measurable_pi_apply j))
    ((measurable_pi_apply a.val.2).comp (measurable_pi_apply j))

omit [Fintype J] in
private theorem relabelOUGrid_chamber_unique (a b : J → Equiv.Perm (Fin n)) (x : J → Fin n → ℝ)
    (ha : relabelOUGrid a x ∈ strictOUGridChamber J n) (hb : relabelOUGrid b x ∈ strictOUGridChamber J n) : a = b := by
  funext j
  have hA := ha j
  have hB := hb j
  have hx : Function.Injective (x j) := by
    intro i l h
    have h' : (x j ∘ a j) ((a j).symm i) = (x j ∘ a j) ((a j).symm l) := by simpa using h
    exact (a j).symm.injective (hA.injective h')
  have h1 := ascendingConfiguration_eq_self hA
  have h2 := ascendingConfiguration_eq_self hB
  change ascendingConfiguration (x j ∘ a j) = x j ∘ a j at h1
  change ascendingConfiguration (x j ∘ b j) = x j ∘ b j at h2
  rw [ascendingConfiguration_perm] at h1 h2
  apply Equiv.ext
  intro i
  exact hx (congrFun (h1.symm.trans h2) i)

/-- On a relabelling-invariant grid measure with distinct labels, sorting
each slice is restriction to one chamber multiplied by its number of copies. -/
theorem map_ascendingConfiguration_grid_eq_smul_restrict [DecidableEq J]
    (μ : Measure (J → Fin n → ℝ))
    (hinj : ∀ᵐ x ∂μ,∀ j,Function.Injective (x j))
    (hPres : ∀ σ : J → Equiv.Perm (Fin n),MeasurePreserving (relabelOUGrid σ) μ μ) :
    μ.map (fun x j ↦ ascendingConfiguration (x j)) =
      (Fintype.card (J → Equiv.Perm (Fin n)) : ℝ≥0∞) • μ.restrict (strictOUGridChamber J n) := by
  classical
  let C := strictOUGridChamber J n
  let A (σ : J → Equiv.Perm (Fin n)) := relabelOUGrid σ ⁻¹' C
  let F (x : J → Fin n → ℝ) (j : J) := ascendingConfiguration (x j)
  have mC : MeasurableSet C := measurableSet_strictOUGridChamber
  have mA (σ : J → Equiv.Perm (Fin n)) : MeasurableSet (A σ) := mC.preimage (hPres σ).measurable
  have mF : Measurable F := Measurable.of_eval fun _ ↦ measurable_ascendingConfiguration.comp (measurable_pi_apply _)
  have hDisj : Pairwise (fun a b ↦ Disjoint (A a) (A b)) := by
    intro a b h
    exact Set.disjoint_left.mpr fun x ha hb ↦ h (relabelOUGrid_chamber_unique a b x ha hb)
  have hCover : ∀ᵐ x ∂μ,x ∈ ⋃ σ,A σ := by
    filter_upwards [hinj] with x hx
    choose σ hσ using fun j ↦ ascendingConfiguration_eq_permute (x j)
    refine mem_iUnion.mpr ⟨σ, fun j ↦ ?_⟩
    change StrictMono (x j ∘ σ j)
    rw [← hσ j]
    exact strictMono_ascendingConfiguration (hx j)
  have hMap (σ : J → Equiv.Perm (Fin n)) : (μ.restrict (A σ)).map F = μ.restrict C := by
    calc
      _ = (μ.restrict (A σ)).map (relabelOUGrid σ) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (mA σ)] with x hx
        funext j
        have h := ascendingConfiguration_eq_self ((show relabelOUGrid σ x ∈ C from hx) j)
        change ascendingConfiguration (x j ∘ σ j) = x j ∘ σ j at h
        rw [ascendingConfiguration_perm] at h
        exact h
      _ = μ.restrict C := by
        change (μ.restrict (relabelOUGrid σ ⁻¹' C)).map (relabelOUGrid σ) = μ.restrict C
        rw [← Measure.restrict_map (hPres σ).measurable mC,(hPres σ).map_eq]
  have hSplit : μ = Measure.sum (fun σ ↦ μ.restrict (A σ)) := by
    classical
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    rw [Measure.restrict_congr_set (show (univ : Set (J → Fin n → ℝ)) =ᵐ[μ] ⋃ σ,A σ from
      hCover.mono fun _ h ↦ ⟨fun _ ↦ h,fun _ ↦ mem_univ _⟩)]
    rw [Measure.restrict_iUnion hDisj mA]
  conv_lhs => rw [hSplit]
  rw [Measure.map_sum mF.aemeasurable]
  simp only [hMap,Measure.sum_fintype,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  rfl


private theorem real_perm_sign_sq (σ : Equiv.Perm (Fin n)) : ((↑(σ.sign : ℤ) : ℝ))^2 = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> norm_num [h]

private theorem noncollidingOUTransitionDensity_relabel (r : ℝ) (x y : Fin n → ℝ)
    (σ τ : Equiv.Perm (Fin n)) : noncollidingOUTransitionDensity r (x ∘ σ) (y ∘ τ) =
      noncollidingOUTransitionDensity r x y := by
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)
  let s : ℝ := (σ.sign : ℤ)
  let t : ℝ := (τ.sign : ℤ)
  have hK : (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r ((x ∘ σ) i) ((y ∘ τ) j)).det = s*(t*K.det) := by
    change ((K.submatrix id τ).submatrix σ id).det = _
    rw [Matrix.det_permute,Matrix.det_permute']
  have hVx : (Matrix.vandermonde (x ∘ σ)).det = s*(Matrix.vandermonde x).det := by
    change ((Matrix.vandermonde x).submatrix σ id).det = _
    rw [Matrix.det_permute]
  have hVy : (Matrix.vandermonde (y ∘ τ)).det = t*(Matrix.vandermonde y).det := by
    change ((Matrix.vandermonde y).submatrix τ id).det = _
    rw [Matrix.det_permute]
  have hs : s^2 = 1 := real_perm_sign_sq σ
  have ht : t^2 = 1 := real_perm_sign_sq τ
  unfold noncollidingOUTransitionDensity
  rw [hK,hVx,hVy,mul_pow,hs,one_mul]
  change (s*(t*K.det)*(t*(Matrix.vandermonde y).det)*(s*(Matrix.vandermonde x).det)) / _ = _
  rw [show s*(t*K.det)*(t*(Matrix.vandermonde y).det)*(s*(Matrix.vandermonde x).det) =
      s^2*t^2*(K.det*(Matrix.vandermonde y).det*(Matrix.vandermonde x).det) by ring,
    hs,ht,one_mul,one_mul]

private theorem hermiteDet_sq_relabel (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hermiteDet (x ∘ σ)^2 = hermiteDet x^2 := by
  unfold hermiteDet
  change ((Matrix.of fun i j : Fin n ↦ gaussianHermiteFunction i.val (x j)).submatrix id σ).det^2 = _
  rw [Matrix.det_permute',mul_pow,real_perm_sign_sq,one_mul]

private theorem noncollidingOUPathDensity_relabel {k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) (σ : Fin (k+1) → Equiv.Perm (Fin n)) :
    noncollidingOUPathDensity r (relabelOUGrid σ x) = noncollidingOUPathDensity r x := by
  unfold noncollidingOUPathDensity relabelOUGrid
  simp only [hermiteDet_sq_relabel,noncollidingOUTransitionDensity_relabel]

private theorem measurePreserving_relabelConfig_volume (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
  have he : (⇑E : (Fin n → ℝ) → Fin n → ℝ) = (fun x ↦ x ∘ σ) := by
    funext x i
    simpa only [E,Equiv.symm_apply_apply,Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) σ.symm x (σ i))
  rw [← he]
  exact volume_measurePreserving_piCongrLeft _ _

private theorem measurePreserving_relabelOUGrid_volume (σ : J → Equiv.Perm (Fin n)) :
    MeasurePreserving (relabelOUGrid σ) := by
  have h (j : J) := measurePreserving_relabelConfig_volume (σ j)
  have hn : ∀ j : J,SigmaFinite ((volume : Measure (Fin n → ℝ)).map (fun x ↦ x ∘ σ j)) :=
    fun j ↦ ((h j).map_eq).symm ▸ inferInstanceAs (SigmaFinite (volume : Measure (Fin n → ℝ)))
  refine ⟨Measurable.of_eval fun j ↦ (h j).measurable.comp (measurable_pi_apply j),?_⟩
  rw [volume_pi]
  change (Measure.pi fun _ : J ↦ volume).map (fun x j ↦ x j ∘ σ j) = _
  rw [Measure.pi_map_pi (hμ := hn) (fun j ↦ (h j).measurable.aemeasurable)]
  simp_rw [(h _).map_eq]

private theorem noncollidingOUChain_prefix_map_eq_withDensity (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    (noncollidingOUChain n r).map (fun ω (j : Fin (k+1)) ↦ ω j.val) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (noncollidingOUPathDensity r x)) := by
  have mP : Measurable (fun ω : ℕ → Fin n → ℝ ↦ fun j : Fin (k+1) ↦ ω j.val) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf mP,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_noncollidingOUPathDensity r).ennreal_ofReal mf]
  exact lintegral_noncollidingOUChain_prefix n k r f mf

private theorem measurePreserving_relabelOUPathDensity {k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (σ : Fin (k+1) → Equiv.Perm (Fin n)) :
    MeasurePreserving (relabelOUGrid σ)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (noncollidingOUPathDensity r x)))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (noncollidingOUPathDensity r x))) := by
  let g := relabelOUGrid σ
  let D (x : Fin (k+1) → Fin n → ℝ) := ENNReal.ofReal (noncollidingOUPathDensity r x)
  have hp : MeasurePreserving g := measurePreserving_relabelOUGrid_volume σ
  have mD : Measurable D := (measurable_noncollidingOUPathDensity r).ennreal_ofReal
  refine ⟨hp.measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf hp.measurable]
  change (∫⁻ x,(f ∘ g) x ∂volume.withDensity D) = ∫⁻ x,f x ∂volume.withDensity D
  rw [lintegral_withDensity_eq_lintegral_mul _ mD (mf.comp hp.measurable),
    lintegral_withDensity_eq_lintegral_mul _ mD mf]
  calc
    _ = ∫⁻ x,(D*f) (g x) := lintegral_congr fun x ↦ by simp only [D,g,Pi.mul_apply,Function.comp_apply,noncollidingOUPathDensity_relabel]
    _ = _ := by rw [← lintegral_map (mD.mul mf) hp.measurable,hp.map_eq]

/-- The stationary ordered OU joint density at elapsed times given by the grid differences. -/
@[expose] def orderedOUChainDensity {k : ℕ} (t : Fin (k+1) → ℝ) (x : Fin (k+1) → Fin n → ℝ) : ℝ :=
  hermiteDet (x 0)^2 * ∏ j : Fin k, ouOrderedTransitionDensity (t j.succ-t j.castSucc) (x j.castSucc) (x j.succ)

/-- The ascending finite OU grid has the stationary ordered initial
configuration density followed by the product of ordered OU transitions. -/
theorem map_noncollidingOUChain_ascendingGrid_eq_withDensity {k : ℕ} (t : Fin (k+1) → ℝ)
    (r : ℕ → Ioo (0:ℝ) 1) (hr : ∀ j : Fin k, (r j.val : ℝ) = Real.exp (-(t j.succ-t j.castSucc))) :
    (noncollidingOUChain n r).map (fun ω (j : Fin (k+1)) ↦ ascendingConfiguration (ω j.val)) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) n)).withDensity
        (fun x ↦ ENNReal.ofReal (orderedOUChainDensity t x)) := by
  let μ := noncollidingOUChain n r
  let Q (ω : ℕ → Fin n → ℝ) (j : Fin (k+1)) := ω j.val
  let ρ := μ.map Q
  let C := strictOUGridChamber (Fin (k+1)) n
  let D (x : Fin (k+1) → Fin n → ℝ) := ENNReal.ofReal (noncollidingOUPathDensity r x)
  let F (x : Fin (k+1) → Fin n → ℝ) (j : Fin (k+1)) := ascendingConfiguration (x j)
  have mQ : Measurable Q := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mF : Measurable F := Measurable.of_eval fun _ ↦ measurable_ascendingConfiguration.comp (measurable_pi_apply _)
  have hρ : ρ = volume.withDensity D := noncollidingOUChain_prefix_map_eq_withDensity n k r
  have hI : ∀ᵐ x ∂ρ,∀ j, Function.Injective (x j) := by
    apply ae_all_iff.mpr
    intro j
    have hj : ρ.map (fun x ↦ x j) = noncollidingOUStationaryLaw n := by
      change (μ.map Q).map (fun x ↦ x j) = _
      rw [Measure.map_map (measurable_pi_apply j) mQ]
      exact noncollidingOUChain_map_eval n r j.val
    have h := ae_injective_noncollidingOUStationaryLaw n
    rw [← hj] at h
    exact (Measure.tendsto_ae_map (measurable_pi_apply j).aemeasurable).eventually h
  have hP (σ : Fin (k+1) → Equiv.Perm (Fin n)) : MeasurePreserving (relabelOUGrid σ) ρ ρ := by
    rw [hρ]
    exact measurePreserving_relabelOUPathDensity r σ
  have hCard : Fintype.card (Fin (k+1) → Equiv.Perm (Fin n)) = (n.factorial)^(k+1) := by
    simp [Fintype.card_pi]
    rw [← Nat.card_eq_fintype_card,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin]
  change μ.map (F ∘ Q) = _
  rw [← Measure.map_map mF mQ,map_ascendingConfiguration_grid_eq_smul_restrict ρ hI hP,hρ,
    restrict_withDensity measurableSet_strictOUGridChamber, hCard,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  congr 1
  funext x
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hE : ((n.factorial : ℝ)^(k+1))*noncollidingOUPathDensity r x = orderedOUChainDensity t x := by
    unfold noncollidingOUPathDensity orderedOUChainDensity ouOrderedTransitionDensity
    simp only [hr,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ]
    field_simp
  change ((↑(n.factorial^(k+1)) : ℝ≥0∞)*ENNReal.ofReal (noncollidingOUPathDensity r x)) = _
  have hrCast : ((↑(n.factorial^(k+1)) : ℝ≥0∞)) = ENNReal.ofReal ((n.factorial : ℝ)^(k+1)) := by simp
  rw [hrCast,← ENNReal.ofReal_mul (pow_nonneg hf.le _),hE]

end HalfSpaceKPZ.Polymer
