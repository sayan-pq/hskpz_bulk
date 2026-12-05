module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationEndpointIncrement
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCoefficient

/-! # Compact-uniform increments in the ordered Wiener coefficient norms -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem integrable_oyCoalescingCoefficient_diff_square {m r N k l : ℕ} (hN : 0 < N)
    (hk : k+m ≤ N^2) (hl : l+m ≤ N^2) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ (oyCoalescingOrderCoefficient m r N k t z-oyCoalescingOrderCoefficient m r N l t z)^2) := by
  let F := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k t)
  let G := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N l t)
  have hI := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (F-G).val)).mp (Lp.memLp _)
  apply hI.congr
  change (fun z ↦ ((F-G).val z)^2) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub F.val G.val,
    ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hk ht,
    ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hl ht] with z hz hf hg
  rw [show (F-G).val z = F.val z-G.val z from hz,show F.val z = _ from hf,show G.val z = _ from hg]

private theorem integral_sq_oyCoalescingOrderCoefficient_sub_eq {m r N k l W : ℕ}
    (hN : 0 < N) (hW : W ≤ N^2) (hk : k+m ≤ N^2) (hl : l+m ≤ N^2) {t : ℝ} (ht : 0 < t)
    (a b b' : ↥(oyBoundedConfigurations (m+1) W))
    (ha : a.val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : b.val = oyConsecutiveParticleConfiguration (m+1) k)
    (hb' : b'.val = oyConsecutiveParticleConfiguration (m+1) l) :
    (∫ z,(oyCoalescingOrderCoefficient m r N k t z-oyCoalescingOrderCoefficient m r N l t z)^2) =
      ∫ q in oyJumpSimplex (r+1) 0 t,
        (∫ z,(oyDiffusivePinnedOccupation N t q a b (N^2) z-oyDiffusivePinnedOccupation N t q a b' (N^2) z)^2) := by
  let X := Fin (r+1) → ℝ × ℝ
  let Z := Fin (r+1) → ℝ
  let e : X ≃ᵐ Z × Z := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (r+1))
  have hMP : MeasurePreserving e volume volume := volume_measurePreserving_arrowProdEquivProdArrow _ _ _
  let S := oyCoalescingTimeSupport (r+1) t
  let U := oyJumpSimplex (r+1) 0 t
  let H (p : Z × Z) := (oyDiffusivePinnedOccupation N t p.2 a b (N^2) p.1-
    oyDiffusivePinnedOccupation N t p.2 a b' (N^2) p.1)^2
  let B := (univ : Set Z) ×ˢ U
  let J := B.indicator H
  have hU : MeasurableSet U := (isOpen_oyJumpSimplex _ _ _).measurableSet
  have hB : MeasurableSet B := MeasurableSet.univ.prod hU
  have hPre (z : X) : e z ∈ B ↔ z ∈ S := by
    unfold e B S U oyCoalescingTimeSupport oyJumpSimplex
    constructor
    · intro hz
      exact ⟨hz.2.1,mem_iInter.mpr hz.2.2⟩
    · intro hz
      exact ⟨mem_univ _,hz.1,fun i ↦ mem_iInter.mp hz.2 i⟩
  have hAct (d : ↥(oyBoundedConfigurations (m+1) W)) (j : ℕ)
      (hd : d.val = oyConsecutiveParticleConfiguration (m+1) j) (hj : j+m ≤ N^2) :
      ∀ᵐ z ∂(volume : Measure X), z ∈ S → oyCoalescingOrderCoefficient m r N j t z =
        oyDiffusivePinnedOccupation N t (e z).2 a d (N^2) (e z).1 := by
    filter_upwards [ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hj ht,
      ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_diffusivePinnedOccupation
        (r := r) hN a d (N^2) hW ht] with z hMin hFull hz
    rw [← hMin]
    rw [show (e z).2 = (fun i ↦ (z i).2) from rfl, show (e z).1 = (fun i ↦ (z i).1) from rfl]
    have h := hFull hz.1 (fun i ↦ mem_iInter.mp hz.2 i)
    simpa only [ha,hd,oyCoalescingWickPartition,oyCoalescingStartPin,oyCoalescingEndPin] using h
  have hEq : (fun z ↦ (oyCoalescingOrderCoefficient m r N k t z-oyCoalescingOrderCoefficient m r N l t z)^2)
      =ᵐ[volume] J ∘ e := by
    filter_upwards [hAct b k hb hk,hAct b' l hb' hl] with z h₁ h₂
    change _ = J (e z)
    by_cases hz : z ∈ S
    · rw [h₁ hz,h₂ hz,show J (e z) = H (e z) from indicator_of_mem ((hPre z).mpr hz) _]
    · have hzB : e z ∉ B := fun h ↦ hz ((hPre z).mp h)
      have hz' : z ∉ oyCoalescingTimeSupport (r+1) t := hz
      simp only [J,indicator_of_notMem hzB,oyCoalescingOrderCoefficient,indicator_of_notMem hz',sub_self,
        zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hIJ : Integrable J :=
    (hMP.integrable_comp_emb e.measurableEmbedding).mp ((integrable_oyCoalescingCoefficient_diff_square
      (r := r) hN hk hl ht).congr hEq)
  have hIH : Integrable H ((volume : Measure Z).prod (volume.restrict U)) := by
    have h : IntegrableOn H B := (integrable_indicator_iff hB).mp hIJ
    change Integrable H (((volume : Measure Z).prod volume).restrict ((univ : Set Z) ×ˢ U)) at h
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using h
  rw [integral_congr_ae hEq]
  change (∫ z : X, J (e z)) = _
  rw [hMP.integral_comp' J, show J = B.indicator H from rfl,integral_indicator hB]
  change (∫ p, H p ∂((volume : Measure Z).prod volume).restrict ((univ : Set Z) ×ˢ U)) = _
  rw [← Measure.prod_restrict,Measure.restrict_univ,integral_prod_symm H hIH]

/-- The squared norm of the actual common-noise coefficient increment equals
the pinned occupation difference integrated over all ordered physical times. -/
theorem norm_sq_oyCoalescingWick_coefficient_sub_eq {m r N k l W : ℕ}
    (hN : 0 < N) (hW : W ≤ N^2) (hk : k+m ≤ N^2) (hl : l+m ≤ N^2) {t : ℝ} (ht : 0 < t)
    (a b b' : ↥(oyBoundedConfigurations (m+1) W))
    (ha : a.val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : b.val = oyConsecutiveParticleConfiguration (m+1) k)
    (hb' : b'.val = oyConsecutiveParticleConfiguration (m+1) l) :
    ‖orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k t)-
      orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N l t)‖^2 =
        ∫ q in oyJumpSimplex (r+1) 0 t,
          (∫ z,(oyDiffusivePinnedOccupation N t q a b (N^2) z-oyDiffusivePinnedOccupation N t q a b' (N^2) z)^2) := by
  let F := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k t)
  let G := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N l t)
  calc
    ‖F-G‖^2 = ∫ z, (oyCoalescingOrderCoefficient m r N k t z-oyCoalescingOrderCoefficient m r N l t z)^2 := by
      change ‖(F-G).val‖^2 = _
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub F.val G.val,
        ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hk ht,
        ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hl ht] with z hz hf hg
      rw [Real.inner_apply,show (F-G).val z = F.val z-G.val z from hz,
        show F.val z = _ from hf,show G.val z = _ from hg,pow_two]
    _ = _ := integral_sq_oyCoalescingOrderCoefficient_sub_eq hN hW hk hl ht a b b' ha hb hb'

/-- Compact-uniform squared increments of every positive ordered Wiener
coefficient of the actual consecutive O'Connell–Yor partition. -/
theorem exists_eventually_norm_sq_oyCoalescingWick_coefficient_sub_le_geometric
    (m : ℕ) {t R ρ : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k l : ℕ}, k+m ≤ N^2 → l+m ≤ N^2 →
      |oyConsecutivePinCenter N t k| ≤ R → |oyConsecutivePinCenter N t l| ≤ R →
      |(k:ℝ)-(l:ℝ)|/√(N:ℝ) ≤ 1 → ∀ r : ℕ,
        ‖orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k t)-
          orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N l t)‖^2 ≤
          C*ρ^r*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))^(oyConsecutiveEndpointMomentExponent (m+1)) := by
  obtain ⟨C,hC,hBound⟩ := exists_eventually_integral_sq_oyDiffusivePinnedOccupation_sub_le_geometric
    (m := m+1) (Nat.succ_pos _) ht hR hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound,eventually_gt_atTop (0:ℕ)] with N hBoundN hN
  intro k l hk hl hkR hlR he r
  let W := max (k+m) (l+m)
  have hW : W ≤ N^2 := max_le hk hl
  let a : ↥(oyBoundedConfigurations (m+1) W) := ⟨oyConsecutiveParticleConfiguration (m+1) 0,
    mem_oyBoundedConfigurations.mpr fun i ↦ by dsimp [oyConsecutiveParticleConfiguration,W]; have := i.isLt; omega⟩
  let b : ↥(oyBoundedConfigurations (m+1) W) := ⟨oyConsecutiveParticleConfiguration (m+1) k,
    mem_oyBoundedConfigurations.mpr fun i ↦ by dsimp [oyConsecutiveParticleConfiguration,W]; have := i.isLt; omega⟩
  let b' : ↥(oyBoundedConfigurations (m+1) W) := ⟨oyConsecutiveParticleConfiguration (m+1) l,
    mem_oyBoundedConfigurations.mpr fun i ↦ by dsimp [oyConsecutiveParticleConfiguration,W]; have := i.isLt; omega⟩
  rw [norm_sq_oyCoalescingWick_coefficient_sub_eq hN hW hk hl ht a b b' rfl rfl rfl]
  exact hBoundN hW hkR hlR he a b b' rfl rfl rfl r

end HalfSpaceKPZ.Polymer
