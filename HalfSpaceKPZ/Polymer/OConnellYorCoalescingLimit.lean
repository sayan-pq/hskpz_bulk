module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCoefficientLimit
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationInteriorL2
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationCollisionIdentity
public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveUpperStrip
import HalfSpaceKPZ.Polymer.OConnellYorSpaceTimeProduct

/-! # Coalescing multipath intermediate disorder on the common white noise -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev CoalescingCoordinates (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private def joinCoalescingCoordinates {n : ℕ} (p : CoalescingCoordinates n) (j : Fin n) : ℝ × ℝ :=
  (p.1 j,p.2 j)

private theorem timeSupport_iff {n : ℕ} {t : ℝ} {z : Fin n → ℝ × ℝ} :
    z ∈ oyCoalescingTimeSupport n t ↔ (fun j ↦ (z j).2) ∈ oyJumpSimplex n 0 t := by
  simp only [oyCoalescingTimeSupport,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,oyJumpSimplex]
  rfl

private theorem map_restricted_coalescingCoordinates {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) :
    (((volume : Measure (Fin n → ℝ)).prod (volume.restrict S)).map joinCoalescingCoordinates) =
      (volume : Measure (Fin n → ℝ × ℝ)).restrict ((fun z j ↦ (z j).2) ⁻¹' S) := by
  let Z := joinCoalescingCoordinates (n := n)
  let T := (fun z : Fin n → ℝ × ℝ ↦ fun j ↦ (z j).2) ⁻¹' S
  have hZ : MeasurePreserving Z ((volume : Measure (Fin n → ℝ)).prod volume) volume :=
    measurePreserving_zipSpaceTime n
  have hT : MeasurableSet T := hS.preimage (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
  have hPre : Z ⁻¹' T = (univ : Set (Fin n → ℝ)) ×ˢ S := by ext p; simp [T,Z,joinCoalescingCoordinates]
  change _ = volume.restrict T
  rw [← hZ.map_eq,Measure.restrict_map hZ.measurable hT,hPre]
  congr 1
  simpa only [Measure.restrict_univ] using
    (Measure.prod_restrict (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure (Fin n → ℝ))) univ S)

private theorem local_integral_sq_coalescingCoefficient {m r : ℕ} {t x δ : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hδ : 0 < δ)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ ∫ z in oyCoalescingInterior r t δ,
      (oyCoalescingOrderCoefficient m r N (k N) t z-oyGaussianCoalescingOrderCoefficient m r t x z)^2)
      atTop (𝓝 0) := by
  let a (N : ℕ) := oyCoalescingStartPin m (k N)
  let b (N : ℕ) := oyCoalescingEndPin m (k N)
  let S := oyOccupationPrefixTimeSet r t δ
  let Z := joinCoalescingCoordinates (n := r+1)
  have hS : MeasurableSet S := measurableSet_oyOccupationPrefixTimeSet r t δ
  have hMap := map_restricted_coalescingCoordinates S hS
  have hZ : MeasurePreserving Z volume volume := measurePreserving_zipSpaceTime (r+1)
  have hRegion : ((fun z : Fin (r+1) → ℝ × ℝ ↦ fun j ↦ (z j).2) ⁻¹' S) = oyCoalescingInterior r t δ := by
    ext z
    exact and_congr_left fun _ ↦ timeSupport_iff.symm
  rw [hRegion] at hMap
  refine (tendsto_integral_sq_sub_oyDiffusivePinnedOccupation_prefix (r := r) ht hδ hk hx a b
    (fun _ ↦ rfl) (fun _ ↦ rfl)).congr fun N ↦ ?_
  let f := oyCoalescingOrderCoefficient m r N (k N) t
  let g := oyGaussianCoalescingOrderCoefficient m r t x
  let ν : Measure (CoalescingCoordinates (r+1)) := volume.prod (volume.restrict S)
  let H (z : Fin (r+1) → ℝ × ℝ) := (f z-g z)^2
  have hH : Measurable H := ((measurable_oyCoalescingOrderCoefficient m r N (k N) t).sub
    (measurable_oyGaussianCoalescingOrderCoefficient m r t x)).pow_const 2
  have hAE : ∀ᵐ p ∂ν, p.2 ∈ S := by
    have he : ν = ((volume : Measure (Fin (r+1) → ℝ)).prod volume).restrict (Set.univ ×ˢ S) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure (Fin (r+1) → ℝ))) (ν := volume) univ S)
    rw [he]
    exact (ae_restrict_mem (MeasurableSet.univ.prod hS)).mono fun _ hp ↦ hp.2
  calc
    _ = ∫ p, H (Z p) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hAE] with p hp
      have hSup : Z p ∈ oyCoalescingTimeSupport (r+1) t := timeSupport_iff.mpr hp.1
      simp only [H,f,g,oyCoalescingOrderCoefficient,oyGaussianCoalescingOrderCoefficient,indicator_of_mem hSup]
      rfl
    _ = _ := by rw [← integral_map hZ.measurable.aemeasurable hH.aestronglyMeasurable,hMap]

private theorem coalescing_coefficient_terminal_tail {m r : ℕ} {t x : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      (∫ z in (oyCoalescingInterior r t δ)ᶜ,(oyCoalescingOrderCoefficient m r N (k N) t z)^2) ≤ ε := by
  obtain ⟨δ,hδ,hTail⟩ := exists_eventually_integral_oyConsecutiveClockOverlap_upperStrip_lt
    (m := m+1) (Nat.succ_pos m) ht hk hx 1 zero_le_one r hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hTail,eventually_gt_atTop (0:ℕ),eventually_oyPoissonTerminalBox_le_sq m hk] with N hTail hN hBox
  let f := oyCoalescingOrderCoefficient m r N (k N) t
  let a := oyCoalescingStartPin m (k N)
  let b := oyCoalescingEndPin m (k N)
  let A := oyCoalescingTimeSupport (r+1) t
  let B := (oyCoalescingInterior r t δ)ᶜ
  let S := oyJumpSimplex (r+1) 0 t ∩ {q | t-δ < q (Fin.last r)}
  let Z := joinCoalescingCoordinates (n := r+1)
  let ν : Measure (CoalescingCoordinates (r+1)) := volume.prod (volume.restrict S)
  let μ := oyHistoryClockLaw a.val b.val 0 t
  have hab (i : Fin (m+1)) : a.val.level i ≤ b.val.level i := by
    dsimp [a,b,oyCoalescingStartPin,oyCoalescingEndPin,oyConsecutiveParticleConfiguration]; omega
  have hS : MeasurableSet S := (isOpen_oyJumpSimplex (r+1) 0 t).measurableSet.inter
    (measurableSet_Ioi.preimage (measurable_pi_apply _))
  have hMap := map_restricted_coalescingCoordinates S hS
  have hRegion : ((fun z : Fin (r+1) → ℝ × ℝ ↦ fun j ↦ (z j).2) ⁻¹' S) = B ∩ A := by
    ext z
    simp only [S,B,A,Set.mem_preimage,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_compl_iff,oyCoalescingInterior]
    rw [← timeSupport_iff]
    constructor
    · exact fun ⟨h,h'⟩ ↦ ⟨fun hz ↦ (not_le.mpr h') hz.2,h⟩
    · exact fun ⟨h,h'⟩ ↦ ⟨h',lt_of_not_ge fun hz ↦ h ⟨h',hz⟩⟩
  rw [hRegion] at hMap
  have hZ : MeasurePreserving Z volume volume := measurePreserving_zipSpaceTime (r+1)
  have hMeas : Measurable f := measurable_oyCoalescingOrderCoefficient m r N (k N) t
  have hF : MemLp f 2 volume := (Lp.memLp (orderedWienerCoefficient (r+1)
    (oyCoalescingWickPartition m N (k N) t)).val).ae_eq (ae_oyCoalescingOrderCoefficient_eq_actual hN hBox ht)
  have hI : Integrable (fun p ↦ f (Z p)^2) ν := by
    refine (integrable_map_measure (hMeas.pow_const 2).aestronglyMeasurable hZ.measurable.aemeasurable).mp ?_
    rw [hMap]
    exact hF.integrable_sq.integrableOn
  have hB : MeasurableSet B := (measurableSet_oyCoalescingInterior r t δ).compl
  have hIB : (∫ z in B,f z^2) = ∫ z in B ∩ A,f z^2 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB Set.inter_subset_left fun z hz ↦ by
      have hNA : z ∉ oyCoalescingTimeSupport (r+1) t := fun hA ↦ hz.2 ⟨hz.1,hA⟩
      simp only [f,oyCoalescingOrderCoefficient,indicator_of_notMem hNA,zero_pow (by decide : (2:ℕ) ≠ 0)]
  change (∫ z in B,f z^2) ≤ ε
  rw [hIB,← hMap,integral_map hZ.measurable.aemeasurable (hMeas.pow_const 2).aestronglyMeasurable,
    integral_prod_symm (fun p ↦ f (Z p)^2) hI]
  refine (integral_congr_ae ?_).trans_le hTail.le
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin (r+1) → ℝ))) hS] with q hq
  have hqT : q (Fin.last r) ≤ t := (hq.1.2 _).2.le
  have hNorm (z : Fin (r+1) → ℝ) :
      f (Z (z,q)) = oyDiffusivePinnedOccupation N t q a b (N^2) z := by
    have hSup : Z (z,q) ∈ oyCoalescingTimeSupport (r+1) t := timeSupport_iff.mpr hq.1
    simp only [f,oyCoalescingOrderCoefficient,indicator_of_mem hSup]
    rfl
  simp_rw [hNorm]
  rw [integral_sq_oyDiffusivePinnedOccupation_eq_collisionCylinderSum hN t q a b (N^2) hBox]
  simp_rw [one_mul,Finset.prod_mul_distrib,Fin.prod_const]
  rw [integral_const_mul]
  have h := integral_prod_oyHistoryClockSharedOccupation_eq_cylinderSum
    (Nat.cast_pos.mpr hN : 0 < (N:ℝ≥0)) a b hab q hq.1.1.monotone ht (hq.1.2 0).1.le hqT
  exact congrArg (fun u : ℝ ↦ (Real.sqrt (N:ℝ))^(r+1)*u) h.symm

/-- At each positive order the actual normalized coalescing coefficient
converges strongly to the ordered Gaussian bridge occupation test. -/
theorem exists_tendsto_oyCoalescingOrderTest {m r : ℕ} {t x : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x)) :
    ∃ G : OrderedWienerTests (r+1), ⇑G.val =ᵐ[volume] oyGaussianCoalescingOrderCoefficient m r t x ∧
      Tendsto (fun N : ℕ ↦ orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N (k N) t))
        atTop (𝓝 G) :=
  exists_tendsto_oyCoalescingOrderTest_of_local_and_tail ht hk hx
    (fun _ hδ ↦ local_integral_sq_coalescingCoefficient ht hδ hk hx)
    (coalescing_coefficient_terminal_tail ht hk hx)

/-- The normalized actual coalescing O'Connell–Yor multipath partition
converges in L² on the common noise to the Gaussian bridge chaos. -/
theorem exists_tendsto_oyCoalescingWickPartition (m : ℕ) {t x : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x)) :
    ∃ G : ∀ n, OrderedWienerTests n,
      G 0 = orderedWickTest 0 0 ∧
      (∀ n, ⇑(G (n+1)).val =ᵐ[volume] oyGaussianCoalescingOrderCoefficient m n t x) ∧
      Tendsto (fun N : ℕ ↦ oyCoalescingWickPartition m N (k N) t) atTop
        (𝓝 (∑' n, orderedWienerIntegral n (G n))) := by
  choose H hH hLim using fun n ↦ exists_tendsto_oyCoalescingOrderTest (m := m) (r := n) ht hk hx
  let G : ∀ n, OrderedWienerTests n
    | 0 => orderedWickTest 0 0
    | n+1 => H n
  exact ⟨G,rfl,hH,tendsto_oyCoalescingWickPartition_of_orderedCoefficients m ht hk hx G rfl hLim⟩

end HalfSpaceKPZ.Polymer
