module

public import HalfSpaceKPZ.Probability.SHEChaos

/-! # Uniqueness of the mild SHE in ordered chaos coefficients -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

/-- Splitting off the final point preserves the product Lebesgue measure. -/
theorem measurePreserving_splitLast (n : ℕ) :
    MeasurePreserving (fun z : Fin (n + 1) → SpaceTime ↦ (z (Fin.last n), Fin.init z))
      volume ((volume : Measure SpaceTime).prod (volume : Measure (Fin n → SpaceTime))) := by
  convert volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ SpaceTime) (Fin.last n) using 1
  funext z
  apply Prod.ext
  · rfl
  · funext i
    change z i.castSucc = z ((Fin.last n).succAbove i)
    rw [Fin.succAbove_last_apply]

/-- Multiplying an earlier coefficient by the final heat kernel describes
the ordered-chaos coefficient of the mild stochastic convolution. -/
def appendHeatFactor (p : ℝ → ℝ → ℝ → ℝ) {n : ℕ}
    (F : SpaceTime × SpaceTime × (Fin n → SpaceTime) → ℝ) (a b : SpaceTime)
    (z : Fin (n + 1) → SpaceTime) : ℝ :=
  let w := z (Fin.last n)
  if w.2 ∈ Ioo a.2 b.2 then F (a,w,Fin.init z) * p (b.2 - w.2) w.1 b.1 else 0

/-- The deterministic coefficients of any mild solution in ordered chaos
agree almost everywhere with the heat-kernel chains. Equality of an earlier
coefficient on each endpoint section is enough, since the recursion uses
the product measure on the final insertion and the earlier insertions. -/
theorem ae_eq_kernelChain_of_mildCoefficients {p : ℝ → ℝ → ℝ → ℝ}
    (hp : Measurable (fun u : ℝ × ℝ × ℝ ↦ p u.1 u.2.1 u.2.2))
    (F : (n : ℕ) → SpaceTime × SpaceTime × (Fin n → SpaceTime) → ℝ)
    (hm : ∀ n, Measurable (F n))
    (h₀ : ∀ a b : SpaceTime, a.2 < b.2 →
      (fun z ↦ F 0 (a,b,z)) =ᵐ[volume] fun _ ↦ p (b.2 - a.2) a.1 b.1)
    (hstep : ∀ n (a b : SpaceTime), a.2 < b.2 →
      (fun z ↦ F (n + 1) (a,b,z)) =ᵐ[volume] appendHeatFactor p (F n) a b)
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) :
    (fun z ↦ F n (a,b,z)) =ᵐ[volume] kernelChain p n a b := by
  induction n generalizing a b with
  | zero =>
    simpa only [kernelChain] using h₀ a b hab
  | succ n ih =>
    let P (q : SpaceTime × (Fin n → SpaceTime)) :=
      q.1.2 ∈ Ioo a.2 b.2 → F n (a,q.1,q.2) = kernelChain p n a q.1 q.2
    have hSet : MeasurableSet {q | P q} := by
      have harg : Measurable (fun q : SpaceTime × (Fin n → SpaceTime) ↦ (a,q.1,q.2)) :=
        measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
      have heq : MeasurableSet {q : SpaceTime × (Fin n → SpaceTime) |
        F n (a,q.1,q.2) = kernelChain p n a q.1 q.2} :=
        measurableSet_eq_fun ((hm n).comp harg) ((measurable_kernelChain hp n).comp harg)
      have hnot : MeasurableSet {q : SpaceTime × (Fin n → SpaceTime) | q.1.2 ∉ Ioo a.2 b.2} :=
        (measurableSet_Ioo.preimage measurable_fst.snd).compl
      classical
      simpa only [P, imp_iff_not_or, Set.ofPred_or] using hnot.union heq
    have hP : ∀ᵐ q ∂(volume.prod volume : Measure (SpaceTime × (Fin n → SpaceTime))), P q := by
      apply (Measure.ae_prod_iff_ae_ae hSet).mpr
      apply ae_of_all
      intro w
      by_cases hw : w.2 ∈ Ioo a.2 b.2
      · exact (ih a w hw.1).mono fun _ heq _ ↦ heq
      · exact ae_of_all _ fun _ h ↦ (hw h).elim
    refine (hstep n a b hab).trans ?_
    filter_upwards [(measurePreserving_splitLast n).quasiMeasurePreserving.ae hP] with z hz
    rw [appendHeatFactor]
    have h := kernelChain_snoc p n a b (z (Fin.last n)) (Fin.init z)
    rw [Fin.snoc_init_self] at h
    rw [h]
    by_cases hw : (z (Fin.last n)).2 ∈ Ioo a.2 b.2
    · rw [ite_eq_left hw, ite_eq_left hw, hz hw]
    · rw [ite_eq_right hw, ite_eq_right hw]

/-- The coefficient recurrence therefore determines the full random field
whenever it is represented as the sum of its ordered Wiener integrals. -/
theorem tsum_orderedWienerIntegral_eq_sheChaosKernel {p : ℝ → ℝ → ℝ → ℝ}
    {a b : SpaceTime} (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    (T : ∀ n, OrderedWienerTests n)
    (hT : ∀ n, ⇑(T n).val =ᵐ[volume] kernelChain p n a b) :
    (∑' n, orderedWienerIntegral n (T n)) = sheChaosKernel h hab := by
  rw [sheChaosKernel_eq_tsum h hab]
  apply tsum_congr
  intro n
  have htest : T n = kernelChainTest h hab n := Subtype.ext <|
    Lp.ext ((hT n).trans (coeFn_kernelChainTest h hab n).symm)
  rw [htest, sheChaosTerm]

end HalfSpaceKPZ
