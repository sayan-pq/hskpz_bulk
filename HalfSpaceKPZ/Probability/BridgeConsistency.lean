module

public import HalfSpaceKPZ.Probability.BridgeDensity
import Mathlib.Tactic.Ring
import Mathlib.Order.Preorder.Finite

/-! # Consistency of heat-kernel bridge distributions -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Integrating an inserted intermediate position removes that point from
the bridge density. The time coordinates in the enlarged chain are fixed. -/
theorem integral_kernelChain_insertNth
    {p : ℝ → ℝ → ℝ → ℝ} (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (n : ℕ) (a b : SpaceTime) (r : ℝ) (i : Fin (n+1)) (z : Fin n → SpaceTime)
    (hOrder : StrictMono (fun j ↦ (@Fin.insertNth n (fun _ ↦ SpaceTime) i (0,r) z j).2))
    (hTime : ∀ j, (@Fin.insertNth n (fun _ ↦ SpaceTime) i (0,r) z j).2 ∈ Ioo a.2 b.2) :
    Integrable (fun w ↦ kernelChain p (n+1) a b (Fin.insertNth i (w,r) z)) ∧
    (∫ w, kernelChain p (n+1) a b (Fin.insertNth i (w,r) z)) = kernelChain p n a b z := by
  induction n generalizing a with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hr : r ∈ Ioo a.2 b.2 := by simpa only [Fin.insertNth_zero', Fin.cons_zero] using hTime 0
    have hs := sub_pos.mpr hr.1
    have ht := sub_pos.mpr hr.2
    simp only [Fin.insertNth_zero', kernelChain, Fin.cons_zero, ite_eq_left hr]
    exact ⟨hInt _ _ _ _ hs ht, (hp _ _ _ _ hs ht).trans (by rw [sub_add_sub_cancel' _ _ _])⟩
  | succ n ih =>
    revert hOrder hTime
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> intro hOrder hTime
    · have hOrder' : StrictMono (fun j ↦ (@Fin.cons (n+1) (fun _ ↦ SpaceTime) (0,r) z j).2) := by
        simpa only [Fin.insertNth_zero'] using hOrder
      have hr : r ∈ Ioo a.2 b.2 := by simpa only [Fin.insertNth_zero', Fin.cons_zero] using hTime 0
      have h0 : r < (z 0).2 := by simpa only [Fin.cons_zero, Fin.cons_succ] using hOrder' (Fin.succ_pos 0)
      have hz : (z 0).2 ∈ Ioo a.2 b.2 := by
        simpa only [Fin.insertNth_zero', Fin.cons_succ] using hTime (Fin.succ 0)
      have hz' : (z 0).2 ∈ Ioo r b.2 := ⟨h0,hz.2⟩
      let K := kernelChain p n (z 0) b (z ∘ Fin.succ)
      have hF (w : ℝ) : kernelChain p (n+2) a b (Fin.insertNth 0 (w,r) z) =
          (p (r-a.2) a.1 w * p ((z 0).2-r) w (z 0).1) * K := by
        have ht : Fin.cons (w,r) z ∘ Fin.succ = z := funext fun i ↦ Fin.cons_succ _ _ _
        simp only [Fin.insertNth_zero', kernelChain, Fin.cons_zero, ite_eq_left hr, ht, ite_eq_left hz', K]
        ring
      simp_rw [hF]
      have hs := sub_pos.mpr hr.1
      have ht := sub_pos.mpr h0
      refine ⟨(hInt _ _ _ _ hs ht).mul_const _,?_⟩
      rw [integral_mul_const, hp _ _ _ _ hs ht, sub_add_sub_cancel' _ _ _,
        kernelChain, ite_eq_left hz]
    · let v := z 0
      let Z := z ∘ Fin.succ
      have hz : z = Fin.cons v Z := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rfl
        · change Z j = _
          exact (@Fin.cons_succ n (fun _ ↦ SpaceTime) v Z j).symm
      have hF (w : ℝ) : Fin.insertNth j.succ (w,r) z =
          @Fin.cons (n+1) (fun _ ↦ SpaceTime) v (@Fin.insertNth n (fun _ ↦ SpaceTime) j (w,r) Z) := by
        rw [congrArg (@Fin.insertNth (n+1) (fun _ ↦ SpaceTime) j.succ (w,r)) hz,
          Fin.insertNth_succ_cons]
      have hv : v.2 ∈ Ioo a.2 b.2 := by
        have h := hTime 0
        rwa [hF 0, Fin.cons_zero] at h
      have hTailOrder : StrictMono (fun k ↦ (@Fin.insertNth n (fun _ ↦ SpaceTime) j (0,r) Z k).2) := by
        intro k l hkl
        simpa only [hF 0, Fin.cons_succ] using hOrder (Fin.succ_lt_succ_iff.mpr hkl)
      have hTailTime (k : Fin (n+1)) : (@Fin.insertNth n (fun _ ↦ SpaceTime) j (0,r) Z k).2 ∈ Ioo v.2 b.2 := by
        have h := hTime k.succ
        rw [hF 0, Fin.cons_succ] at h
        have h' : v.2 < (@Fin.insertNth n (fun _ ↦ SpaceTime) j (0,r) Z k).2 := by
          simpa only [hF 0, Fin.cons_zero, Fin.cons_succ] using hOrder (Fin.succ_pos k)
        exact ⟨h',h.2⟩
      have hJ := ih v j Z hTailOrder hTailTime
      have hE (w : ℝ) : kernelChain p (n+2) a b (Fin.insertNth j.succ (w,r) z) =
          p (v.2-a.2) a.1 v.1 * kernelChain p (n+1) v b (Fin.insertNth j (w,r) Z) := by
        have ht : Fin.cons v (Fin.insertNth j (w,r) Z) ∘ Fin.succ = Fin.insertNth j (w,r) Z :=
          funext fun k ↦ Fin.cons_succ _ _ _
        rw [hF, kernelChain, Fin.cons_zero, ite_eq_left hv, ht]
      simp_rw [hE]
      refine ⟨hJ.1.const_mul _,?_⟩
      rw [integral_const_mul, hJ.2, kernelChain, ite_eq_left hv]

/-- The normalized bridge laws are consistent under deletion of a single
observation time. -/
theorem map_bridgeSkeletonLaw_delete {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin (n+1) → ℝ)
    (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2)
    (hpos : 0 < p (b.2-a.2) a.1 b.1) (i : Fin (n+1)) :
    (bridgeSkeletonLaw (p := p) a b τ).map (fun x ↦ x ∘ i.succAbove) =
      bridgeSkeletonLaw (p := p) a b (τ ∘ i.succAbove) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i).symm e
  let R (z : Fin (n+1) → ℝ) : Fin n → ℝ := z ∘ i.succAbove
  have hR : Measurable R := Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
  let c := p (b.2-a.2) a.1 b.1
  let F (z : Fin (n+1) → ℝ) := bridgePositionDensity p a b τ z / c
  have hF : Measurable F := by
    apply Measurable.div_const _ c
    exact (measurable_kernelChain (H 0).measurable (n+1)).comp
      (measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval fun j ↦
        (measurable_pi_apply j).prodMk measurable_const)))
  have hFn (z : Fin (n+1) → ℝ) : 0 ≤ F z :=
    div_nonneg (kernelChain_nonneg (H 0).nonneg hab _) hpos.le
  have hPair (w : ℝ) (x : Fin n → ℝ) : (fun j ↦ (e.symm (w,x) j,τ j)) =
      @Fin.insertNth n (fun _ ↦ SpaceTime) i (w,τ i) (fun j ↦ (x j,τ (i.succAbove j))) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
    · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
  have hDrop (x : Fin n → ℝ) : (∫⁻ w, ENNReal.ofReal (F (e.symm (w,x)))) =
      ENNReal.ofReal (bridgePositionDensity p a b (τ ∘ i.succAbove) x / c) := by
    simp only [F,bridgePositionDensity]
    simp_rw [hPair]
    have hTimes (j : Fin (n+1)) :
        (@Fin.insertNth n (fun _ ↦ SpaceTime) i (0,τ i) (fun k ↦ (x k,τ (i.succAbove k))) j).2 = τ j :=
      (congrArg (fun a : Fin (n+1) → SpaceTime ↦ (a j).2) (hPair 0 x)).symm
    have h := integral_kernelChain_insertNth hp hInt n a b (τ i) i (fun k ↦ (x k,τ (i.succAbove k)))
      (fun k l hkl ↦ by simpa only [hTimes] using hτ hkl) (fun j ↦ (hTimes j).symm ▸ hbetween j)
    rw [← ofReal_integral_eq_lintegral_ofReal (h.1.div_const c)
      (ae_of_all _ fun w ↦ div_nonneg (kernelChain_nonneg (H 0).nonneg hab _) hpos.le), integral_div, h.2]
    rfl
  apply Measure.ext
  intro V hV
  rw [Measure.map_apply hR hV, bridgeSkeletonLaw, bridgeSkeletonLaw,
    withDensity_apply _ (hV.preimage hR), withDensity_apply _ hV]
  change (∫⁻ z in R ⁻¹' V, ENNReal.ofReal (F z)) = _
  rw [← lintegral_indicator (hV.preimage hR), ← he.lintegral_comp_emb e.symm.measurableEmbedding]
  let G (q : ℝ × (Fin n → ℝ)) := if q.2 ∈ V then ENNReal.ofReal (F (e.symm q)) else 0
  have hG : Measurable G := ((hF.comp e.symm.measurable).ennreal_ofReal).ite
    (hV.preimage measurable_snd) measurable_const
  have hEq : ((R ⁻¹' V).indicator (fun z ↦ ENNReal.ofReal (F z))) ∘ e.symm = G := by
    funext q
    have h : R (e.symm q) = q.2 := by
      funext j
      simp only [e,R,Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply,Fin.insertNth_apply_succAbove]
    change (R ⁻¹' V).indicator (fun z ↦ ENNReal.ofReal (F z)) (e.symm q) = G q
    by_cases hq : q.2 ∈ V
    · rw [indicator_of_mem (show e.symm q ∈ R ⁻¹' V by change R (e.symm q) ∈ V; rwa [h])]
      exact (ite_eq_left hq).symm
    · rw [indicator_of_notMem (show e.symm q ∉ R ⁻¹' V by change R (e.symm q) ∉ V; rwa [h])]
      exact (ite_eq_right hq).symm
  change lintegral ((volume : Measure ℝ).prod volume)
    (((R ⁻¹' V).indicator (fun z ↦ ENNReal.ofReal (F z))) ∘ e.symm) = _
  rw [hEq, lintegral_prod_symm' G hG, ← lintegral_indicator hV]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ V
  · simp only [G, ite_eq_left hx, indicator_of_mem hx, hDrop, c]
  · simp only [G, ite_eq_right hx, indicator_of_notMem hx, lintegral_zero]

/-- Consistency for an arbitrary ordered subsequence of the finitely many
observation times follows by successive deletions. -/
theorem map_bridgeSkeletonLaw_restrict {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    {m n : ℕ} (a b : SpaceTime) (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1)
    (τ : Fin n → ℝ) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2)
    (k : Fin m → Fin n) (hk : StrictMono k) :
    (bridgeSkeletonLaw (p := p) a b τ).map (fun z ↦ z ∘ k) =
      bridgeSkeletonLaw (p := p) a b (τ ∘ k) := by
  classical
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k hk.injective)
    subst m
    have hId := hk.eq_id
    rw [hId, Function.comp_id]
    exact Measure.map_id
  | succ n ih =>
    by_cases hSame : m = n+1
    · subst m
      rw [hk.eq_id, Function.comp_id]
      exact Measure.map_id
    · have hk' : ¬ Function.Surjective k := by
        intro hs
        apply hSame
        exact le_antisymm (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k hk.injective)
          (by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective k hs)
      have hExist : ∃ i, ∀ j, k j ≠ i := by
        by_contra! hs
        exact hk' hs
      obtain ⟨i,hi⟩ := hExist
      choose l hl using fun j ↦ Fin.exists_succAbove_eq (hi j)
      have hlm : StrictMono l := fun j v hv ↦ (Fin.strictMono_succAbove i).lt_iff_lt.mp (by
        rw [hl j,hl v]
        exact hk hv)
      have hkl : i.succAbove ∘ l = k := funext hl
      have h₁ := map_bridgeSkeletonLaw_delete H hp hInt n a b hab τ hτ hbetween hpos i
      have h₂ := ih (τ ∘ i.succAbove) (hτ.comp (Fin.strictMono_succAbove i))
        (fun j ↦ hbetween (i.succAbove j)) l hlm
      have hR₁ : Measurable (fun z : Fin (n+1) → ℝ ↦ z ∘ i.succAbove) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
      have hR₂ : Measurable (fun z : Fin n → ℝ ↦ z ∘ l) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (l j)
      rw [← h₁, Measure.map_map hR₂ hR₁] at h₂
      simpa only [Function.comp_def, hl] using h₂

end HalfSpaceKPZ
