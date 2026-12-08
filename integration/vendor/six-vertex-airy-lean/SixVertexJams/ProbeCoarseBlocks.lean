import SixVertexJams.ProbePath
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Independent blocks of the interpolated probe walk
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

/-- Restricting a finite iid vector to any injectively chosen coordinates preserves the product law. -/
theorem probeProductMeasure_map_coordinates (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} {ι : Type*} [Fintype ι] (g : ι → Fin n) (hg : Function.Injective g) :
    (probeProductMeasure W hlam n).map (fun x i => x (g i)) =
      Measure.pi (fun _ : ι => (stepPMF W hlam).toMeasure) := by
  let μ := (stepPMF W hlam).toMeasure
  have hI : iIndepFun (fun i (x : Fin n → ℕ) => x i) (probeProductMeasure W hlam n) :=
    iIndepFun_pi (X := fun _ : Fin n => (id : ℕ → ℕ)) (fun _ => measurable_id.aemeasurable)
  have hM : ∀ i : ι, Measurable (fun x : Fin n → ℕ => x (g i)) := fun _ => measurable_pi_apply _
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hM i).aemeasurable)).mp (hI.precomp hg)
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => μ) (g i)).map_eq

private theorem measurePreserving_pi_uncurry {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℕ)).symm
      (Measure.pi (fun i => Measure.pi (fun _ : κ i => μ)))
      (Measure.pi (fun _ : Σ i, κ i => μ)) := by
  let e := (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℕ)).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h : e ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h i => h i.1 i.2⟩
  rw [e.map_apply, h, Measure.pi_pi, Fintype.prod_sigma]
  simp_rw [Measure.pi_pi]

/-- The index of an increment in block (i), counting blocks of identical length. -/
def blockCoordinate {M n q : ℕ} (h : M * q ≤ n) (i : Fin M) (j : Fin q) : Fin n :=
  ⟨i.val * q + j.val, by
    have h₁ : i.val * q + j.val < (i.val + 1) * q := by rw [Nat.add_mul, one_mul]; omega
    exact h₁.trans_le ((Nat.mul_le_mul_right q (Nat.succ_le_of_lt i.isLt)).trans h)⟩

private theorem blockCoordinate_injective {M n q : ℕ} (h : M * q ≤ n) :
    Function.Injective (fun z : Σ _ : Fin M, Fin q => blockCoordinate h z.1 z.2) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ he
  have hx : i.val * q + j.val = k.val * q + l.val := congrArg Fin.val he
  have hlt {i k : Fin M} {j l : Fin q} (h : i.val < k.val) : i.val * q + j.val < k.val * q + l.val := by
    have H := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at H
    omega
  have hi : i = k := by
    apply Fin.ext
    apply le_antisymm
    · exact le_of_not_gt fun h' => (hlt (j := l) (l := j) h').ne hx.symm
    · exact le_of_not_gt fun h' => (hlt (j := j) (l := l) h').ne hx
  subst k
  have hjl : j = l := Fin.ext (by omega)
  subst l
  rfl

/-- Keep the first (Mq) increments as (M) consecutive blocks of length (q). -/
def probeBlocks {M n q : ℕ} (h : M * q ≤ n) (x : Fin n → ℕ) (i : Fin M) (j : Fin q) : ℕ :=
  x (blockCoordinate h i j)

theorem probeProductMeasure_map_probeBlocks (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {M n q : ℕ} (h : M * q ≤ n) :
    (probeProductMeasure W hlam n).map (probeBlocks h) =
      Measure.pi (fun _ : Fin M => probeProductMeasure W hlam q) := by
  let μ := (stepPMF W hlam).toMeasure
  let g (z : Σ _ : Fin M, Fin q) : Fin n := blockCoordinate h z.1 z.2
  let e := MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin q) => ℕ)
  have he : probeBlocks h = e ∘ (fun x z => x (g z)) := rfl
  rw [he, ← Measure.map_map e.measurable (measurable_of_countable _),
    probeProductMeasure_map_coordinates W hlam g (blockCoordinate_injective h)]
  exact ((measurePreserving_pi_uncurry (ι := Fin M) (κ := fun _ => Fin q) μ).symm e.symm).map_eq

/-- Standardized block endpoints extracted from the actual walk. -/
def probeStandardBlocks (W : Weights) (lam : ℝ) {M n q : ℕ} (h : M * q ≤ n)
    (x : Fin n → ℕ) (i : Fin M) : ℝ := standardizedEndpoint W lam q (∑ j, probeBlocks h x i j)

theorem probeProductMeasure_map_standardBlocks (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {M n q : ℕ} (h : M * q ≤ n) :
    (probeProductMeasure W hlam n).map (probeStandardBlocks W lam h) =
      Measure.pi (fun _ : Fin M => probeBlockMeasure W lam q) := by
  let F (x : Fin M → Fin q → ℕ) (i : Fin M) := standardizedEndpoint W lam q (∑ j, x i j)
  have he : probeStandardBlocks W lam h = F ∘ probeBlocks h := rfl
  rw [he, ← Measure.map_map (measurable_of_countable F) (measurable_of_countable (probeBlocks h)),
    probeProductMeasure_map_probeBlocks W hlam h]
  unfold F
  have hMap := Measure.pi_map_pi (μ := fun _ : Fin M => probeProductMeasure W hlam q)
    (f := fun _ (x : Fin q → ℕ) => standardizedEndpoint W lam q (∑ j, x j))
    (fun _ => (measurable_of_countable _).aemeasurable)
  rw [hMap]
  simp_rw [← probeBlockMeasure_eq_map W hlam]

/-- The fraction of increments in each complete block of a fixed mesh. -/
def completeBlockFraction (M n : ℕ) : ℝ := ((n / M : ℕ) : ℝ) / (n : ℝ)

theorem tendsto_completeBlockFraction {M : ℕ} (hM : 0 < M) :
    Tendsto (completeBlockFraction M) atTop (𝓝 (1 / (M : ℝ))) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp hN).const_sub (1 / (M : ℝ))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hD : (n : ℝ) < ((n / M : ℕ) + 1) * (M : ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm M] using Nat.lt_mul_div_succ n hM)
    change 1 / (M : ℝ) - (n : ℝ)⁻¹ ≤ ((n / M : ℕ) : ℝ) / n
    field_simp [hMr.ne', hnR.ne']
    nlinarith only [hD]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hD : ((n / M : ℕ) : ℝ) * (M : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n M
    change ((n / M : ℕ) : ℝ) / n ≤ 1 / (M : ℝ)
    exact (div_le_div_iff₀ hnR hMr).mpr (by simpa only [one_mul] using hD)

end

end SixVertexJams.Probe
