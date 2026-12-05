module

public import HalfSpaceKPZ.Polymer.AiryTopBlockGibbsProjections
public import HalfSpaceKPZ.Probability.ResamplingLawLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Passing finite Hermite top-block resampling laws to the Airy law -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

private def unpackRankedPaths (d : ℕ) (f : C(Fin (d+1) × ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  f.comp ⟨fun t ↦ (⟨min i d,Nat.lt_succ_of_le (min_le_right i d)⟩,t),continuous_const.prodMk continuous_id⟩

private theorem continuous_unpackRankedPaths (d : ℕ) : Continuous (unpackRankedPaths d) :=
  continuous_pi fun _ ↦ ContinuousMap.continuous_precomp _

private theorem unpack_restrictRankedPaths_apply {d i : ℕ} (hi : i ≤ d) (f : ℕ → C(ℝ,ℝ)) :
    unpackRankedPaths d (restrictRankedPaths d f) i = f i := by
  ext t
  change f (min i d) t = f i t
  rw [min_eq_left hi]

/-- Read the finite Hermite Gibbs exterior in the same topology as the
finite projection of the Airy exterior. -/
def finiteRankTopBlockExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) (f : C(Fin (m+1+k+1) × ℝ,ℝ)) :
    AiryTopBlockPrefixExterior m k a T :=
  airyTopBlockExteriorPrefix m k a T (airyTopBlockExterior m a T (unpackRankedPaths (m+1+k) f))

theorem continuous_finiteRankTopBlockExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (finiteRankTopBlockExterior m k a T) := by
  have h : Continuous (airyTopBlockExteriorPrefix m k a T) :=
    (continuous_pi (fun i : Fin (k+1) ↦ (continuous_apply i.val).comp continuous_fst)).prodMk continuous_snd
  exact h.comp ((continuous_airyTopBlockExterior m a T).comp (continuous_unpackRankedPaths (m+1+k)))

/-- Read the top Hermite block on the translated compact interval. -/
def finiteRankTopBlockWindow (m k : ℕ) (a : ℝ) (T : ℝ≥0) (f : C(Fin (m+1+k+1) × ℝ,ℝ)) :
    AiryTopBlockWindow m T :=
  airyTopBlockWindow m a T (unpackRankedPaths (m+1+k) f)

theorem continuous_finiteRankTopBlockWindow (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (finiteRankTopBlockWindow m k a T) :=
  (continuous_airyTopBlockWindow m a T).comp (continuous_unpackRankedPaths (m+1+k))

theorem finiteRankTopBlockExterior_lower_apply (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : C(Fin (m+1+k+1) × ℝ,ℝ)) (i : Fin (k+1)) (t : ℝ) :
    (finiteRankTopBlockExterior m k a T f).1 i t =
      f (⟨m+1+i.val,by have := i.isLt; omega⟩,t) := by
  change f (⟨min (m+1+i.val) (m+1+k),_⟩,t) = _
  have hi : m+1+i.val ≤ m+1+k := by have h := i.isLt; omega
  exact congrArg (fun j : Fin (m+1+k+1) ↦ f (j,t)) (Fin.ext (min_eq_left hi))

theorem finiteRankTopBlockExterior_upper_apply (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : C(Fin (m+1+k+1) × ℝ,ℝ)) (i : Fin (m+1)) (t : (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)) :
    (finiteRankTopBlockExterior m k a T f).2 i t = f (⟨i.val,by have := i.isLt; omega⟩,t.val) := by
  change f (⟨min i.val (m+1+k),_⟩,t.val) = _
  have hi : i.val ≤ m+1+k := by have h := i.isLt; omega
  exact congrArg (fun j : Fin (m+1+k+1) ↦ f (j,t.val)) (Fin.ext (min_eq_left hi))

theorem finiteRankTopBlockWindow_apply (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : C(Fin (m+1+k+1) × ℝ,ℝ)) (i : Fin (m+1)) (t : Iic T) :
    (finiteRankTopBlockWindow m k a T f) i t = f (⟨i.val,by have := i.isLt; omega⟩,a+(t.val:ℝ)) := by
  change f (⟨min i.val (m+1+k),_⟩,a+(t.val:ℝ)) = _
  have hi : i.val ≤ m+1+k := by have h := i.isLt; omega
  exact congrArg (fun j : Fin (m+1+k+1) ↦ f (j,a+(t.val:ℝ))) (Fin.ext (min_eq_left hi))

theorem finiteRankTopBlockExterior_restrictRankedPaths (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) :
    finiteRankTopBlockExterior m k a T (restrictRankedPaths (m+1+k) f) =
      airyTopBlockExteriorPrefix m k a T (airyTopBlockExterior m a T f) := by
  apply Prod.ext
  · funext i
    exact unpack_restrictRankedPaths_apply (by have := i.isLt; omega) f
  · funext i
    change ((unpackRankedPaths (m+1+k) (restrictRankedPaths (m+1+k) f)) i.val).restrict _ = (f i.val).restrict _
    rw [unpack_restrictRankedPaths_apply (by have := i.isLt; omega)]

theorem finiteRankTopBlockWindow_restrictRankedPaths (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) :
    finiteRankTopBlockWindow m k a T (restrictRankedPaths (m+1+k) f) = airyTopBlockWindow m a T f := by
  funext i
  unfold finiteRankTopBlockWindow airyTopBlockWindow
  rw [unpack_restrictRankedPaths_apply (by have := i.isLt; omega)]

/-- The finite Hermite block identity and almost-everywhere joint kernel
limit imply the corresponding Airy identity with the entire exterior. -/
theorem parabolicAiryTopBlockBrownianGibbs_of_finiteHermite
    (κ : ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0), 0 < T → ℕ →
      Kernel (AiryTopBlockPrefixExterior m k a T) (AiryTopBlockWindow m T))
    [∀ m k a T hT n, IsMarkovKernel (κ m k a T hT n)]
    (hFinite : ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := finiteRankTopBlockExterior m k a T
      let I := finiteRankTopBlockWindow m k a T
      ∀ᶠ n in atTop, (parabolicHermiteFiniteRankPathLaw (m+1+k) n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((parabolicHermiteFiniteRankPathLaw (m+1+k) n).toMeasure.map E).compProd (κ m k a T hT n))
    (hKernel : ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := finiteRankTopBlockExterior m k a T
      ∀ᵐ f ∂(parabolicAiryFiniteRankPathLaw (m+1+k)).toMeasure,
        Tendsto (fun p : ℕ × C(Fin (m+1+k+1) × ℝ,ℝ) ↦ ((κ m k a T hT p.1) (E p.2)).toProbabilityMeasure)
          (atTop ×ˢ 𝓝 f) (𝓝 ((airyTopBlockPrefixBridgeKernel m k a hT (E f)).toProbabilityMeasure))) :
    ParabolicAiryTopBlockBrownianGibbs := by
  apply parabolicAiryTopBlockBrownianGibbs_of_prefix
  intro m k a T hT
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  have h := map_eq_compProd_of_ae_varying_kernel (tendsto_parabolicHermiteFiniteRankPathLaw (m+1+k))
    (continuous_finiteRankTopBlockExterior m k a T) (continuous_finiteRankTopBlockWindow m k a T)
    (κ m k a T hT) (airyTopBlockPrefixBridgeKernel m k a hT) (hKernel m k a T hT) (hFinite m k a T hT)
  let E := finiteRankTopBlockExterior m k a T
  let I := finiteRankTopBlockWindow m k a T
  have mE : Measurable E := (continuous_finiteRankTopBlockExterior m k a T).measurable
  have mI : Measurable I := (continuous_finiteRankTopBlockWindow m k a T).measurable
  change (parabolicAiryFiniteRankPathLaw (m+1+k)).toMeasure.map (fun f ↦ (E f,I f)) = _ at h
  rw [parabolicAiryFiniteRankPathLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (mE.prodMk mI) (measurable_restrictRankedPaths _),
    Measure.map_map mE (measurable_restrictRankedPaths _)] at h
  have hE : E ∘ restrictRankedPaths (m+1+k) =
      airyTopBlockExteriorPrefix m k a T ∘ airyTopBlockExterior m a T :=
    funext (finiteRankTopBlockExterior_restrictRankedPaths m k a T)
  have hPair : (fun f ↦ (E f,I f)) ∘ restrictRankedPaths (m+1+k) = fun f ↦
      (airyTopBlockExteriorPrefix m k a T (airyTopBlockExterior m a T f),airyTopBlockWindow m a T f) :=
    funext fun f ↦ Prod.ext (finiteRankTopBlockExterior_restrictRankedPaths m k a T f)
      (finiteRankTopBlockWindow_restrictRankedPaths m k a T f)
  rw [hE,hPair] at h
  exact h

end HalfSpaceKPZ.Polymer
