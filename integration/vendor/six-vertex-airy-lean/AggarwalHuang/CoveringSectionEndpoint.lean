import AggarwalHuang.CoveringIntervalLift

/-!
# Matching global covering sections with local branches and their endpoints

Two continuous lifts on a connected parameter space agree everywhere
once they agree at one point.  This identifies a global section with
an actual local branch and transfers any explicitly proved endpoint
limit.  A filter-neighborhood version gives the limit of the global
section itself when the local parameter set is eventually present.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

variable {E J K Z : Type*} [TopologicalSpace E] [TopologicalSpace J]
  [TopologicalSpace K] {f : E → J}

/-- A global section agrees with every continuous local lift of an
inclusion that meets it once on a connected parameter space. -/
theorem covering_section_comp_eq_local_lift [PreconnectedSpace K]
    (hf : IsCoveringMap f) (s : C(J,E)) (hs : ∀ j,f (s j)=j)
    (i : C(K,J)) (l : C(K,E)) (hl : ∀ q,f (l q)=i q)
    (q₀ : K) (hSame : s (i q₀)=l q₀) : s.comp i=l := by
  have hComp : f ∘ (s.comp i : K → E)=f ∘ l := by
    funext q
    change f (s (i q))=f (l q)
    rw [hs,hl]
  apply DFunLike.coe_injective
  exact hf.eq_of_comp_eq (s.continuous.comp i.continuous) l.continuous hComp q₀ hSame

/-- Any proved local endpoint limit transfers to the global section
restricted through the same parameter inclusion.  The observation
function requires no additional continuity premise. -/
theorem covering_section_tendsto_of_local_lift [PreconnectedSpace K]
    [TopologicalSpace Z] (hf : IsCoveringMap f) (s : C(J,E)) (hs : ∀ j,f (s j)=j)
    (i : C(K,J)) (l : C(K,E)) (hl : ∀ q,f (l q)=i q)
    (q₀ : K) (hSame : s (i q₀)=l q₀) (obs : E → Z)
    (F : Filter K) (z : Z) (hLimit : Tendsto (fun q => obs (l q)) F (𝓝 z)) :
    Tendsto (fun q => obs (s (i q))) F (𝓝 z) := by
  have hEq := covering_section_comp_eq_local_lift hf s hs i l hl q₀ hSame
  have hFun : (fun q => obs (s (i q)))=(fun q => obs (l q)) :=
    funext fun q => congrArg obs (congrFun (congrArg (fun p : C(K,E) => (p : K → E)) hEq) q)
  rwa [hFun]

/-- If the local parameter subset belongs to the limiting filter,
the same endpoint limit holds for the global section on the full
parameter space, rather than only on its local restriction. -/
theorem covering_section_tendsto_of_local_subset
    [TopologicalSpace Z] (hf : IsCoveringMap f) (s : C(J,E)) (hs : ∀ j,f (s j)=j)
    {S : Set J} (hS : IsPreconnected S) (l : C(S,E))
    (hl : ∀ q,f (l q)=q.val) (q₀ : S) (hSame : s q₀.val=l q₀)
    (obs : E → Z) (F : Filter J) (hSF : S ∈ F) (z : Z)
    (hLimit : Tendsto (fun q => obs (l q)) (F.comap (Subtype.val : S → J)) (𝓝 z)) :
    Tendsto (fun q => obs (s q)) F (𝓝 z) := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let i : C(S,J) := ⟨Subtype.val,continuous_subtype_val⟩
  have hRestricted := covering_section_tendsto_of_local_lift hf s hs i l hl q₀ hSame
    obs (F.comap (Subtype.val : S → J)) z hLimit
  have hGlobal : Tendsto (fun q => obs (s q))
      (Filter.map (Subtype.val : S → J) (F.comap (Subtype.val : S → J))) (𝓝 z) := by
    rw [tendsto_map'_iff]
    exact hRestricted
  rwa [Filter.map_comap_of_mem (show Set.range (Subtype.val : S → J) ∈ F by
    simpa only [Subtype.range_val] using hSF)] at hGlobal

/-- Explicit real-interval inclusion form of the matching theorem. -/
theorem covering_section_comp_inclusion_eq_convexReal_lift {S T : Set ℝ}
    (hS : Convex ℝ S) (hST : S ⊆ T) {f : E → T}
    (hf : IsCoveringMap f) (s : C(T,E)) (hs : ∀ j,f (s j)=j)
    (l : C(S,E)) (hl : ∀ q,f (l q)=ContinuousMap.inclusion hST q)
    (q₀ : S) (hSame : s (ContinuousMap.inclusion hST q₀)=l q₀) :
    s.comp (ContinuousMap.inclusion hST)=l := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
  exact covering_section_comp_eq_local_lift hf s hs (ContinuousMap.inclusion hST) l hl q₀ hSame

theorem covering_section_tendsto_of_convexReal_lift {S T : Set ℝ}
    [TopologicalSpace Z] (hS : Convex ℝ S) (hST : S ⊆ T) {f : E → T}
    (hf : IsCoveringMap f) (s : C(T,E)) (hs : ∀ j,f (s j)=j)
    (l : C(S,E)) (hl : ∀ q,f (l q)=ContinuousMap.inclusion hST q)
    (q₀ : S) (hSame : s (ContinuousMap.inclusion hST q₀)=l q₀)
    (obs : E → Z) (F : Filter S) (z : Z)
    (hLimit : Tendsto (fun q => obs (l q)) F (𝓝 z)) :
    Tendsto (fun q => obs (s (ContinuousMap.inclusion hST q))) F (𝓝 z) := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
  exact covering_section_tendsto_of_local_lift hf s hs (ContinuousMap.inclusion hST) l hl q₀ hSame
    obs F z hLimit

end
end AggarwalHuang
