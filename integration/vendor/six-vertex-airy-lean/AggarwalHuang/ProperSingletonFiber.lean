import Mathlib.Topology.Maps.Proper.Basic

/-!
# Convergence through a closed map with a singleton fiber

Closedness removes the image of the complement of any neighborhood
of the unique fiber point. Convergence of the mapped curve therefore
forces convergence of the curve itself.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

theorem tendsto_of_isClosedMap_of_singleton_fiber
    {E X α : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hClosed : IsClosedMap f) {x : E} {y : X}
    (hFiber : ∀ z : E,f z=y → z=x) {l : Filter α} (W : α → E)
    (hImage : Tendsto (fun q => f (W q)) l (𝓝 y)) : Tendsto W l (𝓝 x) := by
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨U,hUS,hU,hxU⟩ := mem_nhds_iff.mp hS
  have hy : y ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨z,hz,hzy⟩
    exact hz ((hFiber z hzy).symm ▸ hxU)
  have hV : IsOpen (f '' Uᶜ)ᶜ := (hClosed Uᶜ hU.isClosed_compl).isOpen_compl
  filter_upwards [hImage.eventually (hV.mem_nhds hy)] with q hq
  apply hUS
  by_contra hOut
  exact hq ⟨W q,hOut,rfl⟩

theorem tendsto_of_isProperMap_of_singleton_fiber
    {E X α : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hp : IsProperMap f) {x : E} {y : X}
    (hFiber : ∀ z : E,f z=y → z=x) {l : Filter α} (W : α → E)
    (hImage : Tendsto (fun q => f (W q)) l (𝓝 y)) : Tendsto W l (𝓝 x) :=
  tendsto_of_isClosedMap_of_singleton_fiber hp.isClosedMap hFiber W hImage

end
end AggarwalHuang
