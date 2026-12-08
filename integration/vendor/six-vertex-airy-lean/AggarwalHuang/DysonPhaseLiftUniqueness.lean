import AggarwalHuang.DysonPhaseLocalInverse
import Mathlib.Topology.Connected.Clopen

/-!
# Uniqueness of continuous lifts of the actual regular phase

On a connected parameter space, continuous phase lifts agreeing at
one point coincide throughout whenever one lift stays above the real
axis and avoids the saddle. Local holomorphic inverse charts make
their equalizer open, and continuity makes it closed.
-/

namespace AggarwalHuang

open Set Filter Complex
open scoped Topology

noncomputable section

theorem finiteDysonPhase_lift_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W Z : C(A,ℂ))
    (hUpper : ∀ a,0 < (W a).im) (hOff : ∀ a,W a ≠ stieltjesSpectralPoint u v)
    (hPhase : ∀ a,finiteDysonPhase t (dysonGraphEdge t x u v) x (W a)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (Z a))
    (a₀ : A) (hSame : W a₀=Z a₀) : W=Z := by
  let S := {a : A | W a=Z a}
  have hClosed : IsClosed S := isClosed_eq W.continuous Z.continuous
  have hOpen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨G,hG,hSource,-,-,-,-,-⟩ :=
      exists_finiteDysonPhase_localInverse x ht hv hMass (hUpper a) (hOff a)
    have hZSource : Z a ∈ G.source := ha ▸ hSource
    have hNW : ∀ᶠ b in 𝓝 a,W b ∈ G.source :=
      W.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hSource)
    have hNZ : ∀ᶠ b in 𝓝 a,Z b ∈ G.source :=
      Z.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hZSource)
    filter_upwards [hNW,hNZ] with b hbW hbZ
    exact G.injOn hbW hbZ (by rw [hG]; exact hPhase b)
  have hAll : S=univ := (show IsClopen S from ⟨hClosed,hOpen⟩).eq_univ ⟨a₀,hSame⟩
  ext a
  exact (show a ∈ S from hAll.symm ▸ mem_univ a)

end
end AggarwalHuang
