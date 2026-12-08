import SixVertexJams.GridTransfer
import SixVertexJams.TransferSymmetry

/-!
# Symmetry in the row and column rapidities
-/

namespace SixVertexJams.Inhomogeneous

theorem partition_row_perm {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (e : Equiv.Perm (Fin N)) :
    partition P (xi ∘ e) zeta = partition P xi zeta := by
  rw [← Transfer.chain_rowKernel_eq_partition, ← Transfer.chain_rowKernel_eq_partition]
  exact congrFun (congrFun (Transfer.verticalChain_perm P xi zeta e) (fun _ => false)) (fun _ => true)

theorem partition_column_perm {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (e : Equiv.Perm (Fin N)) :
    partition P xi (zeta ∘ e) = partition P xi zeta :=
  partition_column_perm_of_row_perm P xi zeta e (partition_row_perm P)

end SixVertexJams.Inhomogeneous
