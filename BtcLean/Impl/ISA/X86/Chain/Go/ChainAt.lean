import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # A block chain of btcd as an interface value on x86-64

  The nodes of the block index have the same layout as on RV64. The header
  checks get a node as an interface value with the methods of `HeaderCtx`. Only
  the address of the table of these methods differs.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Given)

/-- The address of the methods of a node for the interface HeaderCtx. -/
abbrev nodeTable : Word := 0xb13200#64

/-- The address of the methods of a BlockChain for the interface ChainCtx. -/
abbrev chainTable : Word := 0xb14f50#64

/-- The interface value with the words `t` and `a` holds the last block of a
chain. It is nil for the empty chain. -/
def CtxAt (G : Program) (S : Given) (t a : Word) (l : List BlockHeader) : Prop :=
  ChainAt G.base S a l ∧ t = if l = [] then 0#64 else nodeTable

end BtcLean.Impl.ISA.X86.Go
