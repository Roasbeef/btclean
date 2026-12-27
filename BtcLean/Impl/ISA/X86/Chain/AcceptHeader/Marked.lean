import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Marked
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Inside

/-!
  # The memory in the loop that marks entries in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `Marked.less`: the number of requests has an upper bound.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState HeaderIndex HeaderIndexAt Unused setParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory in the loop. The index has another set of changed entries, and the state is
fresh. -/
structure Marked (p : Permissions) (H : Heap (UserData p)) (fs c : Word) (I : HeaderIndex)
    (x : BlockHeader) (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m heap : Memory) :
    Prop where
  /-- The frame and the block hash. -/
  now : Inside p H fs x R d [] r m heap
  /-- The index. -/
  index : ∃ t key, HeaderIndexAt (user p) H c (I.withChanged t key) heap ∧
    ∀ s ∈ setParts (c + 2176#64) t.list,
      s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m s
  /-- The state. -/
  fresh : FreshState (user p) H (r 2) heap

variable {p : Permissions} {H : Heap (UserData p)} {I : HeaderIndex} {x : BlockHeader}
  {fs c : Word} {R : List (Word × Nat)} {d e : Nat} {r : Nat → Word} {m heap : Memory}

/-- A larger number of requests. -/
theorem Marked.less (h : Marked p H fs c I x R d r m heap) (le : d ≤ e) :
    Marked p H fs c I x R e r m heap := ⟨h.now.less le, h.index, h.fresh⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
