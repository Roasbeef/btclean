import BtcLean.Impl.ISA.RV64.Chain.BtcdLock

/-!
  # The local variables of btcd's getReorganizeNodes

  The function keeps its arguments, the two lists and the fork in its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The function has started with the registers `u`. The list of the nodes to
detach is at `D`, and the list of those to attach at `L`. The last common node of
both chains is `f`. Nobody has the locks. -/
structure ReorgSlots (u : Nat → Word) (i v D L f : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551528#64) 8 = u 1
  /-- The first list. -/
  detach : readLE m (u 2 + 18446744073709551584#64) 8 = D
  /-- The second list. -/
  attach : readLE m (u 2 + 18446744073709551592#64) 8 = L
  /-- The fork. -/
  fork : readLE m (u 2 + 18446744073709551600#64) 8 = f
  /-- The BlockChain. -/
  chain : readLE m (u 2 + 8#64) 8 = u 10
  /-- The new node. -/
  node : readLE m (u 2 + 16#64) 8 = u 11
  /-- The lock of the index. -/
  free : LockAt m (i + 24#64) 0#64 0#64 0#64
  /-- The lock of the view. -/
  free' : readLE m v 4 = 0#64

/-- Unchanged memory keeps them. The locks are free again. -/
theorem ReorgSlots.same {u : Nat → Word} {i v D L f : Word} {m heap : Memory}
    (h : ReorgSlots u i v D L f m) (one : Same (u 2 + 18446744073709551528#64, 8) m heap)
    (two : Same (u 2 + 18446744073709551584#64, 24) m heap)
    (three : Same (u 2 + 8#64, 16) m heap) (four : LockAt heap (i + 24#64) 0#64 0#64 0#64)
    (five : readLE heap v 4 = 0#64) : ReorgSlots u i v D L f heap where
  back := (one.read (by region)).trans h.back
  detach := (two.read (by region)).trans h.detach
  attach := (two.read (by region)).trans h.attach
  fork := (two.read (by region)).trans h.fork
  chain := (three.read (by region)).trans h.chain
  node := (three.read (by region)).trans h.node
  free := four
  free' := five

end BtcLean.Impl.ISA.RV64.Chain
