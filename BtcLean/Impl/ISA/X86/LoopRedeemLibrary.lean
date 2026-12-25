import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.LoopLibrary

/-!
  # The library also serves the P2SH case of Step on x86-64

  Besides the calls of the opcodes a P2SH spend needs one more runtime call: Step
  appends the redeem script to the list of scripts.

  Checked claims:
  * The library that meets all contracts of the loop also meets this one.
  * The contract also holds for the guarded view of the heap.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Services

/-- The runtime of the model appends to the list of scripts. -/
theorem Services.redeem_services {p : Permissions} {A : GoBump writerAssert}
    (u : Usable p A) (d : Nat) :
    PayToHash.Grows p (loopLibrary A) A.heap d := by
  intro I start s e h1 h2 h3 type h5 h6 h7 h8
  have old := (spends (depth := d) (fee := 32) u).grows I start s e h1 h2 h3 type h5 h6 h7 h8
  refine Library.over_pass ?_ (Library.over_pass (no_reply e.run.pc (by decide)) old)
  unfold loopReply
  rw [ite_eq_right fun both => absurd (type.symm.trans both.2) (by decide),
    ite_eq_right fun four => absurd (e.run.pc.symm.trans four) (by decide)]

/-- The contract holds for the guarded view of the heap. -/
theorem PayToHash.Grows.guarded {p : Permissions} {lib : Library} {H : GoHeap} {d : Nat}
    (h : PayToHash.Grows p lib H d) : PayToHash.Grows p lib (H.guarded writerAssert p) d := by
  intro I start s e h1 h2 h3 h4 h5 h6 source room
  obtain ⟨ready, reply, all⟩ := h I start s ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩ h1 h2
    h3 h4 h5 h6 (guarded_source ▸ source) (room.trans GoHeap.guarded_le)
  refine ⟨ready, reply, fun t same => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := all t same
  exact ⟨r1, r2, r3, ⟨r4.read, r4.write, r4.free, r4.live⟩, r5, r6, r7.guarded⟩

end BtcLean.Impl.ISA.X86
