import BtcLean.Impl.ISA.X86.LoopGuarded
import BtcLean.Impl.ISA.X86.LoopProgramCalls
import BtcLean.Impl.ISA.X86.LoopRedeemLibrary
import BtcLean.Impl.ISA.X86.WireCalls

/-!
  # The contracts for witness programs with a guarded heap on x86-64

  Checked claims:
  * If a library meets the contracts of verifyWitnessProgram and of the wire writers for a
    heap, it also meets them for the guarded view of this heap.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.GoHeap (guarded_le guarded_iff)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start : Memory}
  {s : State} {d fee depth slots : Nat} {base : Word} {code : Array (BitVec 8)}
  {result post : State → Prop}

/-- The guarded view of the heap. -/
local notation "G" => GoHeap.guarded H writerAssert p

private theorem weaken (h : Answers lib s result) (next : ∀ t, result t → post t) :
    Answers lib s post := ⟨h.1, h.2.1, fun t reply => next t (h.2.2 t reply)⟩

private theorem unguard (e : GoEnter p G depth slots base code I start s) :
    GoEnter p H depth slots base code I start s := ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩

private theorem fresh {o : Word} {n : Nat} {m heap : Memory} (h : New p H o n m heap) :
    New p G o n m heap := ⟨h.read, h.write, h.free, h.live⟩

/-- The contracts of verifyWitnessProgram hold for the guarded view of the heap. -/
theorem ProgramCalls.guarded (h : ProgramCalls p lib H d) :
    ProgramCalls p lib (H.guarded writerAssert p) d where
  makes I start s e type desc room :=
    weaken (h.makes I start s (unguard e) type desc (room.trans guarded_le)) fun _ r =>
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
        r.2.2.2.2.2.2.2.guarded⟩
  bytes I start s e h1 h2 h3 h4 h5 source room :=
    weaken (h.bytes I start s (unguard e) h1 h2 h3 h4 h5 (guarded_source ▸ source)
      (room.trans guarded_le)) fun _ ⟨r1, r2, r3, r4, r5, r6⟩ =>
        ⟨r1, r2, r3, fresh r4, r5, r6.guarded⟩
  buffers I start s off e h1 h2 h3 h4 h5 h6 h7 h8 source :=
    weaken (h.buffers I start s off (unguard e) h1 h2 h3 h4 h5 h6 h7 h8 (guarded_source ▸ source))
      fun _ ⟨r1, r2, r3, r4, r5, r6⟩ => ⟨r1, r2, r3, r4, r5, r6.guarded⟩
  copies I start s off e h1 h2 h3 h4 h5 room :=
    weaken (h.copies I start s off (unguard e) h1 h2 h3 h4 h5 (room.trans guarded_le))
      fun _ ⟨r1, r2, r3, r4, r5, r6⟩ => ⟨r1, r2, r3, fresh r4, r5, r6.guarded⟩
  moves I start s e := h.moves I start s (unguard e)
  scripts := h.scripts.guarded

/-- The contracts of the wire writers hold for the guarded view of the heap. -/
theorem _root_.BtcLean.Impl.ISA.X86.WireCalls.guarded (h : WireCalls p lib H d fee) :
    WireCalls p lib (H.guarded writerAssert p) d fee where
  script I start msg input s e table sink h1 h2 h3 h4 source h5 h6 room :=
    weaken (h.script I start msg input s (unguard e) table sink.unguard h1 h2 h3 h4
      (guarded_source ▸ source) h5 h6 (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩
  output I start msg s e table sink h1 h2 h3 h4 record h5 source h6 room :=
    weaken (h.output I start msg s (unguard e) table sink.unguard h1 h2 h3 h4
      (guarded_source ▸ record) h5 (guarded_source ▸ source) h6 (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩

end BtcLean.Impl.ISA.X86.Loop
