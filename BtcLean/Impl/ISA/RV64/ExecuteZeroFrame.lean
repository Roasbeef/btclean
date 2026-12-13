import BtcLean.Impl.ISA.RV64.ExecuteZeroCall

/-!
  # Frames around the RV64 dispatcher

  The previous parser frame accounts for the opcode call. The
  dispatcher needs 48 more bytes below it. The caller's saved link
  lies between the dispatcher link and the argument spill slots.

  Checked claims:
  * The stack guard checked on the parser path suffices for dispatch.
  * The stack is empty on dispatcher entry.
  * The push preserves the opcode link, caller inputs and code.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State}

/-- The dispatcher reserves 104 bytes below the opcode frame. -/
def dispatchBase (old : Word) : Word := child old + (-48)

/-- Restoring the dispatcher stack pointer reaches the opcode frame. -/
theorem dispatch_top (old : Word) : dispatchBase old + 104 = opcodeBase old := by
  unfold dispatchBase opcodeBase
  rw [BitVec.add_assoc]
  rfl

/-- The dispatcher frame and outgoing argument slots are accessible
and disjoint from the live regions and the two objects used in OP_0. -/
structure DispatchStack (p : Permissions) (live : Word → Prop) (old vm main : Word) : Prop where
  /-- The dispatcher can read both saved links. -/
  read : Span p.readable (dispatchBase old) 136
  /-- The stack accepts the link and argument stores. -/
  write : Span p.writable (dispatchBase old) 136
  /-- The saved links are word aligned. -/
  aligned : (dispatchBase old).toNat % 8 = 0
  /-- Live ranges outside the constructor miss the nested frame. -/
  outside : ∀ a n, Span live a n → DisjointRead old 296 a n →
    DisjointRead (dispatchBase old) 136 a n
  /-- The engine is separate from the deeper frame. -/
  engine : DisjointRead (dispatchBase old) 136 vm 440
  /-- The first stack item is separate from the deeper frame. -/
  item : DisjointRead (dispatchBase old) 136 main 24

/-- A guard below the parser stack pointer is also below the opcode
stack pointer where the dispatcher checks for room. -/
theorem dispatchRoom {guard : Word} (stack : Span p.writable (child old) 248)
    (room : guard.toNat < (child old).toNat) :
    guard.toNat < (dispatchBase old + 104).toNat := by
  have bound := stack.1
  rw [dispatch_top, opcodeBase, BitVec.toNat_add, Nat.mod_eq_of_lt (by
    change (child old).toNat + 56 < 2 ^ 64
    omega)]
  exact room.trans (Nat.lt_add_of_pos_right (by decide))

/-- The empty main stack header survives the tokenizer and all
prologue writes up to dispatchOpcode. -/
theorem dispatchEmpty (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    SliceAt (dispatchMemory s.mem old vm ra op) (vm + 288) main 0 1003 := by
  have keep (off : Word) (fits : off.toNat + 8 ≤ 440)
      (sep : ∀ i : Fin 8, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :=
    dispatchMemory_read clear fits (DisjointRead.atOffsets vm sep) s.mem ra op
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, keep]
  simpa only [SliceAt, BitVec.add_assoc] using h.headers.2.2.1

/-- The exact memory at the instruction following the first OP_0 call. -/
def afterZero (heap : Memory) (old vm main ra : Word) : Memory :=
  zeroReturn (dispatchMemory heap old vm ra 0) (dispatchBase old)
    (btcdRV64ExecuteOpcodeBase + 690) 0 vm main

/-- The opcode method can reload its link despite the use of its
argument slots by the dispatcher. -/
theorem afterZero_link (frame : DispatchStack p live old vm main) (heap : Memory) (ra : Word) :
    readLE (afterZero heap old vm main ra) (opcodeBase old) 8 = btcdRV64EngineStepBase + 214 := by
  have depth := (frame.engine.flip.storeField 296 8 (by decide)).field 104 8 (by decide)
  have item := frame.item.flip.field 104 8 (by decide)
  unfold afterZero zeroReturn
  rw [← dispatch_top]
  erw [pushedZero_read depth item]
  simp (disch := decide) only [zeroFrame, dispatchStores, DisjointRead.read_field]
  rw [show dispatchBase old + 104#64 = opcodeBase old from dispatch_top old]
  suffices readLE (dispatchMemory heap old vm ra 0) (opcodeBase old + 0) 8 =
      btcdRV64EngineStepBase + 214 by simpa using this
  simp (disch := decide) only [dispatchMemory, opcodeStores, DisjointRead.read_field,
    Scan.read_eight]

/-- The first stack item misses every previously live region. -/
theorem itemApart {a : Word} {n : Nat}
    (items : Allocated p (roots live vm pair) old main (24 * 1003)) (span : Span live a n) :
    DisjointRead main 24 a n := by
  have sep := items.apart (span.mono fun _ h => Or.inl (Or.inl h))
  simpa using sep.storeField 0 24 (by decide)

/-- The first stack item is separate from the engine. -/
theorem itemEngine (h : Success p live old vm pair m r script 0 cap main alt s) :
    DisjointRead main 24 vm 440 := by
  have items := h.2.2.2.2.2.2.2.1
  have sep := items.apart ((returnedFrame h).engine.protectedSpan.mono fun _ h => Or.inl h)
  simpa using sep.storeField 0 24 (by decide)

/-- The live inputs outside the constructor frame survive the first
OP_0 push and both returns. -/
theorem afterZero_kept (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : DispatchStack p live old vm main) (ra : Word) :
    Preserved live old 296 m (afterZero s.mem old vm main ra) := by
  intro a n alive outside
  have data := returnedFrame h
  have depth := (data.engine.apart alive).storeField 296 8 (by decide)
  have item := itemApart h.2.2.2.2.2.2.2.1 alive
  have keep := dispatchMemory_kept free data.kept data.engine ra 0
  exact (pushedZero_read depth item _).trans
    ((zeroFrame_framed _ _ _ _ _ _ _ (frame.outside a n alive outside)).trans
      (keep a n alive outside))

end BtcLean.Impl.ISA.RV64.Execute
