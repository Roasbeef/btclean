import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootJumps
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The runtime calls of payToPubKeyHashScript on RV64

  For a program of 20 bytes, btcd builds the script of 25 bytes with three
  appends. The compiler turned them into one object of three bytes, a call of
  growslice, a call of growsliceBuf that uses a buffer of 32 bytes in the
  frame, and a call of moveSliceNoScan that copies the result to the heap.

  The contracts state the numbers of this one function. The capacity of 24 is
  the size class of 23 bytes.

  Checked claims:
  * The trampolines of the linker reach the four functions with the same
    arguments.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (Hops)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The reply has a new object of `n` bytes in register 10. -/
def Gives (p : Permissions) (H : GoHeap) (n : Nat) (s t : State) : Prop :=
  Span p.readable (t.regs 10) n ∧ Span p.writable (t.regs 10) n ∧
    (∀ i, i < n → ¬H.live s.mem (t.regs 10 + word i)) ∧
    ∀ i, i < n → H.live t.mem (t.regs 10 + word i)

/-- newobject returns an object of three bytes. -/
def MakesHeader (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdRV64NewObjectBase btcdRV64NewObject I start s →
    s.regs 10 = btcdRV64Bytes3TypeBase →
    Text.Mapped btcdRV64Bytes3TypeBase btcdRV64Bytes3Type s.mem →
    Span p.readable btcdRV64Bytes3TypeBase btcdRV64Bytes3Type.size →
    H.charge 3 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Gives p H 3 s t ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 8)] (H.charge 3) s.mem t.mem

/-- growslice moves a full slice of three bytes to an array with room for 24. -/
def GrowsHeader (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdRV64GrowSliceBase btcdRV64GrowSlice I start s →
    s.regs 11 = 23 → s.regs 12 = 3 → s.regs 13 = 20 → s.regs 14 = btcdRV64ByteTypeBase →
    Text.Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem →
    Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size →
    Source p H ⟨s.regs 2, depth, 48⟩ s.mem (s.regs 10) 3 → H.charge 24 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 11 = 23 ∧ t.regs 12 = 24 ∧ Gives p H 24 s t ∧
      (∀ i, i < 3 → t.mem (t.regs 10 + word i) = s.mem (s.regs 10 + word i)) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 40)] (H.charge 24) s.mem t.mem

/-- growsliceBuf moves the first 23 bytes of an array to the given buffer of
32 bytes. -/
def GrowsBuffer (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State) (off : Nat),
    GoEnter p H depth (off + 32) btcdRV64GrowSliceBufBase btcdRV64GrowSliceBuf I start s →
    s.regs 11 = 25 → s.regs 12 = 24 → s.regs 13 = 2 → s.regs 14 = btcdRV64ByteTypeBase →
    s.regs 15 = s.regs 2 + word off → s.regs 16 = 32 → 64 ≤ off →
    Text.Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem →
    Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size →
    Source p H ⟨s.regs 2, depth, off + 32⟩ s.mem (s.regs 10) 24 →
    Answers lib s fun t => Back s t ∧ t.regs 10 = s.regs 2 + word off ∧ t.regs 11 = 25 ∧
      t.regs 12 = 32 ∧
      (∀ i, i < 23 → t.mem (s.regs 2 + word off + word i) = s.mem (s.regs 10 + word i)) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 56), (s.regs 2 + word off, 32)] 0
        s.mem t.mem

/-- moveSliceNoScan copies a slice of 25 bytes and its room of 32 bytes from
the frame to the heap. -/
def MovesSlice (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State) (off : Nat),
    GoEnter p H depth (off + 32) btcdRV64MoveSliceNoScanBase btcdRV64MoveSliceNoScan I start s →
    s.regs 10 = 1 → s.regs 11 = s.regs 2 + word off → s.regs 12 = 25 → s.regs 13 = 32 →
    40 ≤ off → H.charge 32 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 11 = 25 ∧ t.regs 12 = 32 ∧ Gives p H 32 s t ∧
      (∀ i, i < 32 → t.mem (t.regs 10 + word i) = s.mem (s.regs 2 + word off + word i)) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] (H.charge 32) s.mem t.mem

variable {p : Permissions} {I : Word → Prop} {start : Memory}

/-- Run the two instructions of a linked trampoline. -/
local macro "slice_hop " code:ident : tactic =>
  `(tactic|
    (intro m r same
     have text := fun i hi => (same _ (($code).2.1.2 i hi)).trans (($code).2.2 i hi)
     have ex := ($code).1
     dsimp only at text ex
     change Text.Mapped _ _ m at text
     rv_block text
     exact ⟨_, .refl, by dsimp only; decide, fun k ne => by simp [put_apply, ne], rfl⟩))

/-- The trampoline to newobject. -/
theorem hopHeader
    (code : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)) :
    Hops p I start btcdRV64NewObjectTrampolineBase btcdRV64NewObjectBase := by
  slice_hop code

/-- The trampoline to growslice. -/
theorem hopGrow
    (code : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline)) :
    Hops p I start btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceBase := by
  slice_hop code

/-- The trampoline to growsliceBuf. -/
theorem hopBuffer
    (code : Linked p I start
      (btcdRV64GrowSliceBufTrampolineBase, btcdRV64GrowSliceBufTrampoline)) :
    Hops p I start btcdRV64GrowSliceBufTrampolineBase btcdRV64GrowSliceBufBase := by
  slice_hop code

/-- The trampoline to moveSliceNoScan. -/
theorem hopMoveSlice
    (code : Linked p I start
      (btcdRV64MoveSliceNoScanTrampolineBase, btcdRV64MoveSliceNoScanTrampoline)) :
    Hops p I start btcdRV64MoveSliceNoScanTrampolineBase btcdRV64MoveSliceNoScanBase := by
  slice_hop code

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
