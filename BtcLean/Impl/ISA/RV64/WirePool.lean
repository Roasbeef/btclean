import BtcLean.Impl.ISA.GoGift
import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SpendImages

/-!
  # The buffers of btcd's serializer on RV64

  btcd keeps up to 1,024 buffers of eight bytes in the channel
  binarySerializer. The serializer receives one from the channel without
  blocking, and allocates a new one if the channel is empty. At the end it
  offers the buffer to the channel. The allocator also serves the four bytes
  that binary.Write uses.

  The channel operations and the allocator belong to the Go runtime. Their own
  instructions stay outside the proof.

  Checked claims:
  * A buffer that was free at some point was free at every earlier point.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A buffer of `n` bytes that was not in use at the first memory and is in use
at the second one. -/
def Granted (p : Permissions) (H : GoHeap) (b : Word) (n : Nat) (m heap : Memory) : Prop :=
  (n % 8 = 0 → b.toNat % 8 = 0) ∧ Span p.readable b n ∧ Span p.writable b n ∧
    (∀ i, i < n → ¬H.live m (b + word i)) ∧ ∀ i, i < n → H.live heap (b + word i)

variable {p : Permissions} {H : GoHeap} {b : Word} {n cost : Nat} {first m heap : Memory}

/-- The buffer was not in use before earlier steps either. -/
theorem Granted.earlier (h : Granted p H b n m heap) (e : H.Grown cost first m) :
    Granted p H b n first heap :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi l => h.2.2.2.1 i hi (e.live _ l), h.2.2.2.2⟩

/-- The buffer stays in use over later steps. -/
theorem Granted.later (h : Granted p H b n first m) (e : H.Grown cost m heap) :
    Granted p H b n first heap :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi => e.live _ (h.2.2.2.2 i hi)⟩

/-- The runtime functions that provide buffers. -/
structure Pool (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop where
  /-- The receive stores nothing, or it stores the slice header of an unused
  buffer. The slice has length and capacity eight. -/
  recv : ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 24 btcdRV64SelectRecvBase btcdRV64SelectRecv I start s →
    s.regs 11 = readLE s.mem btcdRV64BinarySerializer 8 → (s.regs 10).toNat % 8 = 0 →
    GoOwned p H ⟨s.regs 2, depth, 24⟩ I (s.regs 10) 24 s.mem →
    Answers lib s fun t => Back s t ∧ (t.regs 10 &&& 255 = 0 ∨ t.regs 10 &&& 255 ≠ 0 ∧
        Granted p H (readLE t.mem (s.regs 10) 8) 8 s.mem t.mem ∧
        readLE t.mem (s.regs 10 + 16) 8 = 8) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 24), (s.regs 2 + 8, 16)] 0 s.mem t.mem
  /-- The send gives the buffer back. The channel may also be full. -/
  send : ∀ (I : Word → Prop) (start : Memory) (b : Word) (s : State),
    GoEnter p H depth 24 btcdRV64SelectSendBase btcdRV64SelectSend I start s →
    s.regs 10 = readLE s.mem btcdRV64BinarySerializer 8 → (s.regs 11).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 24⟩ s.mem (s.regs 11) 24 →
    readLE s.mem (s.regs 11) 8 = b → readLE s.mem (s.regs 11 + 8) 8 = 8 →
    readLE s.mem (s.regs 11 + 16) 8 = 8 → b.toNat % 8 = 0 →
    GoOwned p H ⟨s.regs 2, depth, 24⟩ I b 8 s.mem →
    Answers lib s fun t => Back s t ∧
      GoGift p writerAssert H (s.regs 2) b 8 [(s.regs 2 + 8, 16)] 0 s.mem t.mem
  /-- The allocator returns a small buffer. -/
  make : ∀ (I : Word → Prop) (start : Memory) (n : Nat) (s : State),
    GoEnter p H depth 32 btcdRV64MakeSliceBase btcdRV64MakeSlice I start s →
    s.regs 10 = btcdRV64ByteTypeBase → Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem →
    Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size →
    s.regs 11 = word n → s.regs 12 = word n → 0 < n → n ≤ 8 → H.charge n ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Granted p H (t.regs 10) n s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] (H.charge n) s.mem t.mem

end BtcLean.Impl.ISA.RV64.Wire
