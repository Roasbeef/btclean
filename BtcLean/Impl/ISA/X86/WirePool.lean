import BtcLean.Impl.ISA.GoGift
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The buffers of btcd's serializer on x86-64

  btcd keeps up to 1,024 buffers of eight bytes in the channel
  binarySerializer. The serializer receives one from the channel without
  blocking, and allocates a new one if the channel is empty. At the end it
  offers the buffer to the channel.

  The channel operations belong to the Go runtime. Their own instructions stay
  outside the proof.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The runtime functions that lend buffers. -/
structure Pool (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop where
  /-- The receive stores nothing, or it stores the slice header of an unused
  buffer. The slice has length and capacity eight. -/
  recv : ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 24 btcdAMD64SelectRecvBase btcdAMD64SelectRecv I start s →
    s.regs 3 = readLE s.mem btcdAMD64BinarySerializer 8 → (s.regs 0).toNat % 8 = 0 →
    GoOwned p H ⟨s.regs 4, depth, 24⟩ I (s.regs 0) 24 s.mem →
    Answers lib s fun t => Back s t ∧ ((t.regs 0).truncate 8 = 0#8 ∨
        (t.regs 0).truncate 8 ≠ 0#8 ∧ New p H (readLE t.mem (s.regs 0) 8) 8 s.mem t.mem ∧
        readLE t.mem (s.regs 0 + 16) 8 = 8) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 0, 24), (s.regs 4 + 8, 16)] 0 s.mem t.mem
  /-- The send gives the buffer back. The channel may also be full. -/
  send : ∀ (I : Word → Prop) (start : Memory) (b : Word) (s : State),
    GoEnter p H depth 24 btcdAMD64SelectSendBase btcdAMD64SelectSend I start s →
    s.regs 0 = readLE s.mem btcdAMD64BinarySerializer 8 → (s.regs 3).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 3) 24 →
    readLE s.mem (s.regs 3) 8 = b → readLE s.mem (s.regs 3 + 8) 8 = 8 →
    readLE s.mem (s.regs 3 + 16) 8 = 8 → GoOwned p H ⟨s.regs 4, depth, 24⟩ I b 8 s.mem →
    Answers lib s fun t => Back s t ∧
      GoGift p writerAssert H (s.regs 4) b 8 [(s.regs 4 + 8, 16)] 0 s.mem t.mem

end BtcLean.Impl.ISA.X86.Wire
