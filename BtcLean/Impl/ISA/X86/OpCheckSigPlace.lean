import BtcLean.Impl.ISA.X86.OpCheckSigShared

/-!
  # The stack of the x86-64 CHECKSIG opcode below the engine
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- A live byte outside the frame of NewEngine. The engine never changes it. -/
def Lasting (live : Word → Prop) (old x : Word) : Prop := live x ∧ 296 ≤ (x - old).toNat

/-- The facts about the stack that hold before NewEngine runs. The goroutine `g`
has `depth` bytes of stack below the return address of the opcode. -/
structure Place (p : Permissions) (H : GoHeap) (live : Word → Prop) (old g : Word) (depth : Nat)
    (m : Memory) : Prop where
  /-- The permissions of the stack area. -/
  held : StackArea.Held p H (area old depth)
  /-- The stack pointer is aligned. -/
  aligned : (area old depth).sp.toNat % 8 = 0
  /-- The stack bound can be read, and nobody changes it. -/
  guard : (g + 16).toNat % 8 = 0 ∧ Span p.readable (g + 16) 8 ∧ Span (Lasting live old) (g + 16) 8
  /-- The stack has room. -/
  bound : (readLE m (g + 16) 8).toNat + depth ≤ (area old depth).sp.toNat
  /-- The byte that the hash functions set. -/
  mark : H.marks → H.Marked p g (readLE m (g + 16) 8).toNat := by nofun

end BtcLean.Impl.ISA.X86.OpCheckSig
