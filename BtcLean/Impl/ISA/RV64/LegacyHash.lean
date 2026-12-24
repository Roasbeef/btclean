import BtcLean.Impl.ISA.RV64.LegacyHashing

/-!
  # The return of RV64 calcSignatureHash

  The routine returns a slice of its new 32-byte array. This module states
  what the caller sees after the return.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s t : State}
  {tx : TxBody}

/-- The caller's view after the return. -/
structure Answer (p : Permissions) (H : GoHeap) (c : Call) (hash : Hash256) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 240
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The result has 32 bytes and no spare capacity. -/
  size : t.regs 11 = 32 ∧ t.regs 12 = 32
  /-- It holds the hash. -/
  digest : ShaReply.argument t.mem (t.regs 10) 32 = hash.val
  /-- It can be read. -/
  read : Span p.readable (t.regs 10) 32
  /-- The buffer was free. -/
  fresh : ∀ i < 32, ¬H.live m (t.regs 10 + word i)
  /-- It is in use. -/
  live : ∀ i < 32, H.live t.mem (t.regs 10 + word i)
  /-- The routine took at most this much from the heap. -/
  grown : H.Grown spent m t.mem
  /-- Every byte that is safe for the caller stays the same, except the argument
  slots above the caller's own link slot. -/
  kept : ∀ x, H.Safe (c.sp + 240) m x → 48 ≤ (x - (c.sp + 248)).toNat → t.mem x = m x

end BtcLean.Impl.ISA.RV64.Legacy
