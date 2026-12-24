import BtcLean.Impl.ISA.RV64.LegacyReady
import BtcLean.Impl.ISA.Spend.ScriptTokens

/-!
  # The bytes of the edited copy that the hash call reads

  The hash call can read such a byte and leaves it alone, and the closure lies
  elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (strippedScript)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans Aligned)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {H : GoHeap} {S : Digest.Service} {c : Call} {code : List UInt8}
  {method : UInt8} {m heap : Memory} {ptr len cap x : Word} {s t : State} {b : Spend.CopyBlocks}
  {q j : Nat}

/-- A byte of the edited copy. The hash call can read it and leaves it alone,
and the closure is built elsewhere. -/
structure Held (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (m : Memory)
    (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe c.sp m x
  /-- It lies outside the ranges that the hash call writes. -/
  away : S.depth + 48 ≤ (x - (c.sp - word S.depth)).toNat
  /-- It lies outside the closure and the slot of the result pointer. -/
  apart : 32 ≤ (x - (c.sp + 208)).toNat

/-- A byte outside the stack area is far from the closure too. -/
theorem off_held (frame : Frame p H S c size) (read : p.readable x)
    (safe : H.Safe c.sp m x) (off : c.Off S x) : Held p H S c m x where
  read := read
  safe := safe
  away := by unfold Call.Off at off; omega
  apart := frame.off_high (off := 208) (n := 32) off (by decide)

end BtcLean.Impl.ISA.RV64.Legacy
