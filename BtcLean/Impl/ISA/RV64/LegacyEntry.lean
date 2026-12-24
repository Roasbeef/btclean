import BtcLean.Impl.ISA.RV64.ExecuteSigningSave
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect
import BtcLean.Impl.ISA.RV64.LegacyFilter

/-!
  # The entry of RV64 calcSignatureHash

  The routine takes the script slice, the hash type, the transaction and the
  signed index in registers.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s : State}

/-- The registers at the entry. -/
structure Entry (c : Call) (code : List UInt8) (method : UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64CalcSignatureHashBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 240
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The script slice. -/
  slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap
  /-- The hash type. -/
  kind : s.regs 13 = method.toBitVec.zeroExtend 64
  /-- The transaction. -/
  tx : s.regs 14 = c.tx
  /-- The signed input. -/
  index : s.regs 15 = word c.index

end BtcLean.Impl.ISA.RV64.Legacy
