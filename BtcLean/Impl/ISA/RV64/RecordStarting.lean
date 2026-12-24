import BtcLean.Impl.ISA.RV64.RecordCursorAt

/-!
  # The entry of the RV64 routines that build a base verifier

  Both routines take the engine and the two slices in the same registers. They
  differ in their address and in the size of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Spend (Parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm : Word} {flags : Script.Flags} {q : Args} {cur : Cursor}
  {sig key script : List UInt8} {method : UInt8} {m heap out : Memory}
  {spent more k d n off width : Nat} {s t : State} {answer : Parsed} {tag value : Word}

/-- The state at the entry. -/
structure Starting (base back : Word) (a : StackArea) (frame : Nat) (thread vm : Word) (q : Args)
    (keyLen sigLen : Nat) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = base
  /-- The return link. -/
  link : s.regs 1 = back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = a.sp + word frame
  /-- The arguments. -/
  passed : Passed q thread vm keyLen sigLen s.regs

end BtcLean.Impl.ISA.RV64.SigParse
