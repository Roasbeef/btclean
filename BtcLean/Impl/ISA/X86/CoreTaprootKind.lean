import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # The choice of the Taproot rules on x86-64

  Checked claims:
  * The registers at the choice hold the witness, its vector and the status
    pointer.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (SpendError)
open StackBlock (spots)
open Witness

/-- The registers at the choice of the rules. R13 has the status pointer, R14
the witness items and RBX the witness vector. -/
structure Kind (C : ProgramCall) (vec src : Word) (n : Nat) (v : State) : Prop where
  /-- The size of all headers. -/
  bytes : v.regs 0 = word (24 * n)
  /-- The status pointer, still in its argument register. -/
  arg : v.regs 9 = C.err
  /-- The status pointer. -/
  status : v.regs 13 = C.err
  /-- The items. -/
  items : v.regs 14 = src
  /-- The low byte of R15 is the argument for P2SH, which is false. -/
  bare : (v.regs 15).truncate 8 = 0#8
  /-- RBX has the witness vector. -/
  witness : v.regs 3 = vec

end BtcLean.Impl.ISA.X86.CoreTaproot
