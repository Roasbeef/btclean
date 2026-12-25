import BtcLean.Impl.ISA.X86.FrameRequest
import BtcLean.Impl.ISA.X86.WitnessProgramCopyCode
import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # The copy of a witness script on x86-64

  VerifyWitnessProgram builds a script from the last witness item.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

/-- The registers before the bytes are copied to `q`. -/
structure CopySite (C : ProgramCall) (fs src q a : Word) (n cap l : Nat) (u : State) : Prop where
  /-- The registers of the body. -/
  site : ProgramSite C fs (programEntry + 684) u
  /-- The number of witness items. -/
  count : u.regs 12 = word n
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src
  /-- The place of the copy. -/
  into : u.regs 0 = q
  /-- The size field of the copy. -/
  field : u.regs 1 = word (sizeField cap l)
  /-- The start of the bytes. -/
  from_ : u.regs 15 = a
  /-- Their end. -/
  stop : u.regs 3 = a + word l
  /-- A short copy is inline. A longer one has a block. -/
  form : (l ≤ 28 ∧ q = C.sp + 144#64 ∧ cap = 0) ∨ (28 < cap ∧ cap = l ∧
    readLE u.mem (C.sp + 144#64) 8 = q ∧ readLE u.mem (C.sp + 152#64) 4 = word cap)

end BtcLean.Impl.ISA.X86.Witness
