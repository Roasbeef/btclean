import BtcLean.Impl.ISA.Core.SecpCompact
import BtcLean.Impl.ISA.RV64.CoreLaxCopy
import BtcLean.Impl.ISA.RV64.CoreLaxFrame
import BtcLean.Impl.ISA.RV64.CoreLaxHeaders
import BtcLean.Impl.ISA.RV64.CoreLaxScan
import BtcLean.Impl.ISA.RV64.CoreNested
import BtcLean.Impl.ISA.RV64.CoreSecpCall
import BtcLean.Impl.ISA.RV64.CoreSecpHeld
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The record `LaxJob`

  The fixed facts of one call of the parser.

  Checked claims: none. The module only states the type for `CoreLaxDer`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)
open X86 (Slots Slots.changes)
open X86.Eval.PubKey (FieldAt)

/-- What the parser returns for the signature `body`. -/
def LaxAnswer (sig : Nat → Nat → Vector UInt8 64) (body : List UInt8) (obj : Word) (v : State) :
    Prop :=
  match Der.parseLax body with
  | none => v.regs 10 = 0
  | some (a, b) => v.regs 10 = 1 ∧ ShaReply.argument v.mem obj 64 = (sig a b).toList

/-- The parser's frame with the stack below it. -/
def laxRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 49152, 49152 + 160)

/-- The same range without the saved registers. -/
def laxLow (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 49152, 49152 + 72)

/-- The registers that stay fixed between the prologue and the epilogue. -/
def laxFixed (g : Nat → Word) (sp obj cell : Word) : Nat → Word
  | 2 => sp
  | 18 => obj
  | 19 => cell
  | 20 => coreRV64SecpContextSlotBase
  | 21 => sp + 8#64
  | j => g j

/-- Each of these registers holds its fixed value. -/
def LaxHold (g : Nat → Word) (sp obj cell : Word) (r : Nat → Word) : Prop :=
  ∀ j ∈ [2, 3, 4, 18, 19, 20, 21, 24, 25, 26, 27], r j = laxFixed g sp obj cell j

/-- The fixed facts of one call of the parser. -/
structure LaxJob (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell sp obj back : Word) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) : Prop where
  /-- The program. -/
  ses : Session p H lib S base cell
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The frame. -/
  frame : StackFrame S 49152 160 sp
  /-- The result object lies on the stack. -/
  objStack : Part (obj, 64) S
  /-- It does not lie in the frame. -/
  objAway : Apart (laxRange sp) (obj, 64)
  /-- The return address. -/
  even : back.toNat % 2 = 0

end BtcLean.Impl.ISA.RV64.CoreSpend
