import BtcLean.Impl.ISA.X86.EngineWitnessStripSlots

/-!
  # The x86-64 tokenizer call invariant

  Checked claims:
  * The filter's five loop stores preserve the receiver and the
    original slice while saving the nil output and the +198 link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

variable {code : List UInt8} {pos : Nat}

/-- The filter's fixed local tokenizer represents this exact cursor. -/
abbrev StripInput (ptr : Word) (code : List UInt8) (pos : Nat) (m : Memory) : Prop :=
  Input m stripTok ptr btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier code pos 25

/-- The unchanged-case output header saved across the tokenizer call. -/
def StripNil (m : Memory) : Prop :=
  readLE m (stripSP + 176) 8 = 0 ∧ readLE m (stripSP + 64) 8 = 0 ∧
  readLE m (stripSP + 56) 8 = 0

/-- The first or a subsequent call to Next on an unmodified input. -/
structure StripAt (ptr : Word) (code : List UInt8) (pos : Nat) (s : State) : Prop where
  /-- The call has reached the real entry. -/
  pc : s.pc = btcdAMD64NextBase
  /-- The return address is the filter's result test. -/
  link : readLE s.mem stripSP 8 = btcdAMD64RemoveOpcodeRawBase + 198
  /-- The stack, caller, goroutine and reserved vector are live. -/
  caller : s.regs 4 = stripSP ∧ s.regs 5 = stripSP + 192 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The argument points to the initialized local object. -/
  receiver : s.regs 0 = stripTok
  /-- The code and data come from the same earlier call. -/
  view : StripView ptr code s.mem
  /-- The receiver denotes the current script suffix. -/
  input : StripInput ptr code pos s.mem
  /-- The full original header and separator are still saved. -/
  slots : StripSlots ptr code s.mem
  /-- No new bytes have been allocated. -/
  empty : StripNil s.mem

/-- Writes before the call push stay below the saved caller BP. -/
theorem StripNext.low (push : StripNext s t) :
    Framed s.mem t.mem (Next.frame stripSP) 304 := by
  have inside : Framed s.mem t.mem stripSP 192 := by
    rw [push.mem, stripPush]
    intro a n gap
    have first := gap.storeField 0 8 (by decide)
    change DisjointRead (stripSP + 0#64) 8 a n at first
    rw [BitVec.add_zero] at first
    rw [first.read_store]
    erw [DisjointRead.read_store (gap.storeField 52 4 (by decide)),
      DisjointRead.read_store (gap.storeField 176 8 (by decide)),
      DisjointRead.read_store (gap.storeField 56 8 (by decide)),
      DisjointRead.read_store (gap.storeField 64 8 (by decide))]
  exact fun _ _ gap => inside _ _ (gap.storeField 112 192 (by decide))

/-- The same caller stores also lie in the combined stack frame. -/
theorem StripNext.frame (push : StripNext s t) : StripFrame s.mem t.mem :=
  fun _ _ gap => push.low _ _ (gap.storeField 0 304 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
