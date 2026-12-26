import BtcLean.Impl.ISA.X86.EqualNeeds
import BtcLean.Impl.ISA.X86.FinalCheck
import BtcLean.Impl.ISA.X86.HashOpcodes
import BtcLean.Impl.ISA.X86.LoopClear
import BtcLean.Impl.ISA.X86.LoopImage
import BtcLean.Impl.ISA.X86.LoopRuntime
import BtcLean.Impl.ISA.X86.NumericRun
import BtcLean.Impl.ISA.X86.OpIfStore
import BtcLean.Impl.ISA.X86.StackCode

/-!
  # The premises of all opcode proofs on x86-64 from one image

  Each opcode proof names the code, the constants and the library calls that it
  needs. The image of the loop and the library of the loop have all of them.

  Checked claims:
  * They supply the premises of the opcodes for the stack, for numbers, for
    conditionals and for hashes, of OP_VERIFY, of the script errors and of the
    last check.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (amdData word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {I : Word → Prop} {m : Memory}

/-- The library calls that all contracts share. -/
private abbrev Runtime.calls (r : Runtime p lib H f) :
    OpCheckSig.Calls p lib H f.stack f.parse f.sha f.check f.ask (fun _ => False) fun _ => 0 :=
  r.signing _ _

/-- The removal of an item from a stack. -/
theorem LoopImage.stack (h : LoopImage p I m) (r : Runtime p lib H f) :
    StackNeeds p lib H f.stack I m where
  nip := h.signing.code _ (by simp [OpCheckSig.texts])
  slices := {
    user := h.signing.user
    code := h.text (by simp [loopTexts, SliceCopy.here])
    move := h.signing.code _ (by simp [OpCheckSig.texts])
    copies := r.calls.copies
    type := h.tables _ (by simp [loopTables])
    quiet := h.quiet }
  box := h.signing.code _ (by simp [OpCheckSig.texts])
  boxes := r.calls.boxes
  type := h.signing.data _ (by simp [OpCheckSig.tables])

/-- The methods of the stack. -/
theorem LoopImage.methods (h : LoopImage p I m) (r : Runtime p lib H f) :
    MethodCode p lib H f.stack I m where
  needs := h.stack r
  drop := h.text (by simp [loopTexts])
  dup := h.text (by simp [loopTexts])
  over := h.text (by simp [loopTexts])
  rot := h.text (by simp [loopTexts])
  swap := h.text (by simp [loopTexts])
  tuck := h.text (by simp [loopTexts])

/-- The removal of a number. -/
theorem LoopImage.pop (h : LoopImage p I m) (r : Runtime p lib H f) :
    PopCode p lib H f.stack I m where
  stack := h.stack r
  pop := h.signing.opcode _ (by simp [Multisig.texts])
  number := h.signing.opcode _ (by simp [Multisig.texts])

/-- The push of a number. -/
theorem LoopImage.push (h : LoopImage p I m) (r : Runtime p lib H f) :
    PushCode p lib H f.stack I m where
  user := h.signing.user
  push := h.text (by simp [loopTexts])
  make := h.signing.lenders _ (by simp [Wire.lendTexts])
  type := h.signing.data _ (by simp [OpCheckSig.tables])
  quiet := h.quiet
  slices := r.calls.slices

/-- The parser of a number. -/
theorem LoopImage.number (h : LoopImage p I m) (r : Runtime p lib H f) :
    NumberRead.Needs p lib H f.stack I m where
  code := h.signing.opcode _ (by simp [Multisig.texts])
  user := h.signing.user
  box := h.signing.code _ (by simp [OpCheckSig.texts])
  boxes := r.calls.boxes
  type := h.signing.data _ (by simp [OpCheckSig.tables])

/-- The comparison of two items. -/
theorem LoopImage.equal (h : LoopImage p I m) (r : Runtime p lib H f) :
    EqualNeeds p lib H f.stack I m where
  stack := h.stack r
  code := h.text (by simp [loopTexts])
  equal := h.signing.code _ (by simp [OpCheckSig.texts])
  body := h.signing.code _ (by simp [OpCheckSig.texts])
  compares := r.calls.compares
  make := h.signing.driver _ (by simp [HashDriver.texts])
  type := h.signing.data _ (by simp [OpCheckSig.tables])
  makes := r.calls.makes

/-- abstractVerify. -/
theorem LoopImage.verify (h : LoopImage p I m) (r : Runtime p lib H f) :
    VerifyNeeds p lib H f.stack I m where
  stack := h.stack r
  code := h.text (by simp [loopTexts])
  pop := h.text (by simp [loopTexts])
  join := h.text (by simp [loopTexts])
  joins := r.joins
  suffix := Tokenizer.InData.span (segment := amdData) (len := 7)
    (by unfold Tokenizer.InData; decide) h.data

/-- The script errors. -/
theorem LoopImage.error (h : LoopImage p I m) (r : Runtime p lib H f) :
    ErrorCode p lib H f.stack I m where
  box := h.signing.code _ (by simp [OpCheckSig.texts])
  boxes := r.calls.boxes
  type := h.signing.data _ (by simp [OpCheckSig.tables])
  join := h.text (by simp [loopTexts])
  joins := r.joins
  joinFour := h.text (by simp [loopTexts])
  joinsFour := r.joinsFour
  names := h.names
  data := h.data

/-- The functions for OP_IF and OP_NOTIF. -/
theorem LoopImage.opens (h : LoopImage p I m) (r : Runtime p lib H f)
    {base : Word} {code : Array (BitVec 8)} (mem : (base, code) ∈ loopTexts) :
    OpIf.Known p lib H f.stack I m base code where
  self := h.text mem
  pop := h.text (by simp [loopTexts])
  bool := h.text (by simp [loopTexts])
  needs := h.stack r
  body := h.text (by simp [loopTexts])
  type := h.tables _ (by simp [loopTables])
  quiet := h.quiet
  grows := r.grows

/-- The hash opcodes. -/
theorem LoopImage.hashes (h : LoopImage p I m) (r : Runtime p lib H f) :
    Digest.HashLinks p lib H f.stack I m where
  stack := h.stack r
  object := h.signing.driver _ (by simp [HashDriver.texts])
  quiet := h.quiet

/-- The last check. -/
theorem LoopImage.final (h : LoopImage p I m) (r : Runtime p lib H f) :
    FinalCheck.CheckCode p lib H f.stack I m where
  code := h.text (by simp [loopTexts, FinalCheck.here])
  pop := h.text (by simp [loopTexts])
  stack := h.stack r
  error := h.error r

/-- The change between two scripts. -/
theorem LoopImage.clear (h : LoopImage p I m) (r : Runtime p lib H f) :
    ClearCode p lib H f.stack I m where
  step := h.text (by simp [loopTexts])
  drop := h.text (by simp [loopTexts])
  needs := h.stack r

end BtcLean.Impl.ISA.X86.Loop
