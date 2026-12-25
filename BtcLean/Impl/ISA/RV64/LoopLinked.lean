import BtcLean.Impl.ISA.RV64.FinalCheck
import BtcLean.Impl.ISA.RV64.LoopClear
import BtcLean.Impl.ISA.RV64.LoopImage
import BtcLean.Impl.ISA.RV64.LoopLibrary
import BtcLean.Impl.ISA.RV64.LoopRedeemCode
import BtcLean.Impl.ISA.RV64.LoopSave
import BtcLean.Impl.ISA.RV64.LoopStep
import BtcLean.Impl.ISA.RV64.MethodCode
import BtcLean.Impl.ISA.RV64.MethodEqualNeeds
import BtcLean.Impl.ISA.RV64.NumberLinks
import BtcLean.Impl.ISA.RV64.VerifyBool

/-!
  # The linked image and the library serve every part of btcd's loop on RV64

  Each proof of an opcode or of a part of the loop names the functions and the
  contracts that it needs. Here all of them follow from the two conditions for
  the whole image and the whole library.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (LiveTables Names Permitted rvData)

variable {G : Ground} {lib : Library} {depth cost : Nat}

/-- Find a function in the list of the image. -/
macro (name := inImage) "in_image" : tactic => `(tactic|
  simp only [loopTexts, runtimeTexts, stackTexts, opcodeTexts, hashTexts, loopTypes,
    List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, true_or, or_true])

/-- The conversion of an error. -/
theorem LoopImage.box (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost) :
    BoxCode G lib where
  jump := E.texts _ (by in_image)
  conv := E.texts _ (by in_image)
  type := E.types _ (by in_image)
  box := L.boxes

/-- An error of a method of the main stack. -/
theorem LoopImage.failure (E : LoopImage G.p G.I G.start)
    (L : LoopLibrary G.p lib G.H depth cost) : Method.ErrorNeeds G.p lib G.H G.I G.start where
  box := E.texts _ (by in_image)
  boxJump := E.texts _ (by in_image)
  boxes := L.boxes
  type := E.types _ (by in_image)

/-- An error with a message. -/
theorem LoopImage.error (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost)
    (data : Permitted G.p.readable rvData) : ErrorCode G lib where
  box := E.box L
  twoJump := E.texts _ (by in_image)
  twoCode := E.texts _ (by in_image)
  two := L.two
  fourJump := E.texts _ (by in_image)
  fourCode := E.texts _ (by in_image)
  four := L.four
  names := E.names
  data := data

/-- The push of a number. -/
theorem LoopImage.push (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost) :
    PushCode G lib where
  text := E.texts _ (by in_image)
  jump := E.texts _ (by in_image)
  make := E.texts _ (by in_image)
  type := E.types _ (by in_image)
  barrier := E.barrier
  alloc := L.slices

/-- The removal from an empty stack. -/
theorem LoopImage.refuses (E : LoopImage G.p G.I G.start)
    (L : LoopLibrary G.p lib G.H depth cost) (write : Span G.p.writable G.vm 440) :
    NipFails G lib := nip_fails (E.texts _ (by in_image)) (E.box L) write

/-- The removal of a number. -/
theorem LoopImage.popNumber (E : LoopImage G.p G.I G.start)
    (L : LoopLibrary G.p lib G.H depth cost) (write : Span G.p.writable G.vm 440) :
    PopCode G lib where
  text := E.texts _ (by in_image)
  nip := E.texts _ (by in_image)
  number := E.texts _ (by in_image)
  box := E.box L
  none := E.refuses L write

/-- The routines of the numeric opcodes. -/
theorem LoopImage.numbers (E : LoopImage G.p G.I G.start)
    (L : LoopLibrary G.p lib G.H depth cost) : NumberLinks G lib where
  pop := E.texts _ (by in_image)
  nip := E.texts _ (by in_image)
  number := E.texts _ (by in_image)
  box := E.box L
  push := E.push L

/-- The removal of a Boolean value. -/
theorem LoopImage.popBool (E : LoopImage G.p G.I G.start)
    (L : LoopLibrary G.p lib G.H depth cost) (write : Span G.p.writable G.vm 440) :
    BoolCode G lib where
  text := E.texts _ (by in_image)
  nip := E.texts _ (by in_image)
  none := E.refuses L write

/-- abstractVerify. -/
theorem LoopImage.verify (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost)
    (write : Span G.p.writable G.vm 440) (data : Permitted G.p.readable rvData) :
    VerifyBoolCode G lib where
  text := E.texts _ (by in_image)
  bool := E.popBool L write
  table := E.table
  error := E.error L data

/-- The removal of the operand of OP_IF. -/
theorem LoopImage.popIf (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost)
    (write : Span G.p.writable G.vm 440) : IfCode G lib where
  text := E.texts _ (by in_image)
  bool := E.popBool L write
  box := E.box L

/-- What the methods of the main stack share. -/
theorem LoopImage.stack (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost) :
    Method.StackNeeds G.p lib G.H G.I G.start where
  nip := E.texts _ (by in_image)
  slices := {
    code := E.texts _ (by in_image)
    jump := E.texts _ (by in_image)
    move := E.texts _ (by in_image)
    moves := L.moves
    type := E.types _ (by in_image)
    quiet := ⟨⟨E.barrier.1.2.1, fun i lt => ⟨E.barrier.1.2.2 i lt, E.barrier.2.1.2 i lt⟩⟩,
      E.barrier.2.2⟩ }
  errors := E.failure L

/-- The methods of the main stack. -/
theorem LoopImage.methods (E : LoopImage G.p G.I G.start)
    (L : LoopLibrary G.p lib G.H depth cost) : Method.MethodCode G.p lib G.H G.I G.start where
  needs := E.stack L
  drop := E.texts _ (by in_image)
  dup := E.texts _ (by in_image)
  over := E.texts _ (by in_image)
  rot := E.texts _ (by in_image)
  swap := E.texts _ (by in_image)
  tuck := E.texts _ (by in_image)

/-- The comparison of two items. -/
theorem LoopImage.equal (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost) :
    Method.EqualNeeds G.p lib G.H depth G.I G.start where
  stack := E.stack L
  code := E.texts _ (by in_image)
  equalJump := E.texts _ (by in_image)
  equal := E.texts _ (by in_image)
  flag := E.scalar
  makeJump := E.texts _ (by in_image)
  make := E.texts _ (by in_image)
  type := E.types (btcdRV64TrueTypeBase, btcdRV64TrueType) (by in_image)
  makes := L.makes

/-- The dispatcher and its table. -/
theorem LoopImage.dispatches (E : LoopImage G.p G.I G.start) : Dispatches G.p G.I G.start where
  code := E.texts _ (by in_image)
  table := E.table

/-- Step and the tokenizer. -/
theorem LoopImage.step (E : LoopImage G.p G.I G.start) : StepCode G.p G.I G.start where
  step := E.texts _ (by in_image)
  next := E.texts _ (by in_image)
  table := E.table
  slot := E.slot
  success := ⟨E.hits, fun op => (E.live.2 op).2.2⟩
  barrier := E.barrier

/-- The removal of the altstack at the end of a script. -/
theorem LoopImage.clear (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost) :
    ClearCode G.p lib G.H G.I G.start where
  step := E.texts _ (by in_image)
  drop := E.texts _ (by in_image)
  needs := E.stack L

/-- The check of the final stack. -/
theorem LoopImage.check (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost)
    (write : Span G.p.writable G.vm 440) : CheckCode G lib where
  text := E.texts _ (by in_image)
  bool := E.popBool L write
  box := E.box L

/-- The copy of the stack for a P2SH input. -/
theorem LoopImage.save (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost) :
    SaveCode G.p lib G.H G.I G.start where
  alloc := L.tables
  get := E.texts _ (by in_image)
  jump := E.texts _ (by in_image)
  body := E.texts _ (by in_image)
  desc := E.types (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType) (by in_image)

/-- The functions for a redeem script. -/
theorem LoopImage.redeem (E : LoopImage G.p G.I G.start) (L : LoopLibrary G.p lib G.H depth cost)
    (data : Permitted G.p.readable rvData) : RedeemCode G lib where
  parse := {
    parser := E.texts _ (by in_image)
    next := E.texts _ (by in_image)
    jump := E.texts _ (by in_image)
    table := E.table
    barrier := ⟨E.barrier.2.1, E.barrier.1, E.barrier.2.2⟩
    errors := E.error L data }
  slot := ⟨E.slot.2.1, E.slot.1⟩
  records := E.records
  hits := E.hits
  live := E.live
  refill := {
    set := E.texts _ (by in_image)
    drop := E.texts _ (by in_image)
    nip := E.texts _ (by in_image)
    errors := E.failure L
    barrier := E.barrier }
  growJump := E.texts _ (by in_image)
  growCode := E.texts _ (by in_image)
  grow := L.list
  type := E.types _ (by in_image)

end BtcLean.Impl.ISA.RV64.Loop
