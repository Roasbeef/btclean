import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyCopy

/-!
  # The rejection return from RV64 abstractVerify

  Checked claims:
  * Both return links survive concatenation, the caller's error
    writes and conversion.
  * Both epilogues return error 21 and the exact message bytes
    to the dispatcher.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}

variable {y : State}

variable {stringScratch boxScratch : Memory}

/-- Outside scratch, spills, the local error and the two service
outputs, memory reads survive the failure path. -/
theorem ErrorReply.read (copy : ErrorReply boxScratch b c back)
    (reply : StringReturned stringScratch u a b)
    (lower : DisjointRead 0x7000 verifyScratch x n)
    (slots : DisjointRead serviceSlots 32 x n)
    (localFrame : DisjointRead (checkSP + 48) 24 x n)
    (obj : DisjointRead (window 5) 24 x n)
    (msg : DisjointRead (window 6) 21 x n) :
    readLE back.mem x n = readLE u.mem x n := by
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, mem, _⟩, _, _, _, _, _, _, _, framed⟩, spill⟩ := copy
  rw [spill.read lower slots, framed _ _ obj, mem, verifyError_framed _ _ _ localFrame,
    reply.read lower slots msg]

/-- In particular all protected inputs remain available outside
the original caller frame. -/
theorem ErrorReply.kept (copy : ErrorReply boxScratch b c back)
    (reply : StringReturned stringScratch u a b) :
    Core.Heap.Preserved live old 296 u.mem back.mem :=
  fun _ _ held gap => copy.read reply (outside (by decide) (by decide) held gap)
    (outside (by decide) (by decide) held gap) (outside (by decide) (by decide) held gap)
    ((equalWindow 5 (by decide) 24 (by decide)).apart held)
    ((equalWindow 6 (by decide) 21 (by decide)).apart held)

/-- The conversion spills preserve every field of the copied object. -/
theorem ErrorReply.typed (copy : ErrorReply boxScratch b c back) :
    ErrorAt back.mem (window 5) 21 (window 6) 21 := by
  obtain ⟨_, ⟨_, _, _, _, _, _, _, fields, _⟩, spill⟩ := copy
  refine ⟨(spill.read ?_ ?_).trans fields.1, (spill.read ?_ ?_).trans fields.2.1,
    (spill.read ?_ ?_).trans fields.2.2⟩
  all_goals apply separate <;> decide

/-- The complete failure message survives all argument spills
and the helper's local writes. -/
theorem ErrorReply.message (copy : ErrorReply boxScratch b c back)
    (reply : StringReturned stringScratch u a b) :
    stringBytes back.mem (window 6) 21 = VerifyMessage.bytes := by
  obtain ⟨_, ⟨⟨_, _, _, _, _, _, _, mem, _⟩, _, _, _, _, _, _, _, frame⟩, conv⟩ := copy
  obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, bytes, _⟩, str⟩ := reply
  rw [conv.bytes (by apply separate <;> decide) (by apply separate <;> decide),
    stringBytes_framed frame (by apply separate <;> decide), mem,
    stringBytes_framed (verifyError_framed _) (by apply separate <;> decide),
    str.bytes (by apply separate <;> decide) (by apply separate <;> decide)]
  exact bytes

/-- The helper and enclosing handler return the actual copied
error, with the complete linked message still in memory. -/
def Mismatch (stringScratch boxScratch : Memory) (u y : State) : Prop :=
  (∃ a b c back, StringReturned stringScratch u a b ∧ ErrorReply boxScratch b c back ∧
    VerifyExit back y btcdRV64ErrorITabBase (window 5)) ∧
  ErrorAt y.mem (window 5) 21 (window 6) 21 ∧
  stringBytes y.mem (window 6) 21 = VerifyMessage.bytes

/-- The checked helper epilogue returns to the wrapper, whose
RET reaches the linked dispatch continuation. -/
theorem ErrorReply.reject (copy : ErrorReply boxScratch b c back)
    (reply : StringReturned stringScratch u a b)
    (test : TestedEqual m sig h signature key v s out u) :
    ∃ y, Mismatch stringScratch boxScratch u y := by
  have helper : readLE back.mem checkSP 8 = btcdRV64OpcodeEqualVerifyBase + 68 := by
    exact (copy.read reply (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide)).trans test.bit.saved.1
  have wrapper : readLE back.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632 := by
    exact (copy.read reply (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide)).trans (test.bit.saved.2.2.2.trans test.placed.saved.2.2.1)
  have images := test.code.after (copy.kept reply)
  obtain ⟨z, ⟨_, _, _, addr, sp, g, ptr, _, _⟩, spill⟩ := id copy
  have pc := spill.pc.trans addr
  have top := (congrFun spill.regs 2).trans sp
  have thread := (congrFun spill.regs 27).trans g
  have obj := (congrFun spill.regs 10).trans ptr
  obtain ⟨p, endState, path, ret, step, start, stack, g, mem, left, right⟩ :=
    verifyReject images.verify.1 images.verify.2.1 top helper (by decide)
      ⟨by decide, readable (by decide)⟩
  rw [← pc] at path
  obtain ⟨y, exit⟩ := verifyExit (u := back) (tag := btcdRV64ErrorITabBase) (obj := window 5)
    ⟨p, endState, path, ret, step, start, stack, g.trans thread, mem, left, right.trans obj⟩
    images wrapper
  have returned := exit.2.2.2.2.1
  exact ⟨y, ⟨a, b, c, back, reply, copy, exit⟩, returned.symm ▸ copy.typed,
    returned.symm ▸ copy.message reply⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
