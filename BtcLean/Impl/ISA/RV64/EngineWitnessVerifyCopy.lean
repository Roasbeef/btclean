import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyBox

/-!
  # The concrete RV64 EQUALVERIFY conversion

  Checked claims:
  * The existing responder copies the error from the actual
    interpreter frame, preserving the message allocation.
  * The response reuses the old DropN conversion window. The four
    original allocations and the computed digest remain protected.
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


/-- Only the 24-byte result of this particular conversion may
change. This includes preservation of the later string window. -/
theorem copyVerify_framed (m : Memory) :
    Framed m (copyError m (checkSP + 48) (window 5)) (window 5) 24 := by
  intro a n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [copyError, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- The linked call and its reply expose the copied message and
restore the same frame with the returned error pointer. -/
def ErrorData (b c back : State) : Prop :=
  VerifyBox b c ∧ respond c = some back ∧
  ViaConversion permissions (prior 5) respond (btcdRV64AbstractVerifyBase + 128)
    21 (window 6) 21 b back ∧
  back.pc = btcdRV64AbstractVerifyBase + 128 ∧ back.regs 2 = checkSP ∧
  back.regs 27 = 0x6000 ∧ back.regs 10 = window 5 ∧
  ErrorAt back.mem (window 5) 21 (window 6) 21 ∧
  Framed c.mem back.mem (window 5) 24

/-- The checked request admits the ordinary conversion response
with all three fields copied from the actual error object. -/
theorem VerifyBox.data (box : VerifyBox b c) : ∃ back, ErrorData b c back := by
  obtain ⟨path, pc, link, stack, thread, desc, ptr, _, input, code, _⟩ := id box
  have read : Span permissions.readable (c.regs 11) 24 := by
    rw [ptr]
    exact readable (by decide)
  obtain ⟨back, reply, resumeAt, copied⟩ := conversion b c path pc code.conv.1 desc read
  have via : ViaConversion permissions (prior 5) respond (btcdRV64AbstractVerifyBase + 128)
      21 (window 6) 21 b back :=
    ⟨c, back, path, pc, code.conv.1, code.conv.2.1, link, desc, read, input,
      reply, resumeAt, copied, .refl⟩
  have exactResponse : back = resume c (window 5) (copyError c.mem (checkSP + 48) (window 5)) := by
    apply Option.some.inj
    rw [← reply]
    simp only [respond, pc, desc, ptr, stack]
    rfl
  have obj : back.regs 10 = window 5 := by rw [exactResponse]; rfl
  refine ⟨back, box, reply, via, resumeAt.1.trans link, resumeAt.2.1.trans stack,
    resumeAt.2.2.1.trans thread, obj, obj ▸ copied.fields input, ?_⟩
  rw [exactResponse]
  exact copyVerify_framed _

/-- The final conversion response also contains the actual type
and source-pointer spills, with arbitrary private stack contents. -/
def ErrorReply (scratch : Memory) (b c back : State) : Prop :=
  ∃ z, ErrorData b c z ∧ SpillReply scratch z back 8 16 (c.regs 10) (c.regs 11)

/-- The conversion responds for every scratch memory, placing
both received arguments in their caller slots. -/
theorem VerifyBox.reply (box : VerifyBox b c) (scratch : Memory) :
    ∃ back, ErrorReply scratch b c back := by
  obtain ⟨z, data⟩ := box.data
  exact ⟨_, z, data, serviceReturn_spills scratch z 8 16 (c.regs 10) (c.regs 11)
    (by apply separate <;> decide) (by apply separate <;> decide)
    (by apply separate <;> decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
