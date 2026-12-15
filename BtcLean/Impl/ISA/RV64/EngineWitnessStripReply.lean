import BtcLean.Impl.ISA.RV64.EngineWitnessStripAccess

/-!
  # Both checked tokenizer returns in the RV64 separator loop

  Checked claims:
  * The filter's arguments and output pointer survive both paths.
  * A successful read publishes its actual opcode and advances.
  * At exhaustion Next returns zero through the same link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

variable {bit : Word} {token : Script.Token} {rest : List UInt8}

/-- The checked call restores the filter frame and yields its bit
with the entire program, original link and output pointer retained. -/
structure StripReply (ptr : Word) (code : List UInt8) (s t : State) (bit : Word) : Prop where
  /-- The method executes through its own RET. -/
  ret : Returns permissions s (· = t)
  /-- Control reaches the conditional branch in the filter. -/
  pc : t.pc = btcdRV64RemoveOpcodeRawBase + 172
  /-- The stack and goroutine belong to the filter. -/
  caller : t.regs 2 = stripSP ∧ t.regs 27 = 0x6000
  /-- The result bit selects the next block. -/
  result : t.regs 10 = bit
  /-- No memory beyond the two frames changes. -/
  frame : StripFrame s.mem t.mem
  /-- Both linked methods, all source bytes and tables remain live. -/
  view : StripView ptr code t.mem
  /-- The caller's link, program and target are retained. -/
  slots : StripSlots ptr code t.mem
  /-- The filter has no replacement buffer. -/
  empty : readLE t.mem (stripSP + 176) 8 = 0

private theorem reply (call : StripAt ptr code pos s)
    (ret : Returns permissions s (· = t)) (pc : t.pc = s.regs 1)
    (sp : t.regs 2 = s.regs 2) (g : t.regs 27 = s.regs 27) (result : t.regs 10 = bit)
    (kept : Next.Preserves s.regs s.mem t.mem) : StripReply ptr code s t bit := by
  unfold Next.Preserves at kept
  rw [call.receiver, call.caller.1] at kept
  have frame : StripFrame s.mem t.mem := ⟨fun a n gap =>
    kept a n (gap.storeField 192 88 (by decide)) (gap.storeField 0 8 (by decide))
      (gap.storeField 112 8 (by decide)),
    kept _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))⟩
  refine ⟨ret, pc.trans call.link, ⟨sp.trans call.caller.1, g.trans call.caller.2⟩, result,
    frame, call.view.after frame, ?_, ?_⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only [StripSlots, kept]
    exact call.slots
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [kept]
  exact call.empty

/-- Every successful independent token read is published by this
checked call on the same backing slice and lookup tables. -/
theorem StripAt.read (call : StripAt ptr code pos s) (lt : pos < code.length)
    (parsed : Script.Token.read code[pos] (code.drop (pos + 1)) = some (token, rest)) :
    ∃ t, StripReply ptr code s t 1 ∧
      Published s.mem t.mem stripTok ptr btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier code pos 25 token rest := by
  obtain ⟨last, t, path, decoded, step, pc, _, sp, g, result, kept, _, published, _⟩ :=
    Next.checked_readSlice (call.access lt) parsed
  rw [← call.pc] at path
  rw [call.receiver] at published
  exact ⟨t, reply call ⟨last, t, path, decoded, step, rfl⟩ pc sp g result kept, published⟩

/-- When the cursor equals the full length, Next reaches its stopped
return and the filter reads a false result. -/
theorem StripAt.done (call : StripAt ptr code code.length s) :
    ∃ t, StripReply ptr code s t 0 := by
  obtain ⟨last, t, path, decoded, step, pc, _, sp, g, result, mem⟩ :=
    Next.checked_stopped s.regs s.mem call.entry call.view.tokenizer.1
      (by rw [call.caller.2, call.view.guard, call.caller.1]; decide)
      (by rw [call.caller.1]; exact separate (by decide) (by decide +kernel) (by decide +kernel))
      (by rw [call.caller.1, call.receiver]; exact separate (by decide) (by decide) (by decide))
      (by rw [call.link]; decide)
      (by rw [call.receiver]
          exact stopped_at_end call.input.view (call.view.size.2.trans_lt (by decide)) le_rfl)
  rw [← call.pc] at path
  refine ⟨t, reply call ⟨last, t, path, decoded, step, rfl⟩ pc sp g result ?_⟩
  intro a n _ gap _
  rw [mem]
  exact gap.read_store _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
