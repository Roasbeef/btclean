import BtcLean.Impl.ISA.RV64.ExecuteReadCall
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # A checked RV64 Step read at any represented byte position

  Step checks the script index and calls Next on its own tokenizer.
  The independent reader selects the complete token from the live
  cursor. Only the unread suffix must parse for the next iteration.

  Checked claims:
  * With a successful read, the path from Step entry through the
    nested return calls executeOpcode on the token and its data.
  * A complete nonempty suffix supplies such a read and leaves a
    complete suffix at exactly the advanced byte position.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- From Step entry the trace reaches its own tokenizer, retires
the decoded return and reaches the opcode method with the complete
token, checked counters, frame and memory effects. -/
def ReadPath (p : Permissions) (sp vm g data : Word) (bytes : List UInt8)
    (pos cap ordinal count : Nat) (token : Script.Token) (rest : List UInt8)
    (s t : State) : Prop :=
  ∃ start before after, CheckedTrace p s start ∧ ToNext s.mem sp vm g start ∧
    CheckedTrace p start before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep p before after ∧ ReadReturn s.mem sp vm g data bytes pos cap token rest after ∧
    CheckedTrace p after t ∧ ReadCall after.mem sp vm g data pos cap token t ∧
    ReadPost s.mem t.mem sp vm data bytes pos cap ordinal count token rest

/-- The complete call path composes into one permission-checked trace. -/
theorem ReadPath.trace
    (path : ReadPath p sp vm g data bytes pos cap ordinal count token rest s t) :
    CheckedTrace p s t := by
  obtain ⟨_, _, _, entry, _, body, _, step, _, leave, _⟩ := path
  exact entry.trans ((body.tail step).trans leave)

/-- When the independent read succeeds, the linked Step method
passes its token to executeOpcode. The engine opcode index and
operation count are independent of the cursor. -/
theorem readStepOfRead {index : Word} (h : ReadLayout p sp vm (r 27) data bytes)
    (method : Text.Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (next : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (link : r 1 = btcdRV64ExecuteLoopBase + 40) (top : r 2 = sp + 256) (ptr : r 10 = vm)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (selected : readLE m (vm + 152) 8 = index) (scripts : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (input : Input m (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (previous : (readLE m (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal - 1)
    (opcode : readLE m (vm + 160) 8 = word ordinal)
    (charged : readLE m (vm + 376) 8 = word count)
    (inside : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase, r, m⟩
      (ReadPath p sp vm (r 27) data bytes pos cap ordinal count token rest
        ⟨btcdRV64EngineStepBase, r, m⟩) := by
  have guard : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat := by
    have := h.write.1
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
      change sp.toNat + 128 < 2 ^ 64
      omega)]
    change _ < sp.toNat + 128
    omega
  obtain ⟨start, entry, call⟩ :=
    callNext method h.method h.methodAway h.write h.aligned h.engine h.align h.apart
      selected scripts valid link top ptr h.guard guard
  obtain ⟨before, after, run, ret, step, returned⟩ :=
    call.readOfRead h next room input inside bound fits limit parsed
  have trace := entry.trans (run.tail step)
  have image := CheckedTrace.mapped trace method h.method.2
  obtain ⟨t, leave, done⟩ := returned.call h image
  have post := returned.post h inside parsed previous opcode charged
  have same : t.mem = after.mem := done.2.2.2.2.2.2.2.2.2.1
  rw [← same] at post
  exact ⟨t, trace.trans leave, start, before, after, entry, call, run, ret, step,
    returned, leave, done, post⟩

/-- At any in-range cursor whose suffix parses, the checked Step
path reaches executeOpcode with the independent reader's token,
including any direct or prefixed push payload, and the remaining
bytes still parse. -/
theorem readStep {index : Word} (h : ReadLayout p sp vm (r 27) data bytes)
    (method : Text.Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (next : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (link : r 1 = btcdRV64ExecuteLoopBase + 40) (top : r 2 = sp + 256) (ptr : r 10 = vm)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (selected : readLE m (vm + 152) 8 = index) (scripts : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (input : Input m (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (previous : (readLE m (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal - 1)
    (opcode : readLE m (vm + 160) 8 = word ordinal)
    (charged : readLE m (vm + 376) 8 = word count)
    (inside : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (whole : Spend.Parses (bytes.drop pos)) :
    ∃ token rest, Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest) ∧
      Spend.Parses rest ∧ CheckedArrives p ⟨btcdRV64EngineStepBase, r, m⟩
        (ReadPath p sp vm (r 27) data bytes pos cap ordinal count token rest
          ⟨btcdRV64EngineStepBase, r, m⟩) := by
  obtain ⟨token, rest, parsed, tail⟩ := whole.read inside
  exact ⟨token, rest, parsed, tail, readStepOfRead h method next link top ptr room selected scripts
    valid input previous opcode charged inside bound fits limit parsed⟩

end BtcLean.Impl.ISA.RV64.Execute
