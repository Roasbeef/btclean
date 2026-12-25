import BtcLean.Impl.ISA.RV64.ExecuteLockFields

/-!
  # Preserving script selection through the first dispatch

  Checked claims:
  * The first push advances by exactly its encoded size.
  * The selected locking header and saved tokenizer pointer survive the call.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- The first push preserves every fixed read as well as the inputs
needed for switching to the second script. -/
theorem FirstPush.beginHolding
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat token rest s t)
    (success : Success p live old vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) script sigCap bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (clearPair : Clear old pair 48) (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest)) :
    rest = bytes.drop token.byteSize ∧
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) script 0 bytes token.byteSize sigCap.toNat 1 0 0 w ∧
      PushItem p live m old main script 0 0 sigCap.toNat token w.mem ∧
      PushControl vm s.mem w.mem ∧
      SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) w.mem ∧
      LockFields vm pair s.mem w.mem) := by
  obtain ⟨step, initial, entry, path, calls, _, kept, push⟩ := req
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  obtain ⟨suffix, _, w, run, ready, item, _, control, _, effects, done⟩ :=
    push.afterEffects path (entry.pushFields success clear) calls kept env image ctx
      (returnedFrame success).engine (pair := pair) success.2.2.2.2.2.2.2.1 clear free
      frame h array nonempty parsed (by simpa using ctx.valid)
  have nz : word bytes.length ≠ 0 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  rw [ite_eq_right nz, Nat.zero_add] at ready
  rw [Nat.zero_add] at suffix
  have saved : Framed s.mem step.mem (base old) 296 := by
    rw [entry.2.2.2.2.2]
    exact saved_framed _ _ _ _
  exact ⟨suffix, w, initial.trans run, ready, item, (entry.control clear).trans control,
    done.switchInputs effects entry success h clear clearPair away array,
    done.lockFields effects (fun _ _ stack _ => saved _ _ stack) success h clear clearPair away⟩

/-- The first unlocking push reaches Step's stack check with the
actual first slice and every field needed to enter the locking script. -/
theorem FirstPush.beginSwitch
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat token rest s t)
    (success : Success p live old vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) script sigCap bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (clearPair : Clear old pair 48) (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest)) :
    rest = bytes.drop token.byteSize ∧
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) script 0 bytes token.byteSize sigCap.toNat 1 0 0 w ∧
      PushItem p live m old main script 0 0 sigCap.toNat token w.mem ∧
      PushControl vm s.mem w.mem ∧
      SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) w.mem) := by
  obtain ⟨suffix, w, run, ready, item, control, inputs, _⟩ :=
    req.beginHolding success env image ctx clear free clearPair away frame array
      nonempty size parsed
  exact ⟨suffix, w, run, ready, item, control, inputs⟩

/-- The single unlocking push reaches Step's stack check with the
actual first slice and every field needed to enter the locking script. -/
theorem FirstPush.beforeSwitch
    (req : FirstPush p live m old vm main ra (r 27) script bytes sigCap.toNat token [] s t)
    (success : Success p live old vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) script sigCap bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (clearPair : Clear old pair 48) (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, [])) :
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) script 0 bytes bytes.length sigCap.toNat 1 0 0 w ∧
      PushItem p live m old main script 0 0 sigCap.toNat token w.mem ∧
      PushControl vm s.mem w.mem ∧
      SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) w.mem) := by
  obtain ⟨suffix, w, run, state, item, control, inputs⟩ :=
    req.beginSwitch success env image ctx clear free clearPair away frame array
      nonempty size parsed
  have full : token.byteSize = bytes.length := by
    have consumed := (Script.Token.read_consumes parsed).2.2.2
    simp only [List.length_cons, List.length_drop, List.length_nil] at consumed
    omega
  rw [full] at state
  exact ⟨w, run, state, item, control, inputs⟩

end BtcLean.Impl.ISA.RV64.Execute
