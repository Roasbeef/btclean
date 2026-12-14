import BtcLean.Impl.ISA.RV64.ExecuteSwitchFields

/-!
  # Preserving script selection through the first dispatch

  Checked claims:
  * A single unlocking token advances the cursor to the end of scriptSig.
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
  obtain ⟨step, initial, entry, path, calls, _, kept, push⟩ := req
  have h := pushStackOfReturn success env ctx free clear frame array
  have start := path.trace
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := path
  have effects := read.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, toCall, _, _, _, dispatch, _, returned, _, _, _, _, _,
    _, w, opcode, _, last, done, post, _, access⟩ := push
  rw [pushTop] at post
  have ready := done.after post read calls
    (effects.pushFields (entry.pushFields success clear) clear) kept free env image ctx
    (returnedFrame success).engine (separate clear).1 success.2.2.2.2.2.2.2.1 frame h array
  have slot := done.item ready ctx nonempty parsed access
  have control := (entry.control clear).trans (done.control effects h clear)
  have extra := done.switchInputs effects entry success h clear clearPair away array
  have full : token.byteSize = bytes.length := by
    have consumed := (Script.Token.read_consumes parsed).2.2.2
    simp only [List.length_cons, List.length_drop, List.length_nil] at consumed
    omega
  have nz : word bytes.length ≠ 0 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  rw [ite_eq_right nz, Nat.zero_add, full] at ready
  exact ⟨w, initial.trans (start.trans (toCall.trans
    ((dispatch.tail returned).trans (opcode.tail last)))), ready, slot, control, extra⟩

end BtcLean.Impl.ISA.RV64.Execute
