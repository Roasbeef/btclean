import BtcLean.Impl.ISA.RV64.ExecuteSwitchLoop
import BtcLean.Impl.ISA.RV64.ExecuteSwitchReady
import BtcLean.Impl.ISA.Spend.InitialPushSequence

/-!
  # Switching scripts after a nonempty sequence of RV64 pushes

  The alternate stack is empty. Its terminal DropN still converts
  an error, so the response has to keep every occupied main-stack
  slot and the two input script headers.

  Checked claims:
  * A leading nil slice survives the switch to the locking script.
  * The original Execute invocation reaches the first locking Step.
  * All unlocking slices and backing bytes remain in their original order.
  * The locking tokenizer, opcode index and charged count start afresh.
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

/-- The two checked scripts switch with the exact prior stack
including the nil first item of an OP_0 signature. -/
theorem executeInitialSwitchHolding
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.InitialPushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (length : r 11 = word pk.length) (nz : r 11 ≠ 0) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat tokens.length 0 0 u ∧
      PushItems p live m old main script sigCap.toNat tokens u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 ∧ LockFields vm pair s.mem u.mem := by
  obtain ⟨token, rest, more, rfl, parsed, lo, hi, limit, tail⟩ := seq.first nonempty
  have present : word bytes.length ≠ 0 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  obtain ⟨_, _, _, req⟩ :=
    firstPushInitial ret env images image first code dispatch table stack free apart frame array
      (ite_eq_right present) (ite_eq_right present) (ite_eq_right present)
      nonempty size parsed (lo.imp_right fun zero => ⟨zero, dispatchInitialZero⟩) hi limit ra
  obtain ⟨clear, clearPair⟩ := objectsClear ret apart
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨w, path, state, items, control, inputs, fixed⟩ :=
    req.beforeSwitchHolding h env images image first code dispatch table clear free clearPair
      away frame array nonempty size parsed tail count
  have engine := (returnedFrame h).engine
  have pairArray := (returnedFrame h).array
  have data := state.pushData items control h clean
  have separateArray := (pushStackOfReturn (.of h) env first free clear frame array).away
  obtain ⟨v, run, call⟩ := state.drop first env images engine size count
  obtain ⟨a, via, dropped⟩ := call.run (path.trans run)
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop (frameAccess image second) free regions.original regions.link runtime
  have saved :=
    data.dropped dropped engine regions occupied clear free separateArray array count
  obtain ⟨extra, fields, kept⟩ := inputs.dropped state.fields control dropped regions headers
    clear clearPair (pairArray.apart engine.protectedSpan).flip
  obtain ⟨u, switch, ready, slots, control, code, err, equal⟩ :=
    extra.resumeEffect dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1 saved fields kept
      env images image second clear free engine pairArray separateArray array count length nz
  refine ⟨u, via.append switch, ready, slots, control, code, err, ?_⟩
  rw [equal]
  exact (fixed.dropped dropped regions headers clear clearPair).switched clear clearPair _ _ _

/-- The switch preserves the transaction fields and both script headers
on the same run that resets the cursor and charges. -/
theorem executeSwitchHolding
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (length : r 11 = word pk.length) (nz : r 11 ≠ 0) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat tokens.length 0 0 u ∧
      PushItems p live m old main script sigCap.toNat tokens u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 ∧ LockFields vm pair s.mem u.mem := by
  exact executeInitialSwitchHolding ret env images image first second code dispatch table stack
    free apart away frame array drop regions headers occupied runtime clean nonempty size (.inl
    seq) count length nz

/-- Execute runs the nonempty unlocking pushes, then selects the
nonempty locking script without consuming its first byte. Every
original stack item survives both the conversion and the switch. -/
theorem executeSwitchSequence
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (length : r 11 = word pk.length) (nz : r 11 ≠ 0) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat tokens.length 0 0 u ∧
      PushItems p live m old main script sigCap.toNat tokens u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 := by
  obtain ⟨u, via, ready, items, ctrl, code, err, _⟩ :=
    executeSwitchHolding ret env images image first second code dispatch table
      stack free apart away frame array drop regions headers occupied runtime clean
      nonempty size seq count length nz
  exact ⟨u, via, ready, items, ctrl, code, err⟩

end BtcLean.Impl.ISA.RV64.Execute
