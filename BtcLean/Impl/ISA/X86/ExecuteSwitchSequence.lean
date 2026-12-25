import BtcLean.Impl.ISA.X86.ExecuteSwitchPreserved
import BtcLean.Impl.ISA.X86.ExecuteUnlockLoop
import BtcLean.Impl.ISA.X86.ExecutePushDrop

/-!
  # Switching x86-64 btcd scripts with a populated main stack

  Checked claims:
  * A leading nil slice survives the switch to the locking script.
  * A nonempty scriptSig of up to 1,000 pushes reaches the
    first locking Step through the checked loop and DropN.
  * Every original header and payload survives the switch.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- The saved receiver for the final Step in the first script is
the tokenizer pointer of the executing engine. -/
theorem PushStage.destination
    (stage : PushStage p live m old fs vm main bp ra g data index bytes cap tokens [] w)
    (depth : tokens.length ≤ 1000) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440) :
    readLE w.mem (child old + 360) 8 = vm + 176 := by
  obtain ⟨_, prior, token, t, u, rfl, _, _, _, path, _, post⟩ := stage
  simp only [List.length_append, List.length_singleton] at depth
  exact post.done.switchReceiver path (by omega) (separate clear) outside

/-- Execute switches to the original locking script with all
unlocking items, including an initial empty signature, in place. -/
theorem executeInitialSwitchHolding
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.InitialPushSequence bytes tokens) (depth : tokens.length ≤ 1000)
    (length : r 3 = word pk.length) (nz : r 3 ≠ 0) (valid : 0 < pk.length)
    (parsed : Spend.Parses pk) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 (r 1).toNat tokens.length 0 0 v ∧
      Plain v.mem vm 1 ∧ CleanOff v.mem vm ∧ readLE v.mem (vm + 168) 8 = 0 ∧
      PushItems p v.mem main script bytes.length sigCap.toNat tokens ∧
      LockFields vm pair s.mem v.mem := by
  have ne := nonzeroScript nonempty bound
  obtain ⟨_, w, trace, writes, stage⟩ := executeInitialSequenceFramed ret env images image
    first
    code stack free apart outside (ite_eq_right ne) (ite_eq_right ne) (ite_eq_right ne)
      nonempty bound seq depth ra
  rw [ite_eq_right ne] at stage
  obtain ⟨clear, headers⟩ := objectsClear ret apart
  obtain ⟨_, _, _, _, h⟩ := ret
  have obj := returnedFrame h
  have gap := (obj.array.apart obj.engine.protectedSpan).flip
  have access := StepAccess.ofParseInput env images image second obj.engine free clear
  have space := PushSpace.ofReturned (.of h) env image first outside
  have done := stage.resultInitialThrough seq space (separate clear) (depth.trans (by decide))
  have fields := SwitchFields.ofFrame (w := w) writes done.saved done.context done.header
    (stage.destination depth clear outside) h ne clean clear headers
  obtain ⟨_, a, finish, call⟩ := done.dropAt obj.engine env images first bound depth
  obtain ⟨b, via, dropped, keep⟩ := call.afterLive (trace.trans finish) done.kept obj.engine env
    (frameAccess image second) drop regions.1 free runtime
  obtain ⟨inputs, retained, same⟩ := fields.droppedAt regions done.kept occupied depth free
    clear headers outside space.away gap obj.engine keep
  have method := images.method.after retained
  have loop := images.loop.after retained
  obtain ⟨_, v, enter, lock⟩ := switchAt dropped access obj.engine.2.1 obj.array.1.2.1 gap
    method.1 loop.1 loop.2.1 inputs.saved inputs.plain inputs.array inputs.slice nz
    inputs.version inputs.dest space.flag (env.after retained).disabled
  rw [length] at inputs lock
  obtain ⟨ready, plain, policy, reset, after⟩ := lock.readyAt inputs obj.engine env image second
    retained depth free access outside space.away valid parsed
  have items := done.items.keep first done.kept retained same
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, array, _, _⟩ := id h
  exact ⟨v, via.append enter, ready, plain, policy, reset,
    items.keep first retained ready.kept after, lock.fieldsFrom writes regions keep clear headers
      space.away (array.apart obj.array.protectedSpan)⟩

/-- Switching scripts retains all reads in the transaction, static
engine fields and original script headers after the last Step. -/
theorem executeSwitchHolding
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (depth : tokens.length ≤ 1000)
    (length : r 3 = word pk.length) (nz : r 3 ≠ 0) (valid : 0 < pk.length)
    (parsed : Spend.Parses pk) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 (r 1).toNat tokens.length 0 0 v ∧
      Plain v.mem vm 1 ∧ CleanOff v.mem vm ∧ readLE v.mem (vm + 168) 8 = 0 ∧
      PushItems p v.mem main script bytes.length sigCap.toNat tokens ∧
      LockFields vm pair s.mem v.mem := by
  exact executeInitialSwitchHolding ret env images image first second code stack free apart
    outside drop regions occupied runtime clean nonempty bound (.inl seq) depth length nz valid
    parsed

/-- Execute switches from an arbitrary nonempty unlocking push
sequence to the supplied locking script. Step starts at byte zero
with fresh counters and every original slice still on the stack. -/
theorem executeSwitchSequence
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (depth : tokens.length ≤ 1000)
    (length : r 3 = word pk.length) (nz : r 3 ≠ 0) (valid : 0 < pk.length)
    (parsed : Spend.Parses pk) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 (r 1).toNat tokens.length 0 0 v ∧
      Plain v.mem vm 1 ∧ CleanOff v.mem vm ∧ readLE v.mem (vm + 168) 8 = 0 ∧
      PushItems p v.mem main script bytes.length sigCap.toNat tokens := by
  obtain ⟨v, run, ready, plain, policy, sep, items, _⟩ :=
    executeSwitchHolding ret env images image first second code stack free apart outside drop
      regions occupied runtime clean nonempty bound seq depth length nz valid parsed
  exact ⟨v, run, ready, plain, policy, sep, items⟩

end BtcLean.Impl.ISA.X86.Execute
