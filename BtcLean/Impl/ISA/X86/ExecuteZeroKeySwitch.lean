import BtcLean.Impl.ISA.X86.ExecuteKeySwitchSequence
import BtcLean.Impl.ISA.X86.ExecuteZeroKeyFramed
import BtcLean.Impl.ISA.X86.ExecutePushDrop

/-!
  # An x86-64 script switch with an empty key

  Checked claims:
  * The completed stack reaches DropN regardless of the last payload width.
  * Both slots survive the transition to the locking script.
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

/-- When the recorded tokens span the script, the final Step checks
the actual stack depth and reaches DropN. All items and saved links
are still available to the script switch. -/
theorem PushStage.dropData
    (stage : PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat tokens [] w)
    (width : pushWidth tokens = bytes.length)
    (space : PushSpace p (child old) vm main data bytes.length 0 1003)
    (apart : DisjointRead (child old) 440 vm 440)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (images : Images p live old m) (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (bound : bytes.length ≤ 10000) (depth : tokens.length ≤ 1000) :
    SavedCalls w.mem (child old) vm (r 5) ra ∧ Preserved live old 296 m w.mem ∧
    PushContext w.mem vm index ∧ SliceAt w.mem (vm + 288) main (word tokens.length) (word 1003) ∧
    PushItems p w.mem main data bytes.length capacity.toNat tokens ∧
    CheckedArrives p w (DropAt w.mem (child old) fs vm (r 14) (word tokens.length)) := by
  obtain ⟨items, prior, token, t, u, rfl, tls, thread, context, path, _, post⟩ := stage
  rw [pushWidth_append] at width
  have len : (prior ++ [token]).length = prior.length + 1 := by simp
  have slot : PushSpace p (child old) vm main data bytes.length prior.length 1003 :=
    { space with room := by omega }
  have fields := post.done.context path slot apart context
  obtain ⟨pc, stack, base, g', fs', lo, hi, nil, val, _, header, _⟩ := post.done.back
  rw [len] at depth ⊢
  refine ⟨post.saved, post.kept, fields, header, items, ?_⟩
  exact dropAtEnd ⟨pc, stack, base, g'.trans thread, fs'.trans tls, lo, hi, nil, val⟩
    post.saved post.kept fields (by rw [← width]; exact post.done.next)
    (by rw [Nat.add_sub_cancel]; exact post.done.position)
    header (Nat.succ_pos _) engine env images ctx bound depth

/-- The measured switch preserves both slots, including the empty key,
and starts the locking script with no pending error. -/
theorem executeZeroKeySwitchHolding {op : UInt8}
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
    (occupied : Span protect main 48)
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.ZeroKeyPush bytes token op)
    (length : r 3 = word pk.length) (nz : r 3 ≠ 0) (valid : 0 < pk.length)
    (parsed : Spend.Parses pk) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 (r 1).toNat 2 0 0 v ∧
      Plain v.mem vm 1 ∧ CleanOff v.mem vm ∧ readLE v.mem (vm + 168) 8 = 0 ∧
      PushItems p v.mem main script bytes.length sigCap.toNat [token, ⟨op, []⟩] ∧
      LockFields vm pair s.mem v.mem := by
  have depth : 2 ≤ 1000 := by decide
  have ne := nonzeroScript nonempty bound
  obtain ⟨_, w, trace, writes, stage⟩ := executeZeroKeyFramed ret env images image
    first
    code stack free apart outside (ite_eq_right ne) (ite_eq_right ne) (ite_eq_right ne)
      nonempty bound seq ra
  rw [ite_eq_right ne] at stage
  obtain ⟨clear, headers⟩ := objectsClear ret apart
  obtain ⟨_, _, _, _, h⟩ := ret
  have obj := returnedFrame h
  have gap := (obj.array.apart obj.engine.protectedSpan).flip
  have access := StepAccess.ofParseInput env images image second obj.engine free clear
  have space := PushSpace.ofReturned (.of h) env image first outside
  have width : pushWidth [token, ⟨op, []⟩] = bytes.length := by
    rw [pushWidth, ← seq.readAll]
    exact seq.parses
  obtain ⟨saved, kept, context, header, entries, _, a, finish, call⟩ :=
    stage.dropData width space (separate clear) obj.engine env images first bound depth
  have fields := SwitchFields.ofFrame (w := w) writes saved context header
    (stage.destination depth clear outside) h ne clean clear headers
  obtain ⟨b, via, dropped, keep⟩ := call.afterLive (trace.trans finish) kept obj.engine env
    (frameAccess image second) drop regions.1 free runtime
  obtain ⟨inputs, retained, same⟩ := fields.droppedAt regions kept occupied depth free
    clear headers outside space.away gap obj.engine keep
  have method := images.method.after retained
  have loop := images.loop.after retained
  obtain ⟨_, v, enter, lock⟩ := switchAt dropped access obj.engine.2.1 obj.array.1.2.1 gap
    method.1 loop.1 loop.2.1 inputs.saved inputs.plain inputs.array inputs.slice nz
    inputs.version inputs.dest space.flag (env.after retained).disabled
  rw [length] at inputs lock
  obtain ⟨ready, plain, policy, reset, after⟩ := lock.readyAt inputs obj.engine env image second
    retained depth free access outside space.away valid parsed
  have items := entries.keep first kept retained same
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, array, _, _⟩ := id h
  exact ⟨v, via.append enter, ready, plain, policy, reset,
    items.keep first retained ready.kept after, lock.fieldsFrom writes regions keep clear headers
      space.away (array.apart obj.array.protectedSpan)⟩

end BtcLean.Impl.ISA.X86.Execute
