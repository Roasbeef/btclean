import BtcLean.Impl.ISA.RV64.OpCheckSigCloses
import BtcLean.Impl.ISA.RV64.OpCheckSigItem
import BtcLean.Impl.ISA.RV64.ExecuteOpcodeError
import BtcLean.Impl.ISA.RV64.ExecuteTopCheck
import BtcLean.Impl.ISA.RV64.ExecuteKeySwitchSequence
import BtcLean.Impl.ISA.RV64.Responds

/-!
  # btcd's RV64 Execute runs a key script

  The unlocking script is any sequence of nonempty data pushes. The locking
  script pushes a key and runs OP_CHECKSIG.

  Checked claims:
  * Every run of Execute returns to its caller.
  * The result is the Script rule's answer for the last pushed item and the key.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {live : Word → Prop}
  {respond : State → Option State} {old vm pair main alt ra script sigCap : Word} {m : Memory}
  {r : Nat → Word} {s : State} {bytes pk : List UInt8} {prior : List Script.Token}
  {sig key : Script.Token} {flags : Script.Flags} {ctx : SpendContext} {e fee : Nat}

/-- Every run of Execute on a returned engine reaches the caller with the
Script rule's answer. -/
theorem execute_served
    (ret : NewEngine.Returned p live respond old vm pair main alt r m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (engineImages : Execute.Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (top : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      NewEngine.Clear old vm 440 ∧ NewEngine.Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (even : ra &&& ~~~1 = ra)
    (unlock : Spend.PushSequence bytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (short : bytes.length ≤ 10000) (depth : prior.length + 2 ≤ 1000)
    (size : r 11 = word pk.length)
    (images : Images p H live old S V E a (r 27) m) (depths : Depths p H S V E a)
    (set : (r 15).truncate 32 = Spend.btcdFlagWord flags)
    (cache : SigCache.Allowed p V.allows (Far p live old) m (r 16))
    (spans : Spans (Far p live old) m (r 13)) (aligned : Aligned m (r 13))
    (sized : Sized m (r 13)) (tx : Spend.TxRead.body m (r 13) = ctx.tx.body)
    (index : (r 14).toNat = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (small : e ≤ a.depth) (covers : Digest.Covers p H S e fee)
    (calls : Calls p (Responds respond) H S V E e fee)
    (runtime : KeyCalls p live respond H S V E a m r old vm pair main ra script sigCap
      (prior.map Script.Token.byteSize).sum prior.length flags ctx pk sig key (invoke s ra)) :
    Served p (Responds respond) (KeyReturned live m old vm ra (r 27) prior.length flags sig.data
      (Spend.checkSigAnswer flags ctx .base pk sig.data key.data)) (invoke s ra) := by
  have clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 := by
    rw [set]
    generalize flags = f
    cases f
    decide +revert +kernel
  have positive : 0 < bytes.length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    exact absurd (unlock.nil_iff.mp nil) (by simp)
  have ne : r 11 ≠ 0 := by
    have one := lock.read
    have bound := lock.length_le
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    obtain ⟨tail, rfl, -⟩ := one
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by simp)
  have count : (prior ++ [sig]).length = prior.length + 1 := by simp
  obtain ⟨protect, regions, headers, occupied, convert, after⟩ := runtime
  obtain ⟨u, via, ready, items, -, sep, -, fields⟩ :=
    executeKeyPushSwitchHolding (ra := ra) ret env engineImages image first second code dispatch
      table top free apart away frame array drop regions headers (by rw [count]; exact occupied)
      convert clean positive short (.inl unlock) (by omega) size ne
  obtain ⟨clear, clearPair⟩ := objectsClear ret apart
  obtain ⟨-, -, -, -, success⟩ := ret
  rw [count] at ready
  obtain ⟨step, w, path, at_, keyItem, earlier, locked⟩ :=
    ready.keyCheckSig ⟨fields, sep⟩ lock success env engineImages image second code dispatch table
      clear clearPair free frame array away (by omega)
  obtain ⟨here, close⟩ := after u step w via path at_ locked
  have arrived := at_.2.2
  have call := at_.2.1
  have sigItem := (items.top).keep earlier (by omega) arrived.kept
  have opcodes := unlock.opcodes (token := sig) (by simp)
  have last := unlock.lastSize
  have fit := first.fits
  have keyKind : (1 ≤ key.opcode.toNat ∧ key.opcode.toNat ≤ 78) ∨ key = ⟨0, []⟩ := lock.kind
  have keyFits : 0 + key.byteSize ≤ (r 12).toNat := by
    have := lock.size
    have := second.fits
    omega
  have result := engine_served (lib := Responds respond) at_ keyItem sigItem locked
    (slice_room keyKind keyFits second.limit)
    (slice_room (.inl opcodes) (by omega) first.limit)
    ⟨lock.length_le, (unlock.bounds sig (by simp)).2, lock.2.2.2⟩ lock.1 (by omega) success env
    image second code dispatch clear free frame array images depths size set cache spans aligned
    sized tx index valid here small covers calls
  refine Responds.conversion via (.code path (result.bind fun t done => ?_))
  have data := returnedFrame success
  have engine := data.engine
  have stack := (pushStackOfReturn (.of success) env second free clear frame array).atDepth
    (i := prior.length) (by omega)
  have mainItems := success.2.2.2.2.2.2.2.1
  have around := (here.around.stored 296 (word prior.length) (by decide)).1
  have outer := frames_apart frame clear
  have protects (b : Word) (n : Nat) (span : Span live b n) : DisjointRead main (24 * 1003) b n :=
    mainItems.apart (span.mono fun _ h => .inl (.inl h))
  have support := frameAccess image second
  generalize answer : Spend.checkSigAnswer flags ctx .base pk sig.data key.data = verdict
    at done close ⊢
  cases verdict with
  | error _ =>
    obtain ⟨failure, broken, rejected⟩ := done
    have callers := rejected.callers around arrived.links.1.symm outer engine
    have ⟨tag, _, _, value⟩ := rejected.outcome
    obtain ⟨v, leave, pc, sp, g, tag', val, mem⟩ := arrived.fail rejected.pc
      (rejected.stack.trans around.place) rejected.thread tag callers engineImages code dispatch
      frame (Execute.region support.access.layout.read env.read)
      (Execute.aligned support.access.layout.read support.access.layout.aligned) even
    refine .code leave (.done ⟨pc, sp, g, tag', ⟨failure, broken, by rw [mem, val]; exact value⟩,
      ?_⟩)
    rw [mem]
    exact arrived.kept.trans callers.2.2.2
  | ok bit =>
    obtain ⟨during, keeps, held, run, reject⟩ := close t bit done rfl
    obtain ⟨next, u, same, pushed⟩ := done
    have final := pushed.final same next around (popped_fields locked success arrived.fields) clean
      stack held
    rw [lock.size] at next
    obtain ⟨v, heap, gone, popped, saved, kept⟩ := next.observe final env engineImages image second
      engine clear free stack.away array mainItems.1.2.1 mainItems.2.2.1 drop checks keeps run
      (by have := lock.length_le; omega) (by omega)
    rw [verdictItem_bool] at popped
    exact Responds.verdict (popped.finish (count := prior.length + 1) saved kept engine env
      engineImages checks drop support free clear even gone fun no => by
        cases bit with
        | false => exact reject heap v gone saved kept no
        | true => exact reject heap v gone saved kept no)

end BtcLean.Impl.ISA.RV64.OpCheckSig
