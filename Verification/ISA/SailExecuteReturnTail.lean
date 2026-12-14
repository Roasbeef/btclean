import SailExecuteReturnReply

/-!
  # The ordinary paired RV64 Execute path from the last push

  The starting point is the state at Step+214 reached by the paired
  push loop. Invoke the original conversion service only after the
  checked paths make their requests. The condition check has the
  ordered stack at entry and consumes its actual top item.

  Checked claims:
  * All linked instructions from the checkpoint through the public
    return retire in Sail, including the stack scan and branch.
  * The returned nil test agrees with the final payload's truth.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Returned Runtime)
open Execute (DropLive PoppedStack PushCondition base frameAccess returnedFrame)

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old vm pair main alt ra : Word} {respond : State → Option State} {s t : State}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

/-- DropN converts the empty alternate stack error. The terminal
condition then pops the last item and Execute returns the observed
verdict, preserving the remaining depth and original caller data. -/
def PairedTail (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old vm main ra : Word) (tokens : List Script.Token)
    (result : Bool) (t : State) : Prop :=
  ∃ during u v, DropLive live during old vm main ∧ Span during main (24 * tokens.length) ∧
    PairedConversion p ReturnImages during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 t u ∧
    PushCondition (withinImages p ReturnImages) live m old vm main ra (r 27) (r 10)
      (r 12).toNat tokens u ∧
    Relation.ReflTransGen (PairedIn p ReturnImages) u v ∧
    PoppedStack u.mem (base old) vm (r 27) (tokens.length - 1) result v ∧
    PairedAnswer p live respond m old vm ra (r 27) (tokens.length - 1) result v

/-- From the final dispatch checkpoint, Step, the pop and Execute
return the independent truth of the top push. Each checked segment
agrees with Sail, with the original responder at the conversions. -/
theorem PairedPush.finish (path : PairedPush p live m r old vm main ra bytes tokens s t)
    (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (size : bytes.length ≤ 10000) (nonempty : 0 < bytes.length)
    (depth : tokens.length ≤ 1000)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0)
    (entry : Execute.PushSequenceEntry p live respond m r old ra e bytes tokens.length)
    (ret : Returned p live respond old vm pair main alt r m e.script 0 e.cap s) :
    PairedTail p live respond m r old vm main ra tokens (Spend.pushTruth tokens) t := by
  obtain ⟨env, clean, _, _, _, _, _, apart, free, image, _, ctx, _, support, _, _, _, images,
    op, dispatch, _, drop, checks, link, calls⟩ := entry
  obtain ⟨frame, array, during, regions, occupied, runtime, reject⟩ :=
    calls vm pair main alt s ret
  obtain ⟨trace, state, items, control⟩ := path
  have guard := (Execute.objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  have text := return_text env support image images op dispatch drop checks state.kept
  have before := execute_trace trace
  have service : Runtime p respond during t :=
    fun call reach => runtime call (before.trans reach)
  have success := return_extends.success h
  have setup := return_extends.setup env
  have body := return_extends.images images
  have parser := return_extends.parser image
  have access := return_extends.input ctx
  have stack := return_extends.dispatch frame
  obtain ⟨u, via, cond⟩ := checkpoint_condition state (return_extends.items items) control
    success setup body parser access guard free stack array (return_drop drop) regions
    occupied (return_extends.runtime service) clean size depth
  obtain ⟨run, loaded⟩ := paired_conversion ramOK return_gap text.1
    (text.2 during (fun _ _ span _ => span.mono regions.original)) via (by rw [cond.1]; decide)
  obtain ⟨v, scan, result⟩ := cond.observe success setup (return_checks checks) parser access
    guard free stack array seq nonempty depth
  have popped := paired_segment ramOK return_gap loaded scan (by rw [result.1]; decide)
  have data := cond.2.2.2.2.2.2
  have reached := conversion_prepend before (return_extends.viaConversion (via.append scan))
  have reply := paired_answer ramOK ⟨loaded.after scan, text.2⟩ result data.calls data.kept
    (returnedFrame success).engine setup body (return_checks checks) (return_drop drop)
    (frameAccess parser access) free guard link (reject _ _ reached data.calls data.kept)
  exact ⟨during, u, v, regions, occupied, run, cond, popped, result, reply⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PairedPush.finish

end BtcLean.Impl.ISA.RV64.SailCheck
