import BtcLean.Impl.ISA.RV64.ExecuteDupStep
import BtcLean.Impl.ISA.RV64.ExecuteSplitObserve

/-!
  # Returning from a locking OP_DUP on RV64

  The Step counter has advanced by one. The second stack slot
  still refers to the original unlocking bytes.

  Checked claims:
  * Both slots survive the depth check and DropN conversion.
  * PopBool scans the duplicate and leaves the original stack depth.
  * Execute returns nil on a true top and ErrEvalFalse otherwise.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- Starting at the locking Step, the charged duplicate path
returns the truth of the original unlocking payload. -/
theorem SplitStack.returnsDup
    (state : SplitStack p live m old vm main ra script sigCap script sigCap 1 token token t.mem)
    (post : PushAfter live m old vm main ra (r 27) (r 10) 1 [118] 1 (r 12).toNat 2 0 1 t)
    (path : CheckedTrace p step t)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) [118])
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra &&& ~~~1 = ra)
    (calls : PushSequenceCalls p live respond m old vm main ra (r 27) step 2)
    (pos : 0 < token.data.length) :
    PushSequenceReturn p live respond m old vm ra (r 27) step 2
      (Script.castToBool token.data) := by
  obtain ⟨during, regions, occupied, runtime, reject⟩ := calls
  have engine := (returnedFrame h).engine
  have apart := (pushStackOfReturn (.of h) env ctx free clear frame array).away
  have support := frameAccess image ctx
  obtain ⟨w, run, call⟩ := post.drop ctx env images engine (by decide) (by decide)
  obtain ⟨a, via, dropped⟩ := call.run (path.trans run)
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop support free regions.original regions.link runtime
  have saved := state.dropped dropped engine regions occupied clear free apart array
  obtain ⟨u, test, cond⟩ :=
    saved.checkAt dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1
      engine env images support clear apart
  obtain ⟨v, scan, result⟩ := cond.observeAt h env checks image ctx clear free frame array pos
  have data := cond.2.2.2.2.2.2
  have path := via.append (test.trans scan)
  exact result.finish (count := 2) data.calls data.kept engine env images checks drop
    support free clear link path (reject u.mem v path data.calls data.kept)

end BtcLean.Impl.ISA.RV64.Execute
