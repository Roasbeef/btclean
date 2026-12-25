import BtcLean.Impl.ISA.RV64.ExecuteSplitObserve

/-!
  # The RV64 return for a stack with one push from each script

  The caller starts at the first locking Step. Its final error
  conversion is conditional on the real PopBool result.

  Checked claims:
  * Step and DropN retain both source slices through the final check.
  * Execute returns nil exactly when the locking payload is true.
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
  {bytes rest pk : List UInt8} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- A checked second push and its two-item stack reach the
Boolean test, followed by the linked public return and error interface. -/
theorem SplitStack.returns
    (state : SplitStack p live m old vm main ra script sigCap (r 10) (r 12) 1 token next t.mem)
    (post : PushAfter live m old vm main ra (r 27) (r 10) 1 pk pk.length (r 12).toNat 2 0 0 t)
    (path : CheckedTrace p step t)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra &&& ~~~1 = ra)
    (calls : PushSequenceCalls p live respond m old vm main ra (r 27) step 2)
    (size : pk.length ≤ 10000) (pos : 0 < next.data.length) :
    PushSequenceReturn p live respond m old vm ra (r 27) step 2
      (Script.castToBool next.data) := by
  obtain ⟨during, regions, occupied, runtime, reject⟩ := calls
  have engine := (returnedFrame h).engine
  have apart := (pushStackOfReturn (.of h) env ctx free clear frame array).away
  have support := frameAccess image ctx
  obtain ⟨w, run, call⟩ := post.drop ctx env images engine size (by decide)
  obtain ⟨a, via, dropped⟩ := call.run (path.trans run)
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop support free regions.original regions.link runtime
  have saved := state.dropped dropped engine regions occupied clear free apart array
  obtain ⟨u, test, cond⟩ :=
    saved.check dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1
      engine env images support clear apart
  obtain ⟨v, scan, result⟩ := cond.observe h env checks image ctx clear free frame array pos
  have data := cond.2.2.2.2.2.2
  have path := via.append (test.trans scan)
  exact result.finish (count := 2) data.calls data.kept engine env images checks drop
    support free clear link path (reject u.mem v path data.calls data.kept)

end BtcLean.Impl.ISA.RV64.Execute
