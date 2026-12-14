import SailExecuteReturnLoaded
import SailExecuteReturnCall

/-!
  # The linked Step tail starting at the last depth check

  The earlier loop has already returned to Step. Start the conversion
  trace there so the paired suffix can follow that exact checkpoint.
  The original runtime still sees the prefix from Execute entry.

  Checked claims:
  * The final Step invokes DropN and returns to the Execute loop.
  * The condition method starts with all occupied payloads intact.
  * Prefixing the conversion with a checked path preserves its response.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup Success ParserImage ParseInput Clear StackClear Runtime)
open Execute (DropLive PushCondition ViaConversion frameAccess returnedFrame
  Images DispatchStack PushAfter PushItems PushControl DropImages)
open BtcLean.Impl.ISA.Scan (Framed)

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old vm pair main alt ra : Word} {respond : State → Option State} {s t : State}
  {bytes : List UInt8} {tokens : List Script.Token}
  {protect : Word → Prop} {script cap len : Word} {u : State}

/-- The terminal Step path starts just after executeOpcode. It takes
the legal depth branch and completes the locking script through the
reached DropN conversion, preserving every pushed item. -/
theorem checkpoint_condition
    (state : PushAfter live m old vm main ra (r 27) (r 10) 1 bytes bytes.length
      (r 12).toNat tokens.length (tokens.length - 1) 0 t)
    (items : PushItems p live m old main (r 10) (r 12).toNat tokens t.mem)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (Execute.dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect t)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (size : bytes.length ≤ 10000) (bound : tokens.length ≤ 1000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 t u ∧
      PushCondition p live m old vm main ra (r 27) (r 10) (r 12).toNat tokens u := by
  have engine := (returnedFrame h).engine
  have data := state.pushData items control h clean
  have apart := (Execute.pushStackOfReturn h env ctx free clear frame array).away
  have support := frameAccess image ctx
  obtain ⟨w, run, call⟩ := state.drop ctx env images engine size bound
  obtain ⟨a, via, dropped⟩ := call.run run
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop support free regions.original regions.link runtime
  have saved := data.dropped dropped engine regions occupied clear free apart array bound
  obtain ⟨_, b, checked, _, back, done⟩ :=
    saved.finish dropped.1 (dropped.2.1.trans (Execute.drop_top old)) dropped.2.2.1
      engine env images support clear apart bound
  obtain ⟨c, test, cond⟩ := done.check env images support
  exact ⟨c, via.append ((checked.tail back).trans test), cond⟩

/-- Reattaching the Execute prefix keeps the exact call and reply. -/
theorem conversion_prepend {link kind ptr : Word}
    (path : CheckedTrace p s t) (via : ViaConversion p protect respond link kind ptr len t u) :
    ViaConversion p protect respond link kind ptr len s u := by
  obtain ⟨call, back, before, addr, mapped, ex, pc, ty, read, fields, reply, abi, copy, tail⟩ := via
  exact ⟨call, back, path.trans before, addr, mapped, ex, pc, ty, read, fields,
    reply, abi, copy, tail⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.checkpoint_condition
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.conversion_prepend

end BtcLean.Impl.ISA.RV64.SailCheck
