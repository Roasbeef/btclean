import BtcLean.Impl.ISA.X86.ExecuteTopItem
import BtcLean.Impl.ISA.X86.ExecuteSplitPop

/-!
  # The final stack check of btcd on x86-64 for any top item

  Checked claims:
  * The engine drops the empty alternate stack, pops the top item and gets the
    Script Boolean of its bytes.
  * The item may lie in any memory that the runtime keeps.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (completedStep completedStep_framed)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {m heap out : Memory} {r : Nat → Word} {a : Word} {n : Nat}
  {old fs vm pair script sigSize sigCap main alt ra buf cap next : Word}
  {item pk : List UInt8} {d : Nat} {t w : State}

/-- Memory that keeps the bytes of the item keeps the item. -/
theorem TopItem.keep (top : TopItem p protect old vm buf item heap)
    (kept : ∀ j, j < item.length → readLE out (buf + word j) 1 = readLE heap (buf + word j) 1) :
    TopItem p protect old vm buf item out :=
  { top with
    bytes := fun j hj => by
      have eq := kept j hj
      rw [readByte, readByte] at eq
      have same : out (buf + word j) = heap (buf + word j) := by
        have cut := congrArg (BitVec.setWidth 8) eq
        simpa using cut
      exact same.trans (top.bytes j hj) }

/-- Popping an item writes only the frames and the depth of the engine. -/
theorem poppedAt_read (frame : DisjointRead (child old) 440 a n)
    (engine : DisjointRead vm 440 a n) :
    readLE (poppedAt heap (child old) vm d) a n = readLE heap a n :=
  ((engine.storeField 296 8 (by decide)).read_store _ _).trans
    (((frame.storeField 280 8 (by decide)).read_store _ _).trans (toNip_framed _ _ a n frame))

/-- After the last opcode of the locking script, the engine drops the empty
alternate stack and pops the top item. The result is the Script Boolean of the
item. -/
theorem PushData.observe (bound : d < 1000)
    (data : PushData live m old vm main buf (word item.length) cap 1 d w.mem)
    (top : TopItem p protect old vm buf item w.mem)
    (saved : SavedCalls w.mem (child old) vm (r 5) ra) (trace : CheckedTrace p t w)
    (arrival : CheckedArrives p w (DropAt w.mem (child old) fs vm (r 14) next))
    (h : Success p live old fs vm pair m r script sigSize sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main d))
    (runtime : Runtime p respond protect t) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v ∧
      ObservedAt live m old fs vm (r 5) ra (r 14)
        (if Script.castToBool item then 1 else 0) d v := by
  have obj := (returnedFrame h).engine
  have space := PushSpace.ofReturned (.of h) env image ctx outside
  have support := frameAccess image ctx
  obtain ⟨_, _, run, call⟩ := arrival
  obtain ⟨u, via, dropped, keep⟩ :=
    call.afterLive (trace.trans run) data.kept obj env support drop regions free runtime
  have slot := outside.storeField (24 * d) 24 (by omega)
  have away := space.away.storeField (24 * d) 24 (by omega)
  obtain ⟨saved, retained⟩ := data.dropped saved regions free clear slot away obj keep
  obtain ⟨_, x, tail, mem, final⟩ :=
    retained.finishExact saved dropped obj env images support clear free slot away
  obtain ⟨_, y, pop, removed⟩ := final.removeLength bound h env checks support clear slot free
  have same : y.mem = poppedAt x.mem (child old) vm d := removed.2.2.2.2.2.2.2.2.2.2.2.2.1
  have last := top.keep (out := y.mem) fun j hj => by
    have frame := top.stack.field j 1 (by omega)
    have engine := top.engine.field j 1 (by omega)
    rw [same, mem]
    exact (poppedAt_read frame engine).trans
      (((frame.storeField 376 8 (by decide)).read_store _ _).trans
        ((completedStep_framed _ _ _ _ engine).trans
          (keep _ _ (top.held.field j 1 (by omega)) (fun i hi => le_trans (by decide) (frame i hi))
            (engine.storeField 160 8 (by decide)))))
  obtain ⟨_, z, scan, _, ret, result⟩ :=
    removed.payload env checks support last.read last.small last.bytes
  exact ⟨z, via.append (tail.trans (pop.trans (scan.tail ret))), result⟩

end BtcLean.Impl.ISA.X86.Execute
