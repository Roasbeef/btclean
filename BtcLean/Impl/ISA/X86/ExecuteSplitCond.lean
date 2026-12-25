import BtcLean.Impl.ISA.X86.ExecuteSplitStack

/-!
  # The final condition call from two x86-64 pushes

  Checked claims:
  * The last opcode may leave any legal depth with at least one item.
  * Step checks aggregate depth two, increments the locking script's
    opcode index to one and takes the actual second DropN path.
  * At the linked condition call, the top header still points at the
    second payload and the engine records depth two.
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

variable {sig : List UInt8} {first second : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- After the final depth test, the reached DropN call preserves
the top item at any legal depth and the condition check follows. -/
theorem PushData.lockingConditionAt (bound : d < 1000)
    (data : PushData live m old vm main buf len capacity 1 d w.mem)
    (saved : SavedCalls w.mem (child old) vm (r 5) ra)
    (trace : CheckedTrace p t w)
    (arrival : CheckedArrives p w (DropAt w.mem (child old) fs vm (r 14) ordinal))
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main d))
    (runtime : Runtime p respond protect t) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v ∧
      PushCondition live m old fs vm main (r 5) ra (r 14) buf len capacity d v := by
  have obj := (returnedFrame h).engine
  have space := PushSpace.ofReturned (.of h) env image ctx outside
  have support := frameAccess image ctx
  obtain ⟨_, _, run, call⟩ := arrival
  obtain ⟨v, via, dropped, keep⟩ :=
    call.afterLive (trace.trans run) data.kept obj env support drop regions free runtime
  have slot := outside.storeField (24 * d) 24 (by omega)
  have away := space.away.storeField (24 * d) 24 (by omega)
  obtain ⟨saved, retained⟩ := data.dropped saved regions free clear slot away obj keep
  obtain ⟨_, x, tail, final⟩ :=
    retained.finish saved dropped obj env images support clear free slot away
  exact ⟨x, via.append tail, final⟩

/-- At a terminal DropN with depth two, the checked error conversion
and Step return preserve the top slice and the caller's saved links. -/
theorem PushData.lockingCondition
    (data : PushData live m old vm main buf len capacity 1 1 w.mem)
    (saved : SavedCalls w.mem (child old) vm (r 5) ra)
    (trace : CheckedTrace p t w)
    (arrival : CheckedArrives p w (DropAt w.mem (child old) fs vm (r 14) 1))
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main 1))
    (runtime : Runtime p respond protect t) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v ∧
      PushCondition live m old fs vm main (r 5) ra (r 14) buf len capacity 1 v :=
  data.lockingConditionAt (ordinal := 1) (by decide) saved trace arrival h env images image ctx
    clear free outside drop regions runtime

/-- At the end of the locking script, Step ignores the alternate
stack error and calls the final condition method on the original engine. -/
theorem SplitStack.condition
    (done : SplitStack p live m old vm main (r 5) ra script sigCap (r 0) (r 1)
      sig pk first second t u w)
    (thread : t.regs 14 = r 14) (tls : t.fsBase = fs)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main 1))
    (runtime : Runtime p respond protect t) (bound : pk.length ≤ 10000) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v ∧
      PushCondition live m old fs vm main (r 5) ra (r 14)
        (sliceBase (r 0) 0 (r 1).toNat second.opcode) (word second.data.length)
        (sliceCapacity 0 (r 1).toNat second.opcode) 1 v := by
  obtain ⟨_, _, _, empty, _, cond, _⟩ := done.context
  have arrival := done.post.singleDrop done.read thread tls (returnedFrame h).engine env
    images ctx bound (by decide) cond empty
  have data : PushData live m old vm main
      (sliceBase (r 0) 0 (r 1).toNat second.opcode) (word second.data.length)
      (sliceCapacity 0 (r 1).toNat second.opcode) 1 1 w.mem :=
    ⟨done.plain, done.clean, done.post.done.back.2.2.2.2.2.2.2.2.2.2.1,
      done.post.item.header, done.post.kept⟩
  exact data.lockingCondition done.post.saved (done.read.trace.trans done.run)
    arrival h env images image ctx clear free outside drop regions runtime

end BtcLean.Impl.ISA.X86.Execute
