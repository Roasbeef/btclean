import BtcLean.Impl.ISA.X86.ExecutePushFinal
import BtcLean.Impl.ISA.X86.ExecutePopReturn

/-!
  # Observing the only pushed payload on x86-64

  The parser and first Step use the full locking script. After Step
  has checked exhaustion the drop, final condition and pop callers
  use only the frame and guard facts of the earlier parser interface.
  The empty prefix supplies just those facts. The live range still
  covers the entire represented script, including every payload byte.

  Checked claims:
  * A single data push executes the alternate-stack drop and the
    condition call with its exact pointer, length and capacity.
  * The source stays live through the conversion and both pop calls.
  * PopBool returns castToBool of the original bytes to the caller.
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


open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {w : State} {protect : Word → Prop}

/-- The empty prefix of the represented script supplies frame and
guard access for callers that no longer read any script tokens. -/
theorem frameAccess (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes) :
    Parsing p live m old g data [] := by
  have access := ctx.access
  have empty {a : Word} {n : Nat} : DisjointRead a n data 0 := fun _ h => False.elim (by omega)
  refine ⟨⟨access.layout, access.guard, access.guardFrame, access.guardSpill,
    ⟨empty, access.tables.2⟩, ⟨empty, access.spill.2⟩, access.separate, access.barrier,
    access.flag, access.flagSpill, ?_⟩, image.parser, image.next, image.guard, image.apart,
    image.room, ⟨empty, ctx.outside.2⟩, ?_, image.pointer, image.records, image.hits, ?_,
    image.tables, ?_⟩
  · simp
  · simpa using ctx.backing.field 0 0 (by omega)
  · simp
  · simp [RV64.Parse.WidthOne]

private theorem payloadAfter {heap : Memory}
    (path : ReadOpcode p t (child old) vm data bytes 0 capacity.toNat token [] 0 0 u)
    (done : PushedSlice p t (child old) vm main data bytes 0 capacity.toNat 0 1003 token 0 0 u w)
    (ctx : ParseInput p live m old g data capacity bytes) (pos : 0 < token.data.length)
    (before : Preserved live old 296 m w.mem) (after : Preserved live old 296 m heap) :
    ∀ j (hj : j < token.data.length),
      heap (sliceBase data 0 capacity.toNat token.opcode + word j) = token.data[j].toBitVec := by
  obtain ⟨_, _, _, _, _, _, _, _, published, _⟩ := path
  obtain ⟨ptr, size⟩ := published.bounds ctx.fits pos
  intro j hj
  have span := ctx.backing.field _ token.data.length size
  have gap := ctx.outside.1.field _ token.data.length size
  rw [ptr]
  have current := done.contents j hj
  rw [ptr] at current
  exact (after.byte span gap hj).trans ((before.byte span gap hj).symm.trans current)

/-- After a single payload push on the second script, the checked
drop, condition and pop calls observe the value of the pushed bytes.
The only external call from Execute is the conversion of error 28. -/
theorem FirstPush.observed
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) (r 0)
      bytes (r 1).toNat token [] s u)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) bytes)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm main)
    (runtime : Runtime p respond protect (invoke s ra))
    (bound : bytes.length ≤ 10000) (pos : 0 < token.data.length)
    (limit : token.data.length ≤ 520) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 (invoke s ra) v ∧
      Observed live m old fs vm (r 5) ra (r 14)
        (if Script.castToBool token.data then 1 else 0) v := by
  obtain ⟨_, start, entry, path, _, w, run, _, last, done, saved, _, kept⟩ := first
  obtain ⟨post, _, v, route, req⟩ :=
    done.drop entry path h clear saved kept env images ctx bound
  have support := frameAccess image ctx
  have toDrop := (start.trans path.trace).trans ((run.tail last).trans route)
  obtain ⟨a, via, dropped, preserve⟩ :=
    req.afterItem toDrop post h env support drop regions free runtime
  have data := post.throughNopItem regions free clear item (itemEngine h)
    (fun _ _ alive => (returnedFrame h).engine.apart alive)
    (fun a k alive gap idx _ => preserve a k alive gap idx)
  obtain ⟨_, b, checked, _, back, completed, _⟩ :=
    dropped.finish data h env images support clear
  obtain ⟨_, c, check, cond, _⟩ := completed.check env images support clear item free
  obtain ⟨_, d, pop, removed⟩ := cond.remove h env checks support clear item free
  have contents := payloadAfter path done ctx pos kept (heap := d.mem)
  have preserved : Preserved live old 296 m d.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, keep⟩ := removed
    exact keep
  obtain ⟨_, e, scan, _, ret, result⟩ :=
    removed.payload env checks support (done.readable pos) limit (contents preserved)
  exact ⟨e, via.append ((checked.tail back).trans (check.trans (pop.trans (scan.tail ret)))),
    result⟩

end BtcLean.Impl.ISA.X86.Execute
