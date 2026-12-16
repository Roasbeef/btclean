import BtcLean.Impl.ISA.RV64.ExecutePayloadDrop
import BtcLean.Impl.ISA.RV64.ExecutePayloadFinish
import BtcLean.Impl.ISA.RV64.ExecutePoppedPayload

/-!
  # Observing an RV64 data push in the final condition check

  Step advances the locking script index after a single bounded
  payload. DropN converts an ignored error on the empty alternate
  stack. The protected script range then supplies the bytes for
  the Boolean loop inside PopBool.

  Checked claims:
  * The sole external transition before the Boolean observation
    is the reached conversion of the ignored DropN error.
  * The result passed to CheckErrorCondition is castToBool of
    the independently read payload, with no pop error.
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
  {bytes : List UInt8} {i n : Nat}

variable {buf len capacity : Word} {token : Script.Token} {pk rest : List UInt8}
  {step u : State}

/-- The empty prefix at the same address supplies the guard, stack
layout and images for post-parse methods. None of those methods use
a width-one hypothesis about the actual locking script. -/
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
  · simp [Parse.WidthOne]

/-- A readable, disjoint slice in current memory is sufficient for the
checked pop, including when the handler has just allocated the backing. -/
theorem PayloadCondition.observeAt
    (req : PayloadCondition live m old vm main ra (r 27) buf (word bytes.length) capacity t)
    (engine : Allocated p live old vm 440)
    (slot : Span p.readable main 24) (alignedSlot : main.toNat % 8 = 0)
    (access : Span p.readable buf bytes.length)
    (stack : DisjointRead (base old) 296 buf bytes.length)
    (outside : DisjointRead vm 440 buf bytes.length) (limit : bytes.length < 2 ^ 63)
    (payload : ∀ j (hj : j < bytes.length), t.mem (buf + word j) = bytes[j].toBitVec)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old) :
    CheckedArrives p t (PoppedPayload t.mem (base old) vm (r 27) bytes) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, receiver, last, data⟩ := req
  dsimp only at addr dest top thread receiver last data
  subst pc
  obtain ⟨_, plain, head, elem, kept⟩ := data
  have check := reuse free (images.check.after kept)
  have pop := reuse free (images.pop.after kept)
  have nip := reuse free (images.nip.after kept)
  have layout := ctx.access.layout
  have write := region layout.write env.write
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have room : (readLE out (r 27 + 16) 8).toNat < (base old).toNat := by
    rw [kept _ _ ctx.guard ctx.apart]
    exact (enough layout.write env.write ctx.room).2.2
  have one : readLE out (vm + 296) 8 = 1 := by simpa [BitVec.add_assoc] using head.2.1
  obtain ⟨u, path, arg⟩ :=
    toPop check.1 check.2.1 check.2.2.2 write align top
      (by rw [thread]; exact ctx.access.guard) (by rw [thread]; exact room)
      engine.1.2.1 engine.2.2.1 (separate clear).1 receiver last dest plain one
  rw [thread] at arg
  obtain ⟨_, v, run, _, ret, result⟩ :=
    arg.payload pop.1 pop.2.1 pop.2.2.2 nip.1 nip.2.1 nip.2.2.2 write read align
      ctx.access.guard (separate (free _ _ ctx.guard ctx.apart)).1 room
      engine.1.2.1 engine.2.2.1 engine.2.1
      slot alignedSlot
      (separate clear).1 (separate item).1 head elem access stack outside limit payload
  exact ⟨v, path.trans (run.tail ret), result⟩

/-- The checked pop from the final condition uses the same bytes
that the machine passed to executeOpcode in the first Step. -/
theorem PayloadCondition.observe
    (req : PayloadCondition live m old vm main ra (r 27) buf (word bytes.length) capacity t)
    (view : PayloadView p live m old buf bytes)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old) :
    CheckedArrives p t (PoppedPayload t.mem (base old) vm (r 27) bytes) := by
  have engine := (returnedFrame h).engine
  have items := h.2.2.2.2.2.2.2.1
  exact req.observeAt engine (by simpa using items.1.2.1.field 0 24 (by decide)) items.2.2.1
    view.access (separate (free _ _ view.backing view.outside)).1 (engine.apart view.backing)
    view.limit (view.after req.2.2.2.2.2.2.2.2.2.2) env images ctx clear item free

/-- From the first checked data push of the whole locking script,
Step completes and CheckErrorCondition receives the Script Boolean.
One conversion copies the ignored DropN error. -/
theorem FirstPush.observed
    (req : FirstPush p live m old vm main ra (r 27) (r 10) pk (r 12).toNat token [] s t)
    (success : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm main)
    (runtime : Runtime p respond protect (invoke s ra))
    (nonempty : 0 < pk.length) (bound : pk.length ≤ 10000)
    (parsed : Script.Token.read pk[0] (pk.drop 1) = some (token, []))
    (positive : 0 < token.data.length) :
    ∃ prior v, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s ra) v ∧
      PayloadFinal live m old vm main ra (sliceBase (r 10) 0 (r 12).toNat token.opcode)
        (word token.data.length) (sliceCapacity 0 (r 12).toNat token.opcode) prior ∧
      PoppedPayload prior (base old) vm (r 27) token.data v := by
  obtain ⟨view, w, run, single, v, path, call⟩ :=
    req.payloadDrop success env images image ctx clear item free frame
      nonempty bound parsed positive
  have support := frameAccess image ctx
  have engine := (returnedFrame success).engine
  have updated := single.index engine clear (itemEngine success) 1
  obtain ⟨a, via, dropped⟩ :=
    call.run (run.trans path) updated.2.2.2.2.2.2.2 env drop support free
      regions.original regions.link runtime
  have data := single.dropped dropped engine regions clear item (itemEngine success) free
  obtain ⟨_, b, checked, _, back, done⟩ :=
    data.finishPayload dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1
      success env images support clear
  obtain ⟨c, test, cond⟩ := done.check env images support
  obtain ⟨d, scan, result⟩ := cond.observe view success env checks support clear item free
  exact ⟨c.mem, d, via.append ((checked.tail back).trans (test.trans scan)),
    cond.2.2.2.2.2.2, result⟩

end BtcLean.Impl.ISA.RV64.Execute
