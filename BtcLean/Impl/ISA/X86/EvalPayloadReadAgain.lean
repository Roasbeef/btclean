import BtcLean.Impl.ISA.X86.EvalPayloadGrowth

/-!
  # The linked x86-64 reader with a live caller buffer

  The caller retains the exact execution trace and the pointer that
  the linked reader publishes after a possible replacement.

  Checked claims:
  * The second read has a checked path through RET for every suffix.
  * Fitting data needs no external calls. Growth uses the two linked helpers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old : Word} {cap : Nat}
  {loop call : State} {suffix : List UInt8}

/-- The linked reader returns to the pushed address with its ABI
and every protected field intact. The checked path names the published
allocation and both requests if the caller's buffer was too small. -/
theorem SecondCall.read {finish : Word}
    (args : SecondCall base sp fs cursor stop buf cap suffix loop call finish)
    (path : CheckedTrace p loop call)
    (env : Inputs p live loop.mem r base sp low fs err canary cursor suffix.length)
    (reader : Reader p loop.mem base sp fs cursor suffix.length)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (script : DisjointRead sp 1848 cursor suffix.length)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (target : (base + 533).toNat < 2 ^ 47)
    (bufFresh : DataAllocation live p buf cap)
    (runtime : cap < (Output.payload suffix).length →
      Growth p live response base sp low buf cap call) :
    ∃ before t, GetOp.VectorPath p (readerLive live low) response (base + 0xd3b0) (sp - 96)
      (sp + 288#64) buf cap (Output.payload suffix).length call before t ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before t ∧
      GetOp.VectorResult (readerLive live low) (UserPermit p.readable) (UserPermit p.writable)
        call.regs fs call.mem cursor buf cap suffix t := by
  obtain ⟨pc, rs, flags, mem, seg⟩ := call
  obtain ⟨⟨site, child, it, last, dst, vec, same, tls, saved, obj⟩, area, entry, link, clear,
    hdr, frame⟩ := args
  dsimp only at site child it last dst vec same tls saved obj area entry link hdr frame
  subst pc seg
  have images := env.links reader
  have accessNew := env.copy.entry
  rw [newAddress] at accessNew
  have links : GetOp.Links (readerLive live low) (base + 0xd3b0) (sp - 96) mem :=
    ⟨⟨images.reader.span, images.reader.apart, preserve path reader.code reader.exec⟩,
     ⟨images.alloc.span, images.alloc.apart, preserve path images.alloc.mapped accessNew⟩,
     ⟨images.release.span, images.release.apart,
       preserve path images.release.mapped env.release.2.2⟩,
     images.slots⟩
  have key : Output.Protected (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) buf cap (fs + 40) 8 := by
    have gap := env.copy.key.2.2.2.1
    exact ⟨readerSpan env.copy.key.1 (gap.storeField 16 16 (by decide)),
      awaySlots env.copy.depth gap, ⟨Output.narrow reader.key.2.1 (by decide), reader.key.2.2⟩,
      safe.storeField 288 24 (by decide), bufFresh.apart env.copy.key.1⟩
  have prior := env.caller clear
  have caller : Output.Protected (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) buf cap (sp - 8) 8 :=
    ⟨prior.1, prior.2.1, prior.2.2.1, prior.2.2.2.1,
      bufFresh.apart (prior.1.mono fun _ h => h.1)⟩
  have perm : GetOp.ReaderAccess p (base + 0xd3b0) fs rs cursor suffix.length := by
    refine ⟨reader.exec, reader.key.1, ?_, ?_, ?_⟩ <;> rw [area]
    · exact reader.read
    · simpa [slots] using reader.write.field 0 88 (by decide)
    exact ⟨env.readable, access.field 184 8 (by decide), write.field 184 8 (by decide),
      write.field 180 4 (by decide)⟩
  have canWrite : UserSpan p.writable buf cap := bufFresh.2.1
  have result := GetOp.checked_vector (perm := p) (base + 0xd3b0 - coreAMD64GetOpBase)
    rs fs flags mem cursor buf finish cap suffix (readerLive live low) response
  rw [BitVec.sub_add_cancel] at result
  obtain ⟨before, t, route, ret, step, done⟩ :=
    result entry (by rw [area, vec]; exact env.space reader write script bufFresh)
      (by rw [area, vec]; exact env.protected) hdr (by rw [area]; exact links)
      (by rw [area, vec]; exact bufferOutside reader write accessNew bufFresh)
      (by rw [area, vec]; exact bufferOutside reader write env.release.2.2 bufFresh)
      (by rw [area, vec]; exact key) (by rw [area, vec, child]; exact caller)
      perm (by rw [area, vec]; exact env.buffer access write reader)
      (fun fits => by simpa using canWrite.field 0 _ (Nat.zero_add _ ▸ fits))
      (by rw [link]; exact target)
      (by rw [area]; exact fun h => (runtime h).reader)
  rw [area, vec] at route
  exact ⟨before, t, route, ret, step, done⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
