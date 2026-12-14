import BtcLean.Impl.ISA.RV64.EvalPayloadSpareRuntime

/-!
  # Transferring the exact RV64 reader bytes

  The first response may change memory below the interpreter's
  stack pointer. The live ranges suffice to reload the same source
  pointers, original PLT binding and payload.

  Checked claims:
  * The new element contains the original reader bytes before publication.
  * The caller, prior headers and prepared slot survive the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

open StackCopy (prepared prepared_frame)

/-- The byte path and the library path preserve all live executable images. -/
theorem ViaCopy.mapped {code : Array (BitVec 8)}
    (run : ViaCopy p live response base fn sp buf ptr n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  unfold ViaCopy at run
  split at run
  · exact run.mapped image ex.2
  obtain ⟨_, ⟨_, steps, _, _, _, _, _, _, back, _⟩, last⟩ := run
  exact last.mapped (back.2.2.mapped span (steps.mapped image ex.2)) ex.2

/-- The protected jump slot and stub are still bound to the same
resolved function when the in-place constructor uses memmove. -/
theorem Library.after (lib : Library p live response bias fn array count bytes.length m)
    (env : Layout p live m base r array buf d count cap bytes)
    (keep : Heap.Preserved (withBuffer live array (24 * count)) (array + word (24 * d))
      24 m heap) :
    StackCopy.Import p (withBuffer live array (24 * count)) response bias fn
      (array + word (24 * d)) bytes.length heap := by
  intro many
  obtain ⟨⟨image, exec, access, value, bit⟩, code, cell, runtime⟩ := lib many
  have gap := env.apart cell
  exact ⟨⟨keep.mapped (prior code) (env.apart code) image, exec, access,
    (keep _ _ (prior cell) gap).trans value, bit⟩, runtime, gap⟩

/-- The payload transfer reaches publication with its destination
and exact length, both old stack bounds, and all live bytes outside
the new slot preserved from the dispatch site. -/
theorem Layout.move (env : Layout p live m (bias + coreRV64EvalScriptBase)
      r array buf d count cap bytes)
    (lib : Library p live response bias fn array count bytes.length m)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 1214)
    (held : Held r s.regs) (point : s.regs 8 = array + word (24 * d))
    (size : s.regs 20 = word bytes.length) (dst : s.regs 10 = ptr)
    (keep : Heap.Preserved (withBuffer live array (24 * count)) (array + word (24 * d))
      24 m s.mem)
    (fresh : Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable
      0 0 ptr bytes.length) :
    let slot := array + word (24 * d)
    let allLive := withBuffer live array (24 * count)
    ∃ u, ViaCopy p allLive response (bias + coreRV64EvalScriptBase) fn (r 2) buf ptr
        bytes.length s u ∧
      u.pc = bias + coreRV64EvalScriptBase + 1258 ∧ Held r u.regs ∧
      u.regs 8 = slot ∧ u.regs 20 = word bytes.length ∧ u.regs 15 = ptr ∧
      Heap.Preserved allLive slot 24 m u.mem ∧
      Output.Header u.mem slot ptr ptr (ptr + word bytes.length) ∧
      (∀ i, ∀ hi : i < bytes.length, u.mem (ptr + word i) = bytes[i].toBitVec) := by
  have mapped := keep.mapped (prior env.code) (env.apart env.code) env.image
  have sp := held 2 (by decide)
  have align : (r 2).toNat % 8 = 0 := by have := env.aligned; omega
  have endPtr := env.reader.1.2.1
  rw [BitVec.add_assoc] at endPtr
  have source : Span live buf bytes.length := by
    simpa using env.source.field 0 bytes.length (by simpa using env.fits)
  have gap := env.apart env.frame
  have field (i : Nat) (fits : i + 8 ≤ 1744) :=
    keep _ _ (prior (env.frame.field i 8 fits)) (gap.field i 8 fits)
  obtain ⟨slotLive, write, wa, _⟩ := env.unused
  obtain ⟨t, trace, site⟩ :=
    transfer mapped (sp.symm ▸ env.access) (sp.symm ▸ align) write wa (sp.symm ▸ gap)
      (by rw [sp]; exact (field 320 (by decide)).trans endPtr)
      (by rw [sp]; exact (field 312 (by decide)).trans env.reader.1.1)
      pos bound env.readable fresh.2.1 (fresh.apart (prior source)) held point size dst env.exec
  rw [← pc] at trace
  obtain ⟨u, run, place, saved, next, len, data, kept, copied⟩ :=
    copy trace rfl site mapped env.exec (prior env.code) env.aligned pos bound env.readable
      (prior source) fresh.2.1 ⟨fresh.2.1.1, fresh.1.2.2.2⟩ (lib.after env keep)
  have frame := prepared_frame s.mem (array + word (24 * d)) ptr bytes.length
  refine ⟨u, run, place, saved, next, len, data,
    (keep.trans (Heap.of_framed frame)).respond kept, ?_, ?_⟩
  · exact (StackCopy.prepared_header s.mem _ _ _).after
      fun i hi => kept.read (slotLive.field i 8 hi)
  intro i hi
  have away := env.apart source
  exact (copied i hi).trans ((frame.byte away hi).trans
    ((keep.byte (prior source) away hi).trans (env.reader.2 i hi)))

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
