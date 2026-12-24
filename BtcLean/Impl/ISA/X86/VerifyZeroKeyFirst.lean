import BtcLean.Impl.ISA.X86.VerifyZeroKeySource

/-!
  # Saving the signature below an empty key

  The first iteration has its usual allocation and copy for a nonempty
  signature. An empty signature only clears its saved header.

  Checked claims:
  * A nonempty signature reaches the linked allocator with its full length.
  * Both forms continue at +1428 with the first saved slot complete.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh emptyTop)
open Eval.Payload.Initial (zeroKeyItems)
open GetOp (UserPermit)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The returned header pointer drives the first clear and the
signature slot supplies the positive allocation size. -/
theorem zeroKeyCall
    (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (pos : 0 < signature.length) (size : signature.length ≤ 520)
    (request : SavedPairRequest t s) (reply : Granted 1302 vector 48 s b) :
    ∃ c, Pending false signature.length b c := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have prior : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have loaded := Eval.preserve request.path prior ex
  rw [← reply.memory] at loaded
  have saved := reply.keep.2.2.2.1
  have index := (saved 3 (by decide)).trans request.saved.2.2
  have bp := (saved 5 (by decide)).trans request.saved.1
  have endAt := request.bounds.1
  have src := VectorFrame.header request.writes
    (separate (by decide) (by decide) (by decide) :
      DisjointRead sp 1920 (Core.SequencePool.headers 2) 24) (heldSignature h.main pos).1
  have order : readLE b.mem (sp + 1904#64) 8 ≠ b.regs 3 := by
    rw [reply.memory, endAt, index]
    decide
  have phase := requestCopyPayload (f := b.flags) (fs := b.fsBase)
    (n := signature.length) (buf := Core.SequencePool.payload 0) loaded (readable (by decide))
    (writable (by decide) (by decide)) reply.rsp bp order
    (by rw [index]; exact readable (by decide))
    (by rw [reply.value]; exact vectorFresh.2.1.field 0 24 (by decide))
    pos size (by rw [reply.memory, index]; exact src.1)
    (by rw [reply.memory, index]; exact src.2.1) (by decide) ex
  rw [← reply.pc] at phase
  obtain ⟨_, c, path, pc, tls, top, frame, status, old, dst, vec, len, arg,
    link, read, mem⟩ := phase
  have trace : CheckedTrace permissions b c := path
  have alloc := request.call.2.1
  have exe := request.call.2.2.1
  have same : c.pc = s.pc := pc.trans request.call.1.symm
  rw [← reply.memory] at alloc
  rw [reply.value] at mem
  refine ⟨c, trace, ⟨pc, ?_, same ▸ exe, top, by rw [top]; decide, read, link, arg⟩,
    ⟨tls.trans (reply.keep.2.2.1.trans request.tls), frame,
      status.trans ((saved 15 (by decide)).trans request.saved.2.1)⟩,
    ⟨old.trans index, dst.trans reply.value, vec.trans reply.value⟩,
    len, ?_, mem⟩
  · rw [same]
    exact Eval.preserve trace alloc exe
  rw [mem]
  exact copyCleared (separate (by decide) (by decide) (by decide))

/-- The first iteration copies a nonempty signature and clears the
header of an empty one. -/
def SignatureSaved (signature : List UInt8) (b u : State) : Prop :=
  if signature = [] then NullAdvanced b u
  else Iteration false (Core.SequencePool.payload 0) signature b u

/-- Both forms leave the loop at its second entry with the original
signature in the first saved slot. -/
structure FirstSlot (signature : List UInt8) (b u : State) : Prop where
  /-- The first iteration selects the next header. -/
  pc : u.pc = coreAMD64VerifyScriptBase + 1428
  /-- The caller, status pointer and thread remain live. -/
  caller : u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs
  /-- The source and destination both address the empty key. -/
  slots : u.regs 3 = source true ∧ u.regs 13 = cursor true ∧ u.regs 14 = vector
  /-- The first saved header describes the original signature. -/
  item : Output.Holds u.mem vector (if signature = [] then 0 else buffer false)
    ((if signature = [] then 0 else buffer false) + word signature.length) signature
  /-- Reads before the current allocation keep their values. -/
  kept : Kept false b.mem u.mem

/-- The selected route supplies the common loop state. -/
theorem SignatureSaved.slot (h : SignatureSaved signature b u) : FirstSlot signature b u := by
  by_cases none : signature = []
  · subst none
    obtain ⟨_, pc, caller, slots, item, writes⟩ := h
    exact ⟨pc, caller, slots, ⟨item, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,
      fun _ _ _ _ other => writes _ _ other⟩
  rw [SignatureSaved, ite_eq_right none] at h
  obtain ⟨last, kept⟩ := h.done
  refine ⟨last.pc, last.caller, last.slots, ?_, kept⟩
  rw [ite_eq_right none]
  exact last.item

/-- The payload counter and copy import are unchanged. -/
theorem SignatureSaved.supply (h : SignatureSaved signature b u) (start : Supply b.mem 2) :
    Supply u.mem 2 := by
  by_cases none : signature = []
  · subst none
    exact start.path (NullAdvanced.path h)
  rw [SignatureSaved, ite_eq_right none] at h
  exact Iteration.supply h start

/-- After the two-header reply the loop saves the signature
using the bytes and pointers of the first interpreter's stack. -/
theorem saveSignature
    (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (size : signature.length ≤ 520)
    (request : SavedPairRequest t s) (reply : Granted 1302 vector 48 s b) :
    ∃ v, SignatureSaved signature b v := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have start : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have spills : Heap.Preserved (occupied vector) sp 1920 t.mem b.mem := by
    rw [reply.memory]
    exact Heap.of_framed request.writes
  have supply := h.supply.path request.path
  have text := Eval.preserve request.path start ex
  rw [← reply.memory] at supply text
  have src := zeroKeyStack h spills
  by_cases none : signature = []
  · subst none
    exact firstNull request reply (emptySignature src) text ex
  have pos := List.length_pos_of_ne_nil none
  obtain ⟨c, pending⟩ := zeroKeyCall h small pos size request reply
  obtain ⟨read, input, gap⟩ := zeroKeyPayload h pos
  have stop : readLE b.mem (sp + 1904#64) 8 = Core.SequencePool.headers 2 + 48 := by
    rw [reply.memory]
    exact request.bounds.1
  obtain ⟨v, left⟩ := pending.finish pos size (heldSignature src pos) read input gap stop
    supply text ex
  refine ⟨v, ?_⟩
  rw [SignatureSaved, ite_eq_right none]
  exact left

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
