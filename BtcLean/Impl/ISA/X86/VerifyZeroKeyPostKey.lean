import BtcLean.Impl.ISA.X86.VerifyZeroKeyPostSpace
import BtcLean.Impl.ISA.X86.EvalCheckerPopNullKey
import BtcLean.Impl.ISA.X86.VerifyNullPostKey

/-!
  # Discarding a null key and an optional signature

  The null key pointer skips the first delete call. The signature
  pop then releases a nonempty payload or skips its null pointer.

  Checked claims:
  * The first pop only shortens the stack.
  * The second pop requests one delete exactly for a nonempty signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {hash signature : List UInt8} {flags : Script.Flags} {origin done first t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The first pop saw a null pointer and left both stack bounds in
the registers read by the second pop. -/
structure NullKeyPop (done first : State) : Prop where
  /-- The success test and the null jump need no service call. -/
  path : CheckedTrace permissions done first
  /-- The jump enters the signature pop past its two reloads. -/
  pc : first.pc = coreAMD64EvalScriptBase + 13785
  /-- The segment and direction are unchanged. -/
  env : first.fsBase = 0x6000 ∧ first.directionFlag = false
  /-- The four stack arguments have been discarded. -/
  regs : Eval.Live sp (registers 6) first.regs
  /-- RAX holds the shortened end and RCX the array. -/
  bounds : first.regs 0 = Core.SequencePool.headers 4 + 24 ∧
    first.regs 1 = Core.SequencePool.headers 4
  /-- Only the occupied end changed. -/
  mem : first.mem = storeLE 8 done.mem (sp + 1992#64) (Core.SequencePool.headers 4 + 24)

omit supplied in
/-- Outside the occupied end, the null pop preserves every read. -/
theorem NullKeyPop.readAt (h : NullKeyPop done first) {a : Word} {k : Nat}
    (hi : DisjointRead (sp + 1992#64) 8 a k) : readLE first.mem a k = readLE done.mem a k := by
  rw [h.mem]
  exact hi.read_store _ _

omit supplied in
/-- The external images and all loop fields survive the null pop. -/
theorem NullKeyPop.reads (h : NullKeyPop done first) : ComparedReads done.mem first.mem := by
  refine ⟨fun a k safe => h.readAt (safe.1.2.2.1.storeField 1992 8 (by decide)), ?_⟩
  intro off k fit
  have hi : DisjointRead (sp + 1992#64) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    h.readAt (hi.field off.toNat k fit)

/-- The helper result passes its test and the empty key is dropped
without a delete call. -/
theorem ZeroKeyPost.popKey (h : ZeroKeyPost flags hash signature origin done)
    (size : hash.length = 20) : ∃ first, NullKeyPop done first := by
  obtain ⟨image, _⟩ := h.source.inputCode size
  obtain ⟨top, tls, df, bp, script⟩ := h.frame
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13704 74
  have fetch := region_span ex (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← key_eq] at text fetch
  have item : Core.Output.Holds done.mem (Core.SequencePool.headers 4 + 24) 0 (0 + word 0) [] :=
    h.stack.storage.1 1 (by simp)
  have run := popNullKey (f := done.flags) (fs := done.fsBase) text fetch rfl
    top bp (by rw [h.result.1]; rfl) h.control.fields.main h.stack.header item.1.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    h.resources.2.1.2.1
  rw [show coreAMD64EvalScriptBase + 13704#64 + 0 = done.pc from h.pc.symm] at run
  obtain ⟨_, first, path, pc, seg, rsp, rbp, kept, _, last, start, mem⟩ := run
  have trace : CheckedTrace permissions done first := path
  exact ⟨first, path, pc, ⟨seg.trans tls, trace.direction.trans df⟩,
    ⟨rsp, rbp, kept.trans script⟩, ⟨last, start⟩, mem⟩

/-- An empty signature leaves through the null jump to the test of
the result byte. -/
theorem ZeroKeyPost.popEmpty (h : ZeroKeyPost flags hash signature origin done)
    (size : hash.length = 20) (one : NullKeyPop done first) (none : signature = []) :
    ∃ t, CheckedTrace permissions first t ∧ t.pc = coreAMD64EvalScriptBase + 13834 ∧
      t.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) t.regs ∧
      t.regs 3 = Core.SequencePool.headers 4 ∧
      t.mem = storeLE 8 first.mem (sp + 1992#64) (Core.SequencePool.headers 4) := by
  have image := ((h.source.after one.reads.1).inputCode size).1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13778 52
  have fetch := region_span ex (by decide +kernel : 13778 + 52 ≤ coreAMD64EvalScript.size)
  rw [← signature_eq] at text fetch
  have item := h.stack.storage.1.head
  rw [ite_eq_left none] at item
  have empty : readLE first.mem (Core.SequencePool.headers 4) 8 = 0 :=
    (one.readAt (separate (by decide) (by decide) (by decide))).trans item.1.1
  have arg := (one.reads.2 160 8 (by decide)).trans h.control.fields.main
  have run := popBothNull (f := first.flags) (fs := first.fsBase) text fetch rfl
    one.regs.1 one.regs.2.1 one.bounds.1 one.bounds.2 arg empty
    (readable (by decide)) (writable (by decide) (by decide)) h.resources.2.1.2.1
  rw [show coreAMD64EvalScriptBase + 13778#64 + 7 = first.pc from one.pc.symm] at run
  obtain ⟨_, t, path, loc, tls, rsp, bp, script, dst, mem⟩ := run
  exact ⟨t, path, loc, tls.trans one.env.1, ⟨rsp, bp, script.trans one.regs.2.2⟩, dst, mem⟩

/-- A nonempty signature is released through its measured capacity,
with the return link at EvalScript +13830. -/
theorem ZeroKeyPost.popSignature (h : ZeroKeyPost flags hash signature origin done)
    (size : hash.length = 20) (one : NullKeyPop done first) (some : signature ≠ []) :
    ∃ t, InputRelease first (Core.SequencePool.headers 4) (Core.SequencePool.payload 0)
      (coreAMD64EvalScriptBase + 13830) signature.length 14 t := by
  obtain ⟨image, del⟩ := (h.source.after one.reads.1).inputCode size
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 13778 52
  have fetch := region_span ex (by decide +kernel : 13778 + 52 ≤ coreAMD64EvalScript.size)
  rw [← signature_eq] at text fetch
  have item := h.stack.storage.1.head
  rw [ite_eq_right some] at item
  have gap : DisjointRead (sp + 1992#64) 8 (Core.SequencePool.headers 4) 24 :=
    separate (by decide) (by decide) (by decide)
  have kept := item.1.after fun i hi => one.readAt (gap.field i 8 hi)
  have arg := (one.reads.2 160 8 (by decide)).trans h.control.fields.main
  have run := popSignatureAfterNull (f := first.flags) (fs := first.fsBase) text fetch rfl
    one.regs.1 one.regs.2.1 one.bounds.1 one.bounds.2 arg kept (by decide)
    (readable (by decide)) (writable (by decide) (by decide)) h.resources.2.1.2.1
    (h.resources.2.apart (held (by decide))).flip (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13778#64 + 7 = first.pc from one.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  exact releaseInput path edge (by decide) (by decide) one.env.2 one.regs.2.2 one.env.1 del

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
