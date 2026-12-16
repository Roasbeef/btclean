import BtcLean.Impl.ISA.X86.EvalDeletionRefresh
import BtcLean.Impl.ISA.X86.VerifyUnlockFindScan

/-!
  # The resolved move on each deletion iteration

  The old and prospective ends lie inside the 28-byte data
  region of the inline result. The same linked import and
  copy contract as the push builder handle the empty suffix.

  Checked claims:
  * Both empty and nonempty fragments reach the zero-count service.
  * Its actual response resumes at +209 with the destination saved.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

/-- The retained-fragment helper stores the current end on the stack
and moves zero bytes between two in-bounds positions. -/
structure FindShift (data : Word) (h n : Nat) (s stub back : State) : Prop where
  /-- The routine takes the direct branch and calls the import. -/
  path : CheckedTrace permissions s stub
  /-- The linked stub reaches the concrete zero-count response. -/
  shift : BuilderShift (findSP - 8) (coreAMD64FindAndDeleteBase + 209)
    (findSP + 80 + word h) (findSP + 80 + word h + word n) stub back
  /-- Only the old end and the return word were written. -/
  frame : Scan.Framed s.mem back.mem (findSP - 8) 16
  /-- The next store adds the fragment width to the current size. -/
  pc : back.pc = coreAMD64FindAndDeleteBase + 209
  /-- The caller's stack and guard base survive. -/
  stack : back.regs 4 = findSP ∧ back.fsBase = 0x6000
  /-- The old output end is available for the byte loop. -/
  dest : readLE back.mem findSP 8 = findSP + 80 + word h
  /-- RBX, R12 and RBP describe the input interval and its width. -/
  input : back.regs 3 = data ∧ back.regs 12 = data + word n ∧ back.regs 5 = word n
  /-- The scan state survives the call. -/
  kept : back.regs 13 = s.regs 13 ∧ back.regs 14 = s.regs 14 ∧ back.regs 15 = s.regs 15

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured interval and both current pointers supply the actual
stub arguments. Returning from that service changes no bytes. -/
theorem FindLoop.shift (loop : FindLoop hash signature buffer r data (data + word n)
    bytes deleted s) (size : hash.length = 20) (room : bytes.length + n ≤ 25) :
    ∃ stub back, FindShift data bytes.length n s stub back := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := loop.inputs.source.findCode size
  obtain ⟨_, a, first, next, fs, mem, top, src, width, len, stop, gone, pat, hi⟩ :=
    retainSize (fs := s.fsBase) (f := s.flags) code ex loop.frame.1 loop.start loop.size
      (readable (by decide)) loop.locals.input room
  rw [← loop.pc] at first
  change CheckedTrace permissions s a at first
  obtain ⟨_, stub, steps, pc, tls, saved, rsp, dst, old, count, held⟩ :=
    retainMove (fs := a.fsBase) (f := a.flags) (Eval.preserve first code ex) ex top len room
      (mem.symm ▸ loop.locals.spill) (mem.symm ▸ loop.locals.storage) (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide))
  rw [← next] at steps
  rw [mem] at saved
  have path : CheckedTrace permissions s stub := first.trans steps
  have supply : Supply s.mem (issued s.mem) := ⟨rfl, loop.inputs.source.memmove size⟩
  have live : UserSpan permissions.readable (findSP + 80) 28 := readable (by decide)
  have fit : UserSpan permissions.writable (findSP + 80) 28 := writable (by decide) (by decide)
  obtain ⟨back, shift⟩ := BuilderShift.ofResolved (link := coreAMD64FindAndDeleteBase + 209)
    (supply.path path).2 (path.direction.trans loop.frame.2.2)
    pc rsp (by decide) (readable (by decide)) (by rw [saved, Scan.read_eight])
    (by decide) old dst (live.field bytes.length 1 (by omega))
    (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact fit.field _ 1 (by omega)) count
  obtain ⟨link, stack, guard, ok⟩ := shift.resumed
  have keep (i : Nat) (inside : i ∈ [3, 5, 12, 13, 14, 15]) :=
    (ok i inside).trans (held i inside)
  refine ⟨stub, back, path, shift, ?_, link,
    ⟨stack, guard.trans (tls.trans (fs.trans loop.frame.2.1))⟩, ?_,
    ⟨(keep 3 (by decide)).trans src, (keep 12 (by decide)).trans stop,
      (keep 5 (by decide)).trans width⟩,
    (keep 13 (by decide)).trans gone, (keep 14 (by decide)).trans pat,
    (keep 15 (by decide)).trans hi⟩
  · rw [shift.mem, saved]
    intro a k gap
    erw [(gap.storeField 0 8 (by decide)).read_store,
      (gap.storeField 8 8 (by decide)).read_store]
  rw [shift.mem, saved, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    Scan.read_eight]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
