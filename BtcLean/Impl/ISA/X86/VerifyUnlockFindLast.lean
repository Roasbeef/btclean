import BtcLean.Impl.ISA.X86.VerifyUnlockFindPrepared

/-!
  # The last zero-count shift after an actual match

  The +895 test sees one deletion. The input cursor and script end
  agree, and both length registers hold zero. The +968 link and
  empty move use the original resolved memmove slot.

  Checked claims:
  * The same scan reaches the import with zero count and an inline pointer.
  * The concrete response restores the return PC without changing bytes.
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

variable {i : Nat}

/-- The matching scan calls the resolved empty shift with the
actual end of the temporary result as both arguments. -/
structure FindLastMove (s stub back : State) : Prop where
  /-- The count branch and caller reach the real PLT. -/
  path : CheckedTrace permissions s stub
  /-- The concrete import and response use the helper's last link. -/
  shift : BuilderShift (findSP - 8) (coreAMD64FindAndDeleteBase + 968)
    (findSP + 84) (findSP + 84) stub back
  /-- The only memory changes are the old end and pushed link. -/
  frame : Scan.Framed s.mem back.mem (findSP - 8) 16
  /-- The thread base is still the caller's base. -/
  thread : back.fsBase = 0x6000
  /-- The restored registers still name the input end and count. -/
  registers : back.regs 3 = back.regs 15 ∧ back.regs 5 = 0 ∧ back.regs 13 = 1

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On the exhausted matching path the final shift receives a
zero suffix and returns through the actual loader response. -/
theorem FindRead.lastMove
    (read : FindRead hash signature buffer r 25 0 bytes 1 false s)
    (size : hash.length = 20) (len : bytes.length = 4) :
    ∃ stub back, FindLastMove s stub back := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := read.inputs.source.findCode size
  obtain ⟨_, u, firstStep, site, fs, mem, regs⟩ :=
    resultBranch (f := s.flags) (fs := s.fsBase) code ex read.slots.removed (by decide)
  have pc : s.pc = coreAMD64FindAndDeleteBase + 895 := read.pc
  rw [← pc] at firstStep
  change CheckedTrace permissions s u at firstStep
  have atTest : u.pc = coreAMD64FindAndDeleteBase + 904 := site
  have spill := read.locals.spill
  rw [len] at spill
  obtain ⟨_, stub, step, call, tls, saved, rsp, dst, src, count, bx, bp, gone, endPtr⟩ :=
    finalMove (r := u.regs) (fs := u.fsBase) (f := u.flags) code ex
      (regs ▸ read.slots.stack) (regs ▸ read.slots.remaining) (regs ▸ read.slots.signed)
      spill (readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide))
  rw [← atTest, ← mem] at step
  have path : CheckedTrace permissions s stub := firstStep.trans step
  have supply : Supply s.mem (issued s.mem) := ⟨rfl, read.inputs.source.memmove size⟩
  obtain ⟨back, shift⟩ := BuilderShift.ofResolved (link := coreAMD64FindAndDeleteBase + 968)
    (supply.path path).2 (path.direction.trans read.frame.2)
    call rsp (by decide) (readable (by decide)) (by rw [saved, Scan.read_eight])
    (by decide) src dst (readable (by decide)) (writable (by decide) (by decide)) count
  have held := shift.resumed.2.2.2
  have thread := shift.resumed.2.2.1.trans (tls.trans (fs.trans read.frame.1))
  refine ⟨stub, back, path, shift, ?_, thread, ?_, (held 5 (by decide)).trans bp, ?_⟩
  · rw [shift.mem, saved]
    intro a k gap
    erw [(gap.storeField 0 8 (by decide)).read_store,
      (gap.storeField 8 8 (by decide)).read_store]
  · rw [held 3 (by decide), held 15 (by decide), bx, endPtr, regs, read.slots.cursor,
      read.slots.stop]
    rfl
  rw [held 13 (by decide), gone, regs]
  exact read.slots.removed

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
