import BtcLean.Impl.ISA.X86.VerifyZeroKeyPopRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockPopDepth

/-!
  # The empty-key stack after the Boolean pop

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The same invocation passes the depth check after deleting the one-byte result.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The resumed matching branch uses the returned stack address and
both null alternate bounds. The checked depth test reaches the
position increment with the caller's live state intact. -/
theorem releasedZeroKeyDepth
    (h : BooleanRelease signature [] array (signatureSlot signature) 0 t back)
    (handler : ZeroKeyEqualAt hash array items next entry v)
    (reads : ComparedReads v.mem back.mem)
    (stack : ItemStack permissions live back.mem sp array 4 (zeroKeyItems signature))
    (size : hash.length = 20) :
    ∃ checked, CheckedTrace permissions back checked ∧
      checked.pc = coreAMD64EvalScriptBase + 723 ∧ checked.mem = back.mem ∧
      checked.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) checked.regs := by
  obtain ⟨_, image, _, _⟩ := handler.loaded size reads
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped image 12710 37
  have run := region_span ex (by decide +kernel : 12710 + 37 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Equal.match_eq] at code run
  have alt : readLE back.mem (sp + 320#64) 8 = 0 ∧ readLE back.mem (sp + 328#64) 8 = 0 := by
    rw [reads.2 _ _ (by decide), reads.2 _ _ (by decide), handler.mem, Eval.charge]
    have a : DisjointRead (sp + 100#64) 4 (sp + 320#64) 8 :=
      separate (by decide) (by decide) (by decide)
    have b : DisjointRead (sp + 100#64) 4 (sp + 328#64) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [a.read_store, b.read_store]
    exact handler.read.frame.alt
  have resume := Eval.Equal.popResume (r := back.regs) (f := back.flags) (fs := back.fsBase)
    code rfl run h.regs.2.1 (readable (by decide)) alt
  rw [show coreAMD64EvalScriptBase + 12710#64 + 15 = back.pc from h.pc.symm] at resume
  obtain ⟨u, path, pc, tls, mem, top, bp, script, arg, last, first⟩ := resume.2
  have block := region_mapped (Eval.preserve path image ex) 0 2048
  have scope := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at block scope
  have depth := Eval.Equal.popLimit (r := u.regs) (fs := u.fsBase) (f := u.flags)
    (array := array) block scope (arg.trans h.stack) first last (readable (by decide))
    (by rw [mem]; exact stack.header)
  rw [← pc] at depth
  obtain ⟨done, test, site, memory, thread, spAt, bpAt, live⟩ := depth.2
  exact ⟨done, path.trans test, site, memory.trans mem, thread.trans (tls.trans h.tls),
    spAt.trans (top.trans h.regs.1), bpAt.trans (bp.trans h.regs.2.1),
    live.trans (script.trans h.regs.2.2)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
