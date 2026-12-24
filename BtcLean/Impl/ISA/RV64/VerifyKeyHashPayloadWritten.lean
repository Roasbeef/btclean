import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadCount
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadReturn

/-!
  # From the RV64 size update to the builder return

  The proof uses the same loop and return instructions for either
  choice of storage. Only the separation of the destination varies.

  Checked claims:
  * Every permitted nonempty copy returns with the original frame.
  * The memory after return records a count write and a complete copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable {dst : Word}

variable [room : StackRoom (BitVec 64)]

/-- The complete checked suffix from the resumed size update through
the copy loop, guard check and return. -/
structure PayloadWritten (r : Nat → Word) (ptr dst : Word) (count n : Nat)
    (s t : State) : Prop where
  /-- The instruction trace is finite and ends in the actual return. -/
  path : Returns permissions s (· = t)
  /-- The caller receives its script object and all saved registers. -/
  back : t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = pushObject
  /-- The only writes are the size field and all n bytes at the cursor. -/
  copied : Core.Copy.Prefix (payloadCount s.mem (count + n)) t.mem ptr dst n n

omit room in
/-- The count word lies inside the object. -/
theorem countFrame (m : Memory) (count : Nat) :
    Framed m (payloadCount m count) pushObject 32 := by
  unfold payloadCount
  apply Framed.write (by decide)
  exact fun _ _ _ => rfl

omit room in
/-- The builder's saved words survive the byte copy when the destination
lies outside the builder frame. -/
theorem BuilderSaved.afterCopy (h : BuilderSaved r m) (frame : Framed m heap dst n)
    (apart : DisjointRead dst n builderFrame 128) : BuilderSaved r heap := by
  have same (off : Word) (fit : off.toNat + 8 ≤ 128) :
      readLE heap (builderFrame + off) 8 = readLE m (builderFrame + off) 8 := by
    simpa using frame _ _ (apart.field off.toNat 8 fit)
  simpa (disch := decide) only [BuilderSaved, same] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both storage paths execute the count update, transfer the entire
nonempty payload and return to the helper with its original frame. -/
theorem PayloadReady.write {ctx : LoopFrame}
    (h : PayloadReady b.regs ptr dst n s t)
    (built : AtBuilder script signature key ptr address array u b ctx)
    (image : ScriptImage script t.mem) (size : script.length ≤ 10000)
    (saved : BuilderSaved b.regs t.mem) (guard : readLE t.mem 0x6028 8 = 0xc0ffee)
    (old : readLE t.mem (pushObject + 28) 4 = word width) (few : width ≤ 32)
    (read : Span permissions.readable ptr n) (write : Span permissions.writable dst n)
    (gap : DisjointRead dst n ptr n) (stack : DisjointRead dst n builderFrame 128)
    (cell : DisjointRead dst n 0x6028 8) (pos : 0 < n) (bound : n ≤ 520) :
    ∃ z, PayloadWritten b.regs ptr dst width n t z := by
  have code := image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  have ex := executable .buildSignature (by decide +kernel)
  obtain ⟨v, update, pc, regs, src, dstAt, stop, mem⟩ :=
    countPayload code ex h.regs h.cursor old few pos bound
  rw [← h.pc] at update
  have frame : Framed t.mem v.mem pushObject 32 := mem.symm ▸ countFrame _ _
  obtain ⟨w, loop, site, kept, copied⟩ :=
    copyPayload (update.mapped code ex.2) ex regs src dstAt stop read write gap pos bound
  rw [← pc] at loop
  have run : CheckedTrace permissions t w := update.trans loop
  have ok := ((saved.object frame).afterCopy copied.1 stack)
  have canary := (copied.1 _ _ cell).trans ((frame _ _ (away (by decide))).trans guard)
  have even : b.regs 1 &&& ~~~1 = b.regs 1 := by rw [built.call.2]; decide
  have finish := returnPayload (run.mapped code ex.2) ex kept ok built.liveRegs.1 even canary
  rw [← site] at finish
  obtain ⟨pre, z, steps, ret, last, link, abi, obj, heap⟩ := Returns.prepend run finish
  exact ⟨z, ⟨pre, z, steps, ret, last, rfl⟩, ⟨link, abi, obj⟩,
    by rw [heap, ← mem]; exact copied⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
