import BtcLean.Impl.ISA.RV64.EvalPayloadFirst
import BtcLean.Impl.ISA.RV64.EvalCopyReady

/-!
  # RV64 stack copy inputs after allocating the reader's buffer

  The stack copy helper reuses the reader frame. Its code and
  operator new remain executable. Its two constants, stack header
  and guard are separate from all interpreter and reader stores.

  Checked claims:
  * The first payload leaves the caller's empty main stack intact.
  * The real arguments, linked images and pre-call memory establish
    the stack helper inputs at the new memory.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {base sp guard canary a ptr : Word} {n : Nat} {r regs : Nat → Word}
  {response : State → Option State}

private theorem field (frame : AfterRead r m heap sp) (kept : Kept live sp heap out)
    (span : Span live a n) (low : DisjointRead (sp + -112) 112 a n)
    (safe : Numeric.SeparateData r sp a n) (i j : Nat) (fits : i + j ≤ n) :
    readLE out (a + word i) j = readLE m (a + word i) j :=
  (kept.external (span.field i j fits) (low.field i j fits) (safe.1.field i j fits)).trans
    (Numeric.fieldAfterRead frame low safe i j fits)

private theorem table {code : Array (BitVec 8)}
    (frame : AfterRead r m heap sp) (kept : Kept live sp heap out)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size)
    (safe : Numeric.SeparateData r sp a code.size) (mapped : Text.Mapped a code m) :
    Text.Mapped a code out := by
  intro i hi
  have same := field frame kept span low safe i 1 (by omega)
  rw [readByte, readByte] at same
  exact (show out (a + word i) = m (a + word i) by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same).trans
    (mapped i hi)

/-- The initially unallocated stack remains unallocated after the
reader has installed its own buffer. -/
theorem stackEmpty (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (frame : AfterRead r m heap sp) (kept : Kept live sp heap out) :
    Output.Header out (r 10) 0 0 0 :=
  env.empty.after fun i => field frame kept env.copy.stackVec.1 env.copy.stackVec.2.2.2.2
    ⟨env.reserved.away.flip, env.separate⟩ i 8

/-- At the actual stack copy entry the source points at the reader
output, both constants retain their bytes and all permissions hold. -/
theorem setup (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (maximum : Span live (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size)
    (run : Allocated p live response base sp ptr n ⟨base, r, m⟩ ⟨base + -0x4b752, regs, out⟩)
    (frame : AfterRead r m heap sp) (exit : ExitFrame p saved heap base sp guard canary r)
    (kept : Kept live sp heap out)
    (top : regs 2 = sp) (link : regs 1 = base + 1376) (dst : regs 10 = r 10)
    (point : regs 11 = 0) (src : regs 12 = sp + 312) :
    StackCopy.Inputs p live out regs (base + -0x4b752) (sp + -112) guard canary := by
  have b := env.copy
  obtain ⟨_, addr, cellSafe, _, _, value, guardSafe, _⟩ := exit.check
  unfold Allocated at run
  have factor : Span live (base + -0x4b752 + 0x2f6bca#64) coreRV64InverseThree.size := by
    rw [BitVec.add_assoc]
    exact env.factor
  refine ⟨⟨b.code.span, b.code.apart, run.mapped b.code.mapped b.exec b.code.span⟩,
    ⟨b.alloc.span, b.alloc.apart, run.mapped b.alloc.mapped b.entry b.alloc.span⟩,
    b.exec, b.entry, top.trans b.stack, b.aligned, ?_, b.frame, b.read, b.write,
    ⟨b.cell.1, ?_, b.cell.2.2⟩,
    ⟨table frame kept factor b.inv.2.2 env.inv b.inv.1, b.inv.2⟩,
    ⟨table frame kept maximum b.maximum.2.2 env.maximum b.maximum.1, b.maximum.2⟩,
    ?_, point, ?_, ?_⟩
  · rw [link]
    exact b.link
  · have low := b.cell.2.2
    rw [BitVec.add_assoc] at low ⊢
    exact (kept.external env.cell low cellSafe).trans addr
  · rw [dst]
    exact b.stackVec
  · rw [src, dst]
    exact b.source
  · rw [dst]
    exact ⟨b.key.1, b.key.2.1, (kept.external b.key.1 b.key.2.2.2.1 guardSafe).trans value,
      b.key.2.2.2⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
