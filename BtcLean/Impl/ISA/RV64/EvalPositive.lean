import BtcLean.Impl.ISA.RV64.EvalProgram
import BtcLean.Impl.ISA.RV64.EvalReadReturn

/-!
  # RV64 numeric handler inputs across a token read

  The helper calls use code, constant data and a stack header that
  exist at interpreter entry. The token read leaves these bytes alone.
  A caller need only describe the original memory.

  Checked claims:
  * The jump table, two size constants and empty stack header survive
    the interpreter prologue and reader call.
  * Both helpers retain their loaded code and guard inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap saved : Memory} {r regs : Nat → Word}
  {sp low base guard canary a : Word} {n k : Nat}

/-- The serializer frame contains the reader frame as its upper 112 bytes. -/
theorem readerBase (top : sp = low + 144) : sp + -112 = low + 32 := by
  rw [top, BitVec.add_assoc]
  rfl

/-- Constant data outside the two frames and output objects is unchanged. -/
def SeparateData (r : Nat → Word) (sp a : Word) (n : Nat) : Prop :=
  DisjointRead sp 1744 a n ∧ Eval.Outside r a n

/-- Each disjoint field retains its original value across the first token read. -/
theorem fieldAfterRead (frame : AfterRead r m heap sp)
    (child : DisjointRead (sp + -112) 112 a k) (safe : SeparateData r sp a k)
    (i j : Nat) (fits : i + j ≤ k) :
    readLE heap (a + BitVec.ofNat 64 i) j = readLE m (a + BitVec.ofNat 64 i) j :=
  (frame _ _ (child.field i j fits) (safe.1.field i j fits)).trans
    (pending_read m (safe.2.field i j fits))

/-- A disjoint constant table keeps its original bytes across the first token read. -/
theorem mappedAfterRead {code : Array (BitVec 8)}
    (frame : AfterRead r m heap sp)
    (child : DisjointRead (sp + -112) 112 a code.size)
    (safe : SeparateData r sp a code.size)
    (mapped : Text.Mapped a code m) : Text.Mapped a code heap := by
  intro i hi
  have eq := fieldAfterRead frame child safe i 1 (by omega)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The linked code and data needed for a first numeric push, specified
at interpreter entry. Helper register constraints concern only their
stack pointer, return link and vector arguments. -/
structure Positive (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (base sp low guard canary : Word) (n : Nat) : Prop where
  /-- The caller and interpreter reserve their live bytes. -/
  reserved : LiveExit live base sp (r 10) (r 16)
  /-- The dispatch table is pinned at the same load bias. -/
  table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m
  /-- The selected relative offset can be read. -/
  read : DataAccess p.readable
    (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * (n + 1))) 4
  /-- Neither function writes into the table. -/
  tableSafe : SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size ∧
    DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- The serializer and allocator are loaded with space below the interpreter. -/
  number : Number.Inputs p (serializerLive live low) m
    (arguments (put r 2 sp) (base + 1318 + 114) (sp + 360) (BitVec.ofNat 64 n))
    (base + 1318 + -0x732) low guard canary
  /-- The first call preserves the second helper's inputs. -/
  safe : Stable live (base + 1318) low (sp + 360) (r 10) guard
  /-- The insertion helper uses the same stack region as the token reader. -/
  move : StackMove.Inputs p live m
    (arguments (put r 2 sp) (base + 1318 + 122) (r 10) (sp + 360))
    (base + 1318 + -0x1a28) (low + 32) guard canary
  /-- The first stack element has yet to be allocated. -/
  empty : Output.Header m (r 10) 0 0 0
  /-- Initializing the execution data leaves the stack alone. -/
  separate : Eval.Outside r (r 10) 24
  /-- The inverse of three is separate from initialization writes. -/
  inv : SeparateData r sp (base + 1318 + -0x1a28 + 0x2ac97a#64) coreRV64InverseThree.size
  /-- The maximum element count is separate from initialization writes. -/
  maximum : SeparateData r sp (base + 1318 + -0x1a28 + 0x2af80a#64) coreRV64VectorMax.size

private theorem codeAfter {entry : Word} {code : Array (BitVec 8)} {bottom : Word}
    (run : CheckedTrace p ⟨base, r, m⟩ ⟨entry, regs, heap⟩)
    (ex : TextAccess p a code.size) (old : Heap.Image live bottom k m a code) :
    Heap.Image live bottom k heap a code :=
  ⟨old.span, old.apart, run.mapped old.mapped ex.2⟩

/-- The helper inputs follow from the original memory and arguments
at any reached dispatch point with the reader effects intact. -/
theorem Positive.afterReadAt {entry : Word} (h : Positive p live m r base sp low guard canary n)
    (run : CheckedTrace p ⟨base, r, m⟩ ⟨entry, regs, heap⟩)
    (frame : AfterRead r m heap sp) (exit : ExitFrame p saved heap base sp guard canary r)
    (top : regs 2 = sp) (stack : regs 9 = r 10) :
    Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch heap ∧
    Number.Inputs p (serializerLive live low) heap
      (arguments regs (base + 1318 + 114) (regs 2 + 360) (BitVec.ofNat 64 n))
      (base + 1318 + -0x732) low guard canary ∧
    StackMove.Inputs p live heap
      (arguments regs (base + 1318 + 122) (regs 9) (regs 2 + 360))
      (base + 1318 + -0x1a28) (low + 32) guard canary ∧
    Output.Header heap (regs 9) 0 0 0 := by
  have loc := readerBase (sp := sp) (low := low) h.number.stack
  obtain ⟨_, ptr, _, _, _, value, _⟩ := exit.check
  rw [top, stack]
  refine ⟨mappedAfterRead frame h.tableSafe.2 h.tableSafe.1 h.table, ?_, ?_, ?_⟩
  · have a := h.number
    refine ⟨codeAfter run a.exec a.code, codeAfter run a.entry a.alloc, a.exec, a.entry,
      top.trans a.stack, a.aligned, a.link, a.frame, a.read, a.write,
      ⟨a.cell.1, ?_, a.cell.2.2⟩,
      ⟨a.key.1, a.key.2.1, value, a.key.2.2.2⟩, a.output⟩
    simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    exact ptr
  · have b := h.move
    refine ⟨codeAfter run b.exec b.code, codeAfter run b.entry b.alloc, b.exec, b.entry,
      top.trans b.stack, b.aligned, b.link, b.frame, b.read, b.write,
      ⟨b.cell.1, ?_, b.cell.2.2⟩,
      ⟨mappedAfterRead frame (by rw [loc]; exact b.inv.2.2) h.inv b.inv.1, b.inv.2⟩,
      ⟨mappedAfterRead frame (by rw [loc]; exact b.maximum.2.2) h.maximum b.maximum.1,
        b.maximum.2⟩,
      b.stackVec, b.source, ⟨b.key.1, b.key.2.1, value, b.key.2.2.2⟩⟩
    simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    exact ptr
  · have child : DisjointRead (low + 32) 112 (r 10) 24 := h.move.stackVec.2.2.2.2.1
    rw [← loc] at child
    exact h.empty.after (fun i => fieldAfterRead frame child ⟨h.reserved.away.flip, h.separate⟩ i 8)

/-- The helper inputs follow from the original memory and arguments
once the interpreter and reader have reached the opcode test. -/
theorem Positive.afterRead (h : Positive p live m r base sp low guard canary n)
    (run : CheckedTrace p ⟨base, r, m⟩ ⟨base + 400, regs, heap⟩)
    (frame : AfterRead r m heap sp) (exit : ExitFrame p saved heap base sp guard canary r)
    (top : regs 2 = sp) (stack : regs 9 = r 10) :
    Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch heap ∧
    Number.Inputs p (serializerLive live low) heap
      (arguments regs (base + 1318 + 114) (regs 2 + 360) (BitVec.ofNat 64 n))
      (base + 1318 + -0x732) low guard canary ∧
    StackMove.Inputs p live heap
      (arguments regs (base + 1318 + 122) (regs 9) (regs 2 + 360))
      (base + 1318 + -0x1a28) (low + 32) guard canary ∧
    Output.Header heap (regs 9) 0 0 0 :=
  h.afterReadAt run frame exit top stack

end BtcLean.Impl.ISA.RV64.Eval.Numeric
