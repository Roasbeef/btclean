import BtcLean.Impl.ISA.X86.EvalProgram

/-!
  # Inputs for the first x86-64 numeric push

  The reader's private frame and link occupy the high 96 bytes of
  the 136 bytes used by the serializer. The two helper return links
  share one address and have different values.

  Checked claims:
  * The dispatch table and empty stack survive the reader.
  * Pushing either return address after the read preserves the linked
    helper images and the thread canary.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r regs : Nat → Word}
  {sp low base fs err canary a : Word} {n k : Nat} {f g : Flags}

/-- The reader and its link fit in the upper 96 bytes of the serializer's space. -/
theorem readerBase (top : sp = low + 136) : sp - 96 = low + 40 := by
  rw [top, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The read avoids the interpreter frame, execution data and optional error writes. -/
def SeparateData (r : Nat → Word) (sp err a : Word) (n : Nat) : Prop :=
  DisjointRead sp 1848 a n ∧ Eval.Outside err (r 9) a n

/-- A disjoint field keeps its original contents through the reader return. -/
theorem fieldAfterRead (frame : AfterRead r m heap sp err)
    (child : DisjointRead (sp - 96) 96 a k) (safe : SeparateData r sp err a k)
    (i j : Nat) (fits : i + j ≤ k) :
    readLE heap (a + BitVec.ofNat 64 i) j = readLE m (a + BitVec.ofNat 64 i) j :=
  (frame _ _ (child.field i j fits) (safe.1.field i j fits)).trans
    (pending_read m (safe.2.field i j fits))

/-- A disjoint table remains mapped across the first token read. -/
theorem mappedAfterRead {code : Array (BitVec 8)}
    (frame : AfterRead r m heap sp err)
    (child : DisjointRead (sp - 96) 96 a code.size)
    (safe : SeparateData r sp err a code.size)
    (mapped : Mapped a code m) : Mapped a code heap := by
  intro i hi
  have eq := fieldAfterRead frame child safe i 1 (by omega)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The inputs for a positive constant are specified over entry memory.
Each call supplies its own return link and arguments. -/
structure Positive (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (base sp low fs err canary : Word) (n : Nat) : Prop where
  /-- The interpreter and caller reserve their live bytes. -/
  reserved : LiveExit live base sp (r 7) err
  /-- The dispatch table is loaded with the interpreter. -/
  table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m
  /-- The selected displacement is readable. -/
  read : UserSpan p.readable
    (base + 1094 + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4
  /-- The table lies outside the initialization and reader writes. -/
  tableSafe : SeparateData r sp err (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size ∧
    DisjointRead (sp - 96) 96 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size
  /-- The serializer borrows space below the interpreter frame. -/
  depth : sp = low + 136
  /-- CALL can push the link directly below the interpreter frame. -/
  write : UserSpan p.writable (sp - 8) 8
  /-- The serializer has its code, allocation entry and frame. -/
  number : Number.Inputs p (serializerLive live low) (pushLink m low (base + 1094 + 1159))
    (arguments r low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary
  /-- The first call preserves the next helper's inputs. -/
  safe : Stable live (base + 1094) low (sp + 352#64) (r 7) fs (sp + 160#64)
  /-- The move helper uses the upper 104 bytes of the same region. -/
  move : StackMove.Inputs p live (pushLink m low (base + 1094 + 1174))
    (arguments r low (r 7) (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary
  /-- The input stack is unallocated. -/
  empty : Output.Header m (r 7) 0 0 0
  /-- Initializing the execution data preserves the stack header. -/
  separate : Eval.Outside err (r 9) (r 7) 24

private theorem codeAfter {code : Array (BitVec 8)} {bottom link : Word} {s t : State}
    (run : CheckedTrace p s t) (write : UserSpan p.writable (low + 128#64) 8)
    (ex : UserSpan p.executable a code.size)
    (old : Heap.Image live bottom k (pushLink s.mem low link) a code) :
    Heap.Image live bottom k (pushLink t.mem low link) a code := by
  refine ⟨old.span, old.apart, mapStore (preserve run ?_ ex) ex write⟩
  intro i hi
  exact (write.store (p.protectedCode _ (ex.2 i hi).2) s.mem link).symm.trans (old.mapped i hi)

/-- A disjoint read in the serializer's caller avoids the smaller reader frame. -/
theorem childGap (top : sp = low + 136) (apart : DisjointRead low 136 a k) :
    DisjointRead (sp - 96) 96 a k := by
  rw [readerBase top]
  exact apart.storeField 40 96 (by decide)

/-- The initial null stack header survives the reader call. -/
theorem stackAfterRead (frame : AfterRead r m heap sp err)
    (top : sp = low + 136) (gap : DisjointRead low 136 (r 7) 24)
    (away : DisjointRead (r 7) 24 sp 1856) (separate : Eval.Outside err (r 9) (r 7) 24)
    (empty : Output.Header m (r 7) 0 0 0) : Output.Header heap (r 7) 0 0 0 := by
  have parent : DisjointRead sp 1848 (r 7) 24 :=
    fun i hi => le_trans (by decide : 1848 ≤ 1856) (away.flip i hi)
  exact empty.after (fun i => fieldAfterRead frame (childGap top gap) ⟨parent, separate⟩ i 8)

/-- A checked prefix that leaves the thread canary intact preserves
the two helper interfaces when the caller pushes their distinct links.
The current register file supplies all unchanged arguments. -/
theorem helpersAfter {s t : State} {dst : Word}
    (run : CheckedTrace p s t) (depth : sp = low + 136)
    (slot : UserSpan p.writable (sp - 8) 8)
    (apart : DisjointRead low 136 (fs + 40) 8)
    (key : readLE t.mem (fs + 40) 8 = readLE s.mem (fs + 40) 8)
    (number : Number.Inputs p (serializerLive live low) (pushLink s.mem low (base + 1094 + 1159))
      (arguments r low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary)
    (move : StackMove.Inputs p live (pushLink s.mem low (base + 1094 + 1174))
      (arguments r low dst (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary) :
    Number.Inputs p (serializerLive live low) (pushLink t.mem low (base + 1094 + 1159))
      (arguments t.regs low (sp + 352#64) (BitVec.ofNat 64 n))
      (base + 1094 + -0x726) low fs canary ∧
    StackMove.Inputs p live (pushLink t.mem low (base + 1094 + 1174))
      (arguments t.regs low dst (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary := by
  have write := slot
  rw [depth, BitVec.sub_eq_add_neg, BitVec.add_assoc] at write
  change UserSpan p.writable (low + 128#64) 8 at write
  have eq (link : Word) :
      readLE (pushLink t.mem low link) (fs + 40) 8 =
        readLE (pushLink s.mem low link) (fs + 40) 8 := by
    rw [pushLink_read apart, pushLink_read apart, key]
  constructor
  · have a := number
    refine ⟨codeAfter run write a.exec a.code, codeAfter run write a.entry a.alloc,
      a.exec, a.entry, a.stack, a.aligned, a.frame, a.read, a.write, ?_,
      ⟨a.key.1, a.key.2.1, (eq _).trans a.key.2.2.1, a.key.2.2.2⟩, a.output⟩
    have link := a.link
    simp only [arguments, pushLink, Scan.read_eight] at link ⊢
    exact link
  · have b := move
    refine ⟨codeAfter run write b.exec b.code, codeAfter run write b.entry b.alloc,
      b.exec, b.entry, b.stack, b.aligned, b.frame, b.read, b.write, ?_,
      ⟨b.key.1, b.key.2.1, (eq _).trans b.key.2.2.1, b.key.2.2.2⟩, b.output, b.source⟩
    have link := b.link
    simp only [arguments, pushLink, Scan.read_eight] at link ⊢
    exact link

/-- The linked read preserves the table and all inputs needed by both
helpers, including the code, canary and original stack object. -/
theorem Positive.afterRead (h : Positive p live m r base sp low fs err canary n)
    (run : CheckedTrace p ⟨base, r, f, m, fs⟩ ⟨base + 533, regs, g, heap, fs⟩)
    (frame : AfterRead r m heap sp err)
    (key : Eval.Outside err (r 9) (fs + 40) 8) (safe : DisjointRead sp 1848 (fs + 40) 8) :
    Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch heap ∧
    Number.Inputs p (serializerLive live low) (pushLink heap low (base + 1094 + 1159))
      (arguments regs low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary ∧
    StackMove.Inputs p live (pushLink heap low (base + 1094 + 1174))
      (arguments regs low (r 7) (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary ∧
    Output.Header heap (r 7) 0 0 0 := by
  have apart := h.safe.key.2.1
  have eq : readLE heap (fs + 40) 8 = readLE m (fs + 40) 8 := by
    rw [frame _ _ (childGap h.depth apart) safe, pending_read m key]
  obtain ⟨number, move⟩ := helpersAfter run h.depth h.write apart eq h.number h.move
  exact ⟨mappedAfterRead frame h.tableSafe.2 h.tableSafe.1 h.table, number, move,
    stackAfterRead frame h.depth h.safe.empty.2.1 h.reserved.away h.separate h.empty⟩

end BtcLean.Impl.ISA.X86.Eval.Numeric
