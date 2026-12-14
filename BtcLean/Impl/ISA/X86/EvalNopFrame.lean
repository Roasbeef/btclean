import BtcLean.Impl.ISA.X86.EvalNopDispatch

/-!
  # Preserving the x86-64 interpreter frame across OP_NOP

  The back edge changes the position counter. The reader borrows
  the frame below RSP and writes its iterator and opcode. OP_NOP
  then increments the operation count.

  Checked claims:
  * These writes preserve the caller registers, live data, script
    loop references and both vector headers for the nil item.
  * The current interpreter and reader images remain mapped.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

/-- These are the possible writes on a counted iteration between
successive visits to the opcode position increment. -/
def NopWrites (sp : Word) (m out : Memory) : Prop :=
  ∀ a n, (slots sp).Clear 96 a n → DisjointRead (sp + 100#64) 4 a n →
    DisjointRead (sp + 108#64) 4 a n → readLE out a n = readLE m a n

/-- The position store changes only the position counter. -/
theorem NopWrites.position (sp : Word) (m : Memory) : NopWrites sp m (increment m sp) :=
  fun _ _ _ _ safe => safe.read_store _ _

/-- The reader only touches its frame and the two output fields. -/
theorem NopWrites.reader (keep : (slots sp).Preserved 96 m out) : NopWrites sp m out :=
  fun _ _ safe _ _ => keep _ _ safe

/-- The operation charge changes only the operation count. -/
theorem NopWrites.count (sp : Word) (m : Memory) : NopWrites sp m (charge m sp) :=
  fun _ _ _ safe _ => safe.read_store _ _

private theorem externalRead (keep : NopWrites sp m out)
    (below : DisjointRead (sp - 96) 96 a n) (frame : DisjointRead sp 1848 a n) :
    readLE out a n = readLE m a n :=
  keep _ _ (clearSlots below frame) (frame.storeField 100 4 (by decide))
    (frame.storeField 108 4 (by decide))

private theorem slotRead (keep : NopWrites sp m out)
    (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
    (safe : off.toNat + j ≤ 100 ∨ (112 ≤ off.toNat ∧ off.toNat + j ≤ 180) ∨ 192 ≤ off.toNat) :
    readLE out (sp + off) j = readLE m (sp + off) j := by
  refine keep _ _ ⟨?_, ?_, ?_⟩ ?_ ?_
  · simpa [slots] using (belowReader sp).field off.toNat j fits
  all_goals
    apply DisjointRead.atOffsets
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The loop retains all of the interpreter's exit fields and the
original caller's stack and link. -/
theorem NopWrites.exit (keep : NopWrites sp m out)
    (frame : ExitFrame p m base sp fs ret err r)
    (key : DisjointRead (sp - 96) 96 (fs + 40) 8)
    (image : Mapped base coreAMD64EvalScript out) :
    ExitFrame p out base sp fs ret err r := by
  have same := slotRead keep
  refine ⟨image, frame.exec, frame.access, frame.write, frame.stack, ?_, frame.safe, frame.out,
    frame.apart, (same _ _ (by decide) (by decide)).trans frame.slot,
    (same _ _ (by decide) (by decide)).trans frame.one,
    (same _ _ (by decide) (by decide)).trans frame.empty,
    (same _ _ (by decide) (by decide)).trans frame.alt,
    (same _ _ (by decide) (by decide)).trans frame.last⟩
  apply frame.kept.after _ (externalRead keep key frame.safe) (same _ _ (by decide) (by decide))
  intro off lo hi
  exact same _ _ (by omega) (by omega)

/-- The represented loop data that remains fixed while the two
counters and the tokenizer cursor advance. -/
structure NopFrame (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret stop fresh : Word) (out : Memory) : Prop where
  /-- The interpreter can still return to its original caller. -/
  exit : ExitFrame p out base sp fs ret err r
  /-- The next call sees the same linked reader. -/
  reader : Mapped (base + 0xd3b0) coreAMD64GetOp out
  /-- The linked reader receives the same output locations. -/
  refs : References out sp
  /-- No conditional is open. -/
  depth : (readLE out (sp + 96#64) 4).truncate 32 = 0
  /-- The current branch is active. -/
  active : (readLE out (sp + 112#64) 4).truncate 32 = -1
  /-- The original script end is still in the frame. -/
  last : readLE out (sp + 144#64) 8 = stop
  /-- The caller's stack pointer is still in the frame. -/
  stack : readLE out (sp + 160#64) 8 = r 7
  /-- The caller selected the base script evaluator. -/
  version : (readLE out (sp + 168#64) 4).truncate 32 = 0
  /-- The reader can reuse the empty data vector. -/
  empty : Output.Header out (sp + 288#64) 0 0 0
  /-- The main stack has one element and capacity one. -/
  header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24)
  /-- OP_0 left a three-word empty vector in that element. -/
  item : Output.Header out fresh 0 0 0
  /-- Live reads outside the frames and main stack see only the
  initial execution data and optional status writes. -/
  prior : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
    readLE out a n = readLE (pending err (r 9) m) a n

/-- The position increment, linked reader and operation charge all
preserve the interpreter data and singleton stack. -/
theorem NopFrame.after (h : NopFrame p live r m base low sp fs err ret stop fresh s.mem)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (alloc : StackMove.Allocation live p fresh)
    (ex : UserSpan p.executable (base + 0xd3b0) coreAMD64GetOp.size)
    (path : CheckedTrace p s t) (writes : NopWrites sp s.mem t.mem) :
    NopFrame p live r m base low sp fs err ret stop fresh t.mem := by
  have same := slotRead writes
  have exit := writes.exit h.exit (Numeric.childGap env.depth env.key.2.2.2.1)
    (preserve path h.exit.image h.exit.exec)
  refine ⟨exit, preserve path h.reader ex, ?_, ?_, ?_,
    (same _ _ (by decide) (by decide)).trans h.last,
    (same _ _ (by decide) (by decide)).trans h.stack, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [References, same]
    exact h.refs
  · rw [same _ _ (by decide) (by decide), h.depth]
  · rw [same _ _ (by decide) (by decide), h.active]
  · rw [same _ _ (by decide) (by decide), h.version]
  · apply h.empty.after
    intro i hi
    rw [BitVec.add_assoc, same _ _ _ _]
    all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply h.header.after
    intro i hi
    exact externalRead writes ((Numeric.childGap env.depth env.output.2.2.2).field i 8 hi)
      (by simpa using (reserved.away.field 0 1848 (by decide) |>.flip).field i 8 hi)
  · have frame : Span live (sp - 96) 96 := by
      rw [Numeric.readerBase env.depth]
      have span := env.frame.field 24 96 (by decide)
      rw [BitVec.add_assoc] at span
      exact span
    apply h.item.after
    intro i hi
    exact externalRead writes ((alloc.apart frame).flip.field i 8 hi)
      (by simpa using (alloc.apart (reserved.frame.field 0 1848 (by decide))).flip.field i 8 hi)
  intro a n region outside
  exact (externalRead writes (Numeric.childGap env.depth region.2.1) outside).trans
    (h.prior _ _ region outside)

end BtcLean.Impl.ISA.X86.Eval.Copy
