import BtcLean.Impl.ISA.X86.EvalNopDispatch

/-!
  # Writes and required reads of one x86-64 OP_NOP iteration

  The back edge changes the position counter. The reader borrows
  the frame below RSP and writes its iterator and opcode. OP_NOP
  then increments the operation count.

  Checked claims:
  * The saved caller fields, interpreter exit data and disjoint
    external reads survive each of these writes.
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

/-- The position, reader and operation writes preserve disjoint reads. -/
theorem NopWrites.externalRead (keep : NopWrites sp m out)
    (below : DisjointRead (sp - 96) 96 a n) (frame : DisjointRead sp 1848 a n) :
    readLE out a n = readLE m a n :=
  keep _ _ (clearSlots below frame) (frame.storeField 100 4 (by decide))
    (frame.storeField 108 4 (by decide))

/-- Unaffected interpreter fields retain their original values. -/
theorem NopWrites.slotRead (keep : NopWrites sp m out)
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
  have same := keep.slotRead
  refine ⟨image, frame.exec, frame.access, frame.write, frame.stack, ?_, frame.safe, frame.out,
    frame.apart, (same _ _ (by decide) (by decide)).trans frame.slot,
    (same _ _ (by decide) (by decide)).trans frame.one,
    (same _ _ (by decide) (by decide)).trans frame.empty,
    (same _ _ (by decide) (by decide)).trans frame.alt,
    (same _ _ (by decide) (by decide)).trans frame.last⟩
  apply frame.kept.after _ (keep.externalRead key frame.safe) (same _ _ (by decide) (by decide))
  intro off lo hi
  exact same _ _ (by omega) (by omega)

/-- The loop needs only its readable main header, two separation
facts and an item preserved by the known footprint of one OP_NOP. -/
structure LoopAccess (p : Permissions) (item : Memory → Prop)
    (low sp stack fs : Word) : Prop where
  /-- The helper region ends at the interpreter frame. -/
  depth : sp = low + 136
  /-- The helper region misses the thread guard. -/
  key : DisjointRead low 136 (fs + 40) 8
  /-- The helper region misses the main header. -/
  output : DisjointRead low 136 stack 24
  /-- Each depth check can read the main header. -/
  read : UserSpan p.readable stack 24
  /-- The singleton item survives every write in one counted iteration. -/
  stable : ∀ {m out}, NopWrites sp m out → item m → item out

end BtcLean.Impl.ISA.X86.Eval.Copy
