import BtcLean.Impl.ISA.X86.EvalHashRead

/-!
  # The checked x86-64 OP_HASH160 dispatch after OP_DUP

  Entry 90 of the mapped switch determines the signed jump target.
  The counter at +100 and opcode position at +108 are distinct
  from the byte cursor at +184.

  Checked claims:
  * After the second width-one read, the operation charge and
    linked dispatch reach offset 2564 with the frame intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Copy (NopWrites)

set_option maxRecDepth 65536

variable {p : Permissions} {m out : Memory} {r : Nat → Word}
  {base sp fs err ret data stop : Word} {s t u : State} {tail : List UInt8}

/-- Consecutive loop writes confined to the same slots preserve
every read disjoint from those slots. -/
theorem Copy.NopWrites.trans {heap : Memory}
    (first : NopWrites sp m heap) (second : NopWrites sp heap out) :
    NopWrites sp m out :=
  fun a n g h k => (second a n g h k).trans (first a n g h k)

/-- An external byte survives the position, reader and counter writes. -/
theorem Copy.NopWrites.byte {a : Word} {n i : Nat}
    (keep : NopWrites sp m out) (child : DisjointRead (sp - 96) 96 a n)
    (apart : DisjointRead sp 1848 a n) (lt : i < n) :
    out (a + word i) = m (a + word i) := by
  have h := keep.externalRead (child.field i 1 (by omega)) (apart.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at h
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) h

namespace Hash

/-- The linked handler starts with the next byte cursor, one more
position increment and two operations charged to the script. -/
def Entered (p : Permissions) (base sp fs err ret cursor stop : Word)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 2564 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
    ExitFrame p t.mem base sp fs ret err r ∧ Dup.LoopData r t.mem sp ∧
    readLE t.mem (sp + 184#64) 8 = cursor ∧ readLE t.mem (sp + 144#64) 8 = stop ∧
    readLE t.mem (sp + 160#64) 8 = r 7 ∧
    (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = 2 ∧
    readLE t.mem (sp + 108#64) 4 = readLE (increment m sp) (sp + 108#64) 4 ∧
    readLE t.mem (sp + 180#64) 4 = 169 ∧ t.regs 6 = 169 ∧
    Output.Header t.mem (sp + 288#64) 0 0 0 ∧ NopWrites sp m t.mem

/-- After OP_DUP, a checked OP_HASH160 read reaches the linked table
target with the next cursor and only the loop writes. -/
theorem enter (done : Dup.Done p base sp fs err ret data stop r s)
    (run : CheckedTrace p s t) (decoded : ReadOne base sp fs (r 6) data 169 (increment s.mem sp) t)
    (key : DisjointRead (sp - 96) 96 (fs + 40) 8)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch s.mem)
    (below : DisjointRead (sp - 96) 96 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (safe : DisjointRead sp 1848 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 360#64) 4) :
    CheckedArrives p t (Entered p base sp fs err ret (data + 1) stop r s.mem) := by
  obtain ⟨_, _, _, exit, fields, _, last, main, depth, prior, _⟩ := done
  obtain ⟨pc, tls, ⟨top, bp, script⟩, keep, cursor, op, success, empty⟩ := decoded
  have first := (NopWrites.position sp s.mem).trans (NopWrites.reader keep)
  have frame := first.exit exit key (preserve run exit.image exit.exec)
  have lookup : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch t.mem :=
    fun i hi => (first.byte below safe hi).trans (table i hi)
  have count : (readLE t.mem (sp + 100#64) 4).truncate 32 = 1 := by
    rw [keep _ _ ⟨(belowReader sp).field 100 4 (by decide),
      DisjointRead.atOffsets _ (by decide), DisjointRead.atOffsets _ (by decide)⟩]
    simp (disch := decide) only [increment, DisjointRead.read_field, prior]
  have start : (⟨base + 533, t.regs, t.flags, t.mem, fs⟩ : State) = t := by rw [← pc, ← tls]
  have jump := Dup.routeBy (i := 90) (off := 2564) (n := 1) (f := t.flags)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    frame top bp success
    (by rw [first.slotRead _ _ (by decide) (by decide)]; exact fields.2.2.2)
    (by rw [first.slotRead _ _ (by decide) (by decide)]; exact fields.2.2.1)
    op empty count (by decide) lookup safe read
  rw [start] at jump
  obtain ⟨ok, u, step, atHash, thread, changed, charged, rsp, fp, obj, reg⟩ := jump
  have writes : NopWrites sp s.mem u.mem := by
    rw [changed]
    exact first.trans (NopWrites.count sp t.mem)
  have same := writes.slotRead
  refine ⟨ok, u, step, atHash, thread, ⟨rsp, fp, obj.trans script⟩,
    writes.exit exit key (preserve (run.trans step) exit.image exit.exec), ?_, ?_,
    (same _ _ (by decide) (by decide)).trans last,
    (same _ _ (by decide) (by decide)).trans main, ?_, charged, ?_, ?_, reg, ?_, writes⟩
  · simp (disch := decide) only [Dup.LoopData, References, same]
    exact fields
  · simp (disch := decide) only [changed, charge, DisjointRead.read_field, cursor]
  · rw [same _ _ (by decide) (by decide), depth]
  · rw [changed, charge, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact keep _ _ ⟨(belowReader sp).field 108 4 (by decide),
      DisjointRead.atOffsets _ (by decide), DisjointRead.atOffsets _ (by decide)⟩
  · simp (disch := decide) only [changed, charge, DisjointRead.read_field, op]
    rfl
  · simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] at empty ⊢
    simp (disch := decide) only [changed, charge, DisjointRead.read_field]
    exact empty

end Hash

end BtcLean.Impl.ISA.X86.Eval
