import BtcLean.Impl.ISA.X86.EvalDupTransfer

/-!
  # Calling the x86-64 growth helper for OP_DUP

  Both copies reach the same temporary vector end update. The
  linked stack test then selects growth because the previous item
  fills the available storage.

  Checked claims:
  * The end update publishes exactly the requested bytes.
  * The checked helper call passes the stack, its old end and
    the temporary vector, with its actual return address.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr old stack buf script : Word} {n : Nat}

/-- The temporary's end advances to its limit before calling the
growth helper. The call pushes the return link at offset 6875. -/
theorem growCall {s : State} (mapped : Mapped base handler s.mem)
    (ready : Ready base sp fs script ptr old n s)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (write : UserSpan p.writable (sp - 8) 8)
    (arg : readLE s.mem (sp + 160#64) 8 = stack)
    (target : (base + -429472).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p s (fun t =>
      t.pc = base + -429472 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = script ∧
      t.regs 7 = stack ∧ t.regs 6 = old + 24 ∧ t.regs 2 = sp + 736 ∧
      t.mem = storeLE 8 (storeLE 8 s.mem (sp + 744#64) (ptr + word n))
        (sp - 8) (base + 219)) := by
  obtain ⟨pc, rs, flags, heap, seg⟩ := s
  obtain ⟨site, tls, top, bp, obj, reg, len, endPtr, limit⟩ := ready
  dsimp only at site tls top bp obj reg len endPtr limit mapped arg ⊢
  subst pc seg
  x86_block mapped
  simp only [bp, reg, len, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have endWrite := Spend.xSlot (off := 744#64) (n := 8) dest (by decide)
  refine ⟨endWrite, ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex endWrite
  x86_block a
  rw [endPtr, limit, ite_eq_right (by simp)]
  x86_block a
  simp (disch := decide) only [top, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, DisjointRead.read_field, arg]
  exact ⟨Spend.xSlot access (by decide), write, target, _, .refl,
    rfl, rfl, rfl, bp, obj, rfl, limit, rfl, rfl⟩

/-- The exact end store turns the blank vector into a full vector,
preserving the start and the limit. -/
theorem published (head : Output.Header m (sp + 736#64) ptr ptr (ptr + word n)) :
    Output.Header (storeLE 8 m (sp + 744#64) (ptr + word n))
      (sp + 736#64) ptr (ptr + word n) (ptr + word n) := by
  simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] at head ⊢
  simp (disch := decide) only [DisjointRead.read_field, head.1, head.2.2, Scan.read_eight,
    and_self]

end BtcLean.Impl.ISA.X86.Eval.Dup
