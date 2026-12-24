import BtcLean.Impl.ISA.Core.ObjectMove
import BtcLean.Impl.ISA.X86.CheckSigCheckerVerdict
import BtcLean.Impl.ISA.X86.WitnessHashJoin

/-!
  # The stack of the digest call in an x86-64 signature check

  SignatureHash runs below the frame of the checker. Its stack block, its
  result buffer and its operands lie in or outside the shared stack.

  Checked claims:
  * The digest function may use its stack block and all of its services.
  * The caller's objects keep their bytes until the call.
  * After the return only the block and the result have changed.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.StackBlock (Away)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Eval.WitnessHash (Env Foreign below zone)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp a data script : Word} {mine rest : List (Word × Nat)} {k n cap : Nat}
  {q : Nat → Word} {u v : State} {hash code : List UInt8}

/-- The stack pointer in the body of SignatureHash, from that of the
checker. -/
def hashBody (sp : Word) : Word := sp - 816#64

/-- Offsets from the two stack pointers differ by a constant. -/
theorem hash_add (sp o : Word) : hashBody sp + o = sp + (o - 816#64) := by
  rw [hashBody, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-816#64)]

/-- The frame of SignatureHash with its link and stack arguments. -/
theorem hashFrame (frame : StackFrame S 61440 224 sp) : StackFrame S 60624 816 (hashBody sp) :=
  frame.callee (BitVec.sub_add_cancel sp 816#64).symm (by decide) (by decide) (by decide)

/-- Its stack block lies on the shared stack. -/
theorem hashBlock (frame : StackFrame S 61440 224 sp) :
    Part (hashBody sp + zone.1, zone.2) S :=
  (hashFrame frame).slot _ _ (by decide)

/-- A readable range that is apart from the block is a caller range. -/
theorem foreign_of (read : UserSpan p.readable a n)
    (gap : Apart (hashBody sp + zone.1, zone.2) (a, n)) : Foreign p (hashBody sp) a n :=
  ⟨read, gap.reads⟩

/-- Everything outside the shared stack is outside the block. -/
theorem foreign_outer (frame : StackFrame S 61440 224 sp) (read : UserSpan p.readable a n)
    (away : Apart S (a, n)) : Foreign p (hashBody sp) a n :=
  foreign_of read (away.mono (hashBlock frame))

private theorem low_add (o : Word) : zone.1 - 816#64 + (o + 4920#64) = o := by
  have low : zone.1 - 816#64 = -4920#64 := by decide
  rw [low, BitVec.add_comm o, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]

/-- The slots of the checker are outside the block. -/
theorem foreign_slot (ses : Session p H lib S base fs) (o : Word)
    (part : Part (sp + o, n) S) (small : n < 2 ^ 47)
    (above : (4896 : Nat) ≤ (o + 4920#64).toNat ∧ (o + 4920#64).toNat + n ≤ 2 ^ 64) :
    Foreign p (hashBody sp) (sp + o) n := by
  refine foreign_of (span_part ses.read part small) ?_
  have := Apart.behind (a := hashBody sp + zone.1) (n := n) (k := 4896) (o + 4920#64) above.1
    above.2
  rw [hash_add, BitVec.add_assoc, low_add] at this
  rw [hash_add]
  exact this.symm

/-- The digest function may use its stack block and its services. -/
theorem hashEnv (ses : Session p H lib S base fs) (frame : StackFrame S 61440 224 sp)
    (linked : Linked p m) : Env p (hashBody sp) m := by
  have block : Part (hashBody sp + below.1, 4896) S := hashBlock frame
  have read := span_part (r := (hashBody sp + below.1, 4896)) ses.read block (by norm_num)
  have write := span_part (r := (hashBody sp + below.1, 4896)) ses.write block (by norm_num)
  refine ⟨linked .sigHash, fun s => ?_, (hashFrame frame).aligned, read, write⟩
  cases s
  · exact linked .shaConstruct
  · exact linked .shaWrite
  · exact linked .shaFinalize
  · exact linked .shaReset
  · exact linked .count
  · exact linked .output

/-- A byte that the caller owns and any user code can read. -/
def Held (p : Permissions) (H : Heap (Data p)) (base : Memory) (x : Word) : Prop :=
  (x.toNat < 2 ^ 47 ∧ p.readable x) ∧ H.taken base x

/-- A transaction that the caller owns outside the shared stack. -/
abbrev HeldTx (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (tx : Word)
    (body : TxBody) : Prop :=
  Core.Legacy.Object (Held p H base) (0#64, S.2) S.1 base tx body

/-- What the caller owns outside the shared stack is unchanged at the
digest call. -/
theorem heldMove (work : HeapWork H S base m mine k) (frame : StackFrame S 61440 224 sp) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base
      (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone (hashBody sp) m := by
  have outside {a : Word} {n : Nat} (own : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 a n) :
      Apart S (a, n) := by
    have := Apart.of_reads (r := (a, n)) own.2
    rwa [BitVec.add_zero] at this
  refine ⟨fun a n own => foreign_outer frame ⟨own.1.1, fun i lt => (own.1.2 i lt).1⟩ (outside own),
    fun a own => ?_⟩
  have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
  simpa using work.keeps.byte taken (Clear.single (outside own).reads) (Nat.lt_succ_self 0)

end BtcLean.Impl.ISA.X86.CheckSig
