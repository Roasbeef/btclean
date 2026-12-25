import BtcLean.Impl.ISA.Core.ObjectMove
import BtcLean.Impl.ISA.RV64.CoreCheckerVerdict
import BtcLean.Impl.ISA.RV64.CoreLegacyScan
import BtcLean.Impl.ISA.RV64.WitnessHashJoin

/-!
  # The stack of the digest call in an RV64 signature check

  SignatureHash runs below the frame of CheckECDSASignature on the shared
  stack.

  Checked claims:
  * The digest function may use its stack block and its services.
  * What the caller owns outside the shared stack is unchanged.
  * After the return the checker has its registers, its digest and all of
    its storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.StackBlock (Away)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open Eval.WitnessHash (Env Foreign below zone)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp a data script pc back : Word} {mine : List (Word × Nat)}
  {k need n cap : Nat} {q : Nat → Word} {u v : State} {hash code : List UInt8}

/-- The stack pointer in the body of SignatureHash, from that of the
checker. -/
def hashBody (sp : Word) : Word := sp - 832#64

/-- Offsets from the two stack pointers differ by a constant. -/
theorem hash_add (sp o : Word) : hashBody sp + o = sp + (o - 832#64) := by
  rw [hashBody, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-832#64)]

/-- The frame of SignatureHash. -/
theorem hashFrame (frame : StackFrame S 61440 224 sp) : StackFrame S 60608 832 (hashBody sp) :=
  frame.callee (BitVec.sub_add_cancel sp 832#64).symm (by decide) (by decide) (by decide)

/-- Its stack block lies on the shared stack. -/
theorem hashBlock (frame : StackFrame S 61440 224 sp) :
    Part (hashBody sp + zone.1, zone.2) S :=
  (hashFrame frame).slot _ _ (by decide)

/-- A readable range that is apart from the block is a caller range. -/
theorem foreign_of (read : Span p.readable a n)
    (gap : Apart (hashBody sp + zone.1, zone.2) (a, n)) : Foreign p (hashBody sp) a n :=
  ⟨read, gap.reads⟩

/-- Everything outside the shared stack is outside the block. -/
theorem foreign_outer (frame : StackFrame S 61440 224 sp) (read : Span p.readable a n)
    (away : Apart S (a, n)) : Foreign p (hashBody sp) a n :=
  foreign_of read (away.mono (hashBlock frame))

/-- The block starts 4928 bytes below the frame of the checker. -/
private theorem low_add (o : Word) : zone.1 - 832#64 + (o + 4928#64) = o := by
  have low : zone.1 - 832#64 = -4928#64 := by decide
  rw [low, BitVec.add_comm o, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]

/-- The slots of the checker are outside the block. -/
theorem foreign_slot (ses : Session p H lib S base cell) (o : Word)
    (part : Part (sp + o, n) S)
    (above : (4928 : Nat) ≤ (o + 4928#64).toNat ∧ (o + 4928#64).toNat + n ≤ 2 ^ 64) :
    Foreign p (hashBody sp) (sp + o) n := by
  refine foreign_of (ses.stack part).1 ?_
  have := Apart.behind (a := hashBody sp + zone.1) (n := n) (k := 4928) (o + 4928#64) above.1
    above.2
  rw [hash_add, BitVec.add_assoc, low_add] at this
  rw [hash_add]
  exact this.symm

/-- The digest function may use its stack block and its services. -/
theorem hashEnv (ses : Session p H lib S base cell) (frame : StackFrame S 61440 224 sp)
    (linked : Linked p m) : Env p (hashBody sp) m := by
  have own := ses.stack (r := (hashBody sp + below.1, 4928)) (hashBlock frame)
  refine ⟨linked .sigHash, fun s => ?_, (hashFrame frame).aligned, own.1, own.2⟩
  cases s
  · exact linked .shaConstruct
  · exact linked .shaWrite
  · exact linked .shaFinalize
  · exact linked .shaReset
  · exact linked .count
  · exact linked .output
  · exact linked .copy
  · exact linked .fill

/-- A readable byte that the caller owns. -/
def Held (p : Permissions) (H : Heap (Data p)) (base : Memory) (x : Word) : Prop :=
  p.readable x ∧ H.taken base x

/-- A range that the caller owns outside the shared stack. -/
abbrev HeldRange (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (a : Word) (n : Nat) : Prop :=
  StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 a n

/-- What the caller owns outside the shared stack is unchanged at the
digest call. -/
theorem heldMove (work : HeapWork H S base m mine k) (frame : StackFrame S 61440 224 sp) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base p.readable zone (hashBody sp) m := by
  have outside {a : Word} {n : Nat} (own : HeldRange p H S base a n) : Apart S (a, n) := by
    have := Apart.of_reads (r := (a, n)) own.2
    rwa [BitVec.add_zero] at this
  refine ⟨fun a n own => foreign_outer frame ⟨own.1.1, fun i lt => (own.1.2 i lt).1⟩ (outside own),
    fun a own => ?_⟩
  have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
  simpa using work.keeps.byte taken (Clear.single (outside own).reads) (Nat.lt_succ_self 0)

/-- The script object of the helper is an operand of SignatureHash. -/
theorem hashScript (frame : StackFrame S 61440 224 sp) (work : HeapWork H S base m mine k)
    (own : ∀ r ∈ scriptBlocks data cap, r ∈ mine) (object : Foreign p (hashBody sp) script 32)
    (h : HeapScript m script data cap code) :
    CoreLegacy.Script p (hashBody sp) m script data code := by
  refine ⟨object, h.storage, h.short, ?_, h.bytes⟩
  rcases h.form with ⟨small, rfl, -⟩ | ⟨large, block⟩
  · exact object.head _ (by omega)
  · have mem := own (data, cap) (by rw [scriptBlocks_some large]; exact List.mem_singleton.mpr rfl)
    have usable := (work.usable _ mem).1
    have all : Foreign p (hashBody sp) data cap :=
      foreign_outer frame ⟨usable.1, fun i lt => (usable.2 i lt).1⟩ (work.away _ mem).symm
    exact all.head _ block.fits

/-- After the return only the digest and free stack have changed. -/
theorem hashBack (frame : StackFrame S 61440 224 sp) (call : Calling sp q m pc back u)
    (work : HeapWork H S base u.mem mine (k + need))
    (ret : Eval.WitnessHash.Returned (hashBody sp) (sp + 32#64) hash u v) :
    CallSite sp q back v ∧
      H.Keeps [(sp - 61440#64, 61440), (sp + 32#64, 32)] u.mem v.mem ∧
      HeapWork H S base v.mem mine k := by
  have parts : ∀ r ∈ [(sp + 32#64, 32), (hashBody sp + below.1, 4928)], Part r S := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨frame.slot 32 32 (by decide), hashBlock frame⟩
  refine ⟨⟨ret.pc.trans call.link, ret.top.trans call.top,
    fun j mem => (ret.kept j mem).trans (call.kept j mem)⟩, ?_,
    (work.changes ret.mem fun r mem => ⟨S, List.mem_cons_self, parts r mem⟩).fewer⟩
  refine (Heap.Keeps.changes ret.mem fun r mem =>
    work.owned ⟨S, List.mem_cons_self, parts r mem⟩).parts ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨(sp + 32#64, 32), by simp, .refl⟩, (sp - 61440#64, 61440), by simp, ?_⟩
  have := Part.at_ (s := (sp - 61440#64, 61440)) 56512#64 4928 (by norm_num)
  rwa [show (sp - 61440#64, 61440).1 + 56512#64 = hashBody sp + below.1 by
    rw [hash_add]
    change sp - 61440#64 + 56512#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)] at this

end BtcLean.Impl.ISA.RV64.CoreSpend
