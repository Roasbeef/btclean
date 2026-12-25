import BtcLean.Impl.ISA.X86.CheckSigInsertTail
import BtcLean.Impl.ISA.X86.WitnessProgramEnter

/-!
  # The insertion of one byte into a short script on x86-64

  VerifyWitnessProgram has its own copy of prevector::insert. It is called
  at the end of a script that fits in its object, so nothing moves and no
  storage is requested. The offsets are relative to the caller's stack
  pointer.

  Checked claims:
  * The byte goes behind the others and the size field counts it.
  * The caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The entry of the insertion. -/
abbrev insertEntry : Word := coreAMD64ScriptInsertBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard src obj loc : Word} {n : Nat}

/-- What the insertion saves below the caller's stack pointer. -/
def insertCells (r : Nat → Word) (guard back : Word) : List (Word × Nat × Word) :=
  [(18446744073709551544#64, 8, guard), (18446744073709551560#64, 8, r 3),
    (18446744073709551568#64, 8, r 5), (18446744073709551576#64, 8, r 12),
    (18446744073709551584#64, 8, r 13), (18446744073709551592#64, 8, r 14),
    (18446744073709551600#64, 8, r 15), (18446744073709551608#64, 8, back)]

/-- A short script needs no move. -/
theorem insertBegin (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (dst : r 7 = obj) (at_ : r 6 = obj + word n) (byte : r 2 = src)
    (access : UserSpan p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 67808) 67808 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨insertEntry, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling (sp + 18446744073709551520#64) fs t.regs heap (HeapService.move).base
        (insertEntry + 117) t ∧
      t.regs 2 = 0 ∧ t.regs 5 = obj ∧ t.regs 14 = src ∧ t.regs 12 = obj + word n ∧
      Changes (spots sp [(18446744073709551544#64, 64)]) m heap ∧
      Cells heap sp (insertCells r guard back)) := by
  have ex := (linked .insert).2
  replace linked := (linked .insert).1
  simp only [Code.base, Code.image] at linked ex
  rw [show insertEntry = coreAMD64ScriptInsertBase + 0 by decide]
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have some : (word n == 28#64) = false := by
    have := Counts.same (n := n) (k := 28) (by omega) (by decide)
    rw [show word 28 = 28#64 from rfl] at this
    rw [this]; simp; omega
  have less : decide (n < (28#64 : Word).toNat) = true := decide_eq_true short
  x86_steps 11 linked ex room [top, dst, at_, byte, field, low, value, some, less, Bool.or_false,
    Counts.signed (n := n) (by omega), Counts.low28, Counts.distance, BitVec.add_right_neg,
    StackReads.foreign away, StackReads.foreign gap, canary, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  have slot : sp + 18446744073709551520#64 - 8 = sp + 18446744073709551512#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [slot], by rw [slot]; rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, BitVec.add_comm _ _,
    by spot_changes, ?_⟩
  simp only [Cells, insertCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [link, and_self]

/-- The byte is counted and stored. -/
theorem insertByte (linked : Linked p m) (dst : r 5 = obj) (from_ : r 14 = src)
    (place : r 12 = loc) (write : UserSpan p.writable obj 32) (read : UserSpan p.readable obj 32)
    (byte : UserSpan p.readable src 1) (new : UserSpan p.writable loc 1)
    (field : readLE m (obj + 28#64) 4 = word n) (small : n + 1 < 2 ^ 32) :
    CheckedArrives p ⟨insertEntry + 117, r, f, m, fs⟩ (fun t => t.pc = insertEntry + 129 ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ ∃ v : Word,
      v.truncate 8 = storeLE 4 m (obj + 28#64) (word (n + 1)) src ∧
      t.mem = storeLE 1 (storeLE 4 m (obj + 28#64) (word (n + 1))) loc v) := by
  have ex := (linked .insert).2
  replace linked := (linked .insert).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low (n := n) (by omega)
  have low1 := Counts.low (n := n + 1) (by omega)
  have next : word n + 1#64 = word (n + 1) := Counts.add n 1
  x86_block linked 129
  x86_norm [dst, field, low, low1, next]
  refine ⟨⟨read.at_ 28 4 (by decide), write.at_ 28 4 (by decide)⟩, ?_⟩
  replace linked := linked.afterStore 4 (word (n + 1))
    ((write.at_ 28#64 4 (by decide)).apart ex)
  x86_block linked 129
  x86_norm [from_, place]
  refine ⟨byte, store_next linked ex new fun linked => ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], _, by
    simp [Btcd.RiscV.readByte], rfl⟩

/-- The epilogue. -/
theorem insertEnd (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (cells : Cells m sp (insertCells g guard back))
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨insertEntry + 129, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.regs 4 = sp ∧
      (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m) := by
  have ex := (linked .insert).2
  replace linked := (linked .insert).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Cells, insertCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨saved, s3, s5, s12, s13, s14, s15, link⟩ := cells
  x86_steps 1 linked ex room [top, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_assoc, s3, s5, s12, s13,
    s14, s15, link, calleeSaved_all]
  refine ⟨room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), user, trivial, BitVec.add_zero _, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Witness
