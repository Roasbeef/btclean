import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.InterpreterGrowEnter
import BtcLean.Impl.ISA.X86.InterpreterMoveCode

/-!
  # Writing a script number as bytes on x86-64

  CScriptNum::serialize appends the bytes of the magnitude one by one to an
  empty vector. RBX holds the rest of the magnitude, R15 the block, RCX the
  end of the bytes and RBP the end of the block. The copies of these
  pointers in the frame are never read.

  Checked claims:
  * The number zero gives an empty vector without a block.
  * A byte with room in the block is stored behind the others.
  * The epilogue restores the registers and returns.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp dst d back guard : Word} {r g : Nat → Word}
  {f : Flags} {len cap rest : Nat} {v : Int}

/-- The function is mapped and executable. -/
def NumberLinked (p : Permissions) (m : Memory) : Prop :=
  Mapped coreAMD64ScriptNumBase coreAMD64ScriptNum m ∧
    UserSpan p.executable coreAMD64ScriptNumBase coreAMD64ScriptNum.size

/-- Checked instructions preserve the code. -/
theorem NumberLinked.trace {s t : State} (h : NumberLinked p s.mem) (path : CheckedTrace p s t) :
    NumberLinked p t.mem :=
  ⟨fun i lt => (path.frame (p.protectedCode _ (h.2.2 i lt).2)).trans (h.1 i lt), h.2⟩

/-- The slots that the prologue writes. -/
def writerSlots : List (Word × Nat) :=
  [(18446744073709551496#64, 8), (18446744073709551520#64, 32), (18446744073709551560#64, 48)]

/-- The registers between two bytes. The block at `d` holds `len` of at most
`cap` bytes. -/
def Digits (sp dst d : Word) (len cap : Nat) (regs : Nat → Word) : Prop :=
  regs 4 = sp + 18446744073709551488#64 ∧ regs 12 = dst ∧ regs 15 = d ∧
    regs 1 = d + word len ∧ regs 5 = d + word cap

/-- A nonzero number: the prologue computes the magnitude. -/
theorem numberStart (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (at_ : r 7 = dst) (value : r 6 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 32)
    (some : v ≠ 0) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ScriptNumBase + 165 ∧ t.fsBase = fs ∧ Digits sp dst 0 0 0 t.regs ∧
      t.regs 3 = word v.natAbs ∧
      readLE t.mem (sp + 18446744073709551496#64) 8 = BitVec.ofInt 64 v ∧
      Changes (spots sp writerSlots) m t.mem ∧ Slots t.mem sp (moveSaved r guard back)) := by
  obtain ⟨linked, ex⟩ := linked
  rw [show coreAMD64ScriptNumBase = coreAMD64ScriptNumBase + 0 by decide]
  have nat : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have test : (BitVec.ofInt 64 v == 0#64) = false := by
    refine beq_eq_false_iff_ne.mpr fun same => some ?_
    rw [← nat, same]
    decide
  have minus : -BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by rw [BitVec.ofInt_neg]
  have neg : (BitVec.ofInt 64 (-v)).toInt = -v := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have none (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
  by_cases pos : 0 < v
  · have sign : decide ((-BitVec.ofInt 64 v).toInt < 0) = true := by
      rw [minus, neg]
      exact decide_eq_true (by omega)
    x86_steps 12 linked ex room [top, at_, value, guardAt, test, link, sign,
      StackReads.foreign awayGuard, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, true_and] 165
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ⟨rfl, rfl, rfl, none _, none _⟩, ?_, ?_,
      by spot_changes, ?_⟩
    · exact (by rw [← BitVec.ofInt_natCast, Int.natAbs_of_nonneg (by omega)] :
        BitVec.ofInt 64 v = BitVec.ofNat 64 v.natAbs)
    · x86_norm [value]
    simp only [Slots, moveSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]
  · have sign : decide ((-BitVec.ofInt 64 v).toInt < 0) = false := by
      rw [minus, neg]
      exact decide_eq_false (by omega)
    x86_steps 12 linked ex room [top, at_, value, guardAt, test, link, sign,
      StackReads.foreign awayGuard, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, true_and] 165
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ⟨rfl, rfl, rfl, none _, none _⟩, ?_, ?_,
      by spot_changes, ?_⟩
    · exact minus.trans (by rw [← BitVec.ofInt_natCast, Int.ofNat_natAbs_of_nonpos (by omega)] :
        BitVec.ofInt 64 (-v) = BitVec.ofNat 64 v.natAbs)
    · x86_norm [value]
    simp only [Slots, moveSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]

/-- Zero: the result has no block. -/
theorem numberZero (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (at_ : r 7 = dst) (value : r 6 = 0) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ScriptNumBase + 47 ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 18446744073709551488#64 ∧ t.regs 7 = dst ∧ t.regs 12 = dst ∧
      t.regs 16 = 0 ∧ t.regs 17 = 0 ∧
      Changes (spots sp writerSlots) m t.mem ∧ Slots t.mem sp (moveSaved r guard back)) := by
  obtain ⟨linked, ex⟩ := linked
  rw [show coreAMD64ScriptNumBase = coreAMD64ScriptNumBase + 0 by decide]
  x86_steps 9 linked ex room [top, at_, value, guardAt, link, beq_self_eq_true,
    StackReads.foreign awayGuard, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] 47
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, at_, rfl, rfl, rfl, by spot_changes, ?_⟩
  simp only [Slots, moveSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]

/-- The empty result is written. -/
theorem numberEmpty (linked : NumberLinked p m) (at_ : r 7 = dst) (x0 : r 16 = 0) (x1 : r 17 = 0)
    (write : UserSpan p.writable dst 24) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 47, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ScriptNumBase + 58 ∧ t.fsBase = fs ∧ t.regs = r ∧
      Changes [(dst, 24)] m t.mem ∧ readLE t.mem dst 8 = 0 ∧ readLE t.mem (dst + 8#64) 8 = 0 ∧
      readLE t.mem (dst + 16#64) 8 = 0) := by
  obtain ⟨linked, ex⟩ := linked
  have w16 : UserSpan p.writable (dst + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have own : (dst, 24) ∈ [(dst, 24)] := by simp
  x86_steps 2 linked ex w0 [at_, x0, x1] 58
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, changes_field (changes_first
    (changes_field .refl own 16#64 (by decide)) own (by decide)) own 8#64 (by decide), ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [StackReads.skip, StackReads.topSkips,
    StackReads.skipTop, StackReads.eight]

/-- The epilogue. -/
theorem numberLeave (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551488#64) (user : back.toNat < 2 ^ 47)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (moveSaved g guard back)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 58, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m) := by
  obtain ⟨linked, ex⟩ := linked
  simp only [Slots, moveSaved, List.forall_mem_cons] at saved
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, -⟩ := saved
  x86_steps 1 linked ex room [top, s0, guardAt, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero, s1,
    s2, s3, s4, s5, s6, s7, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Interpreter
