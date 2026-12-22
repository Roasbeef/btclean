import RattleSignatureDecision
import RattleIntegerPredicates

/-!
  # The first integer in the linked btcd DER checker

  R must be nonempty, must have its high bit clear and can begin
  with zero only when that byte is needed to keep it nonnegative.
  A one-byte zero also passes the encoding check.

  Checked claims:
  * The linked instructions distinguish the empty, negative and
    padded error paths from the second integer check.
  * Every branch has the measured cycle count and register update.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- A nonempty unsigned DER integer omits every redundant sign byte. -/
def MinimalInteger (a x y : Nat) : Prop :=
  a ≠ 0 ∧ x < 128 ∧ ¬(1 < a ∧ x = 0 ∧ y < 128)

/-- A branch arrives at the given offset in the given number of cycles
with an exact register file, unchanged memory and the same thread base. -/
def IntegerEnd (cost off : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) :
    Prop :=
  k = cost ∧ t.pc = btcdAMD64CheckSignatureEncodingBase + word off ∧
  t.regs = r ∧ t.mem = m ∧ t.fsBase = fs

/-- The first integer checks stop at the first malformed field. A
well-formed integer reaches the second tag at offset 293. -/
def LeftResult (a : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  let x := m (r 3 + 4)
  let y := m (r 3 + 5)
  let u := put r 9 (x.zeroExtend 64)
  let v := put r 9 (y.zeroExtend 64)
  if a = 0 then IntegerEnd 2 743 r m fs k t
  else if ¬x.toNat < 128 then IntegerEnd 5 680 u m fs k t
  else if a ≤ 1 then IntegerEnd 7 293 u m fs k t
  else if x.toNat ≠ 0 then IntegerEnd 9 293 u m fs k t
  else if ¬y.toNat < 128 then IntegerEnd 13 293 v m fs k t
  else IntegerEnd 13 230 v m fs k t

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The pinned x86-64 first integer checks need only the two bytes
at offsets four and five. All earlier state outside register nine
and the arithmetic flags remains unchanged. -/
theorem signature_left {a : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (left : r 6 = word a) (byte : a < 256)
    (first : UserSpan p.readable (r 3 + 4) 1)
    (second : UserSpan p.readable (r 3 + 5) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 179, r, f, m, fs⟩ (LeftResult a r m fs) := by
  rattle_block mapped
  simp only [left, word_zero byte, LeftResult]
  by_cases empty : a = 0
  · simp only [ite_eq_left empty]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right empty]
  rattle_block mapped
  simp only [zeroAdd, readByte, mask_nonzero]
  refine ⟨first, ?_⟩
  by_cases neg : ¬(m (r 3 + 4)).toNat < 128
  · simp only [ite_eq_left neg]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right neg]
  rattle_block mapped
  simp only [left, word_one byte]
  by_cases single : a ≤ 1
  · simp only [ite_eq_left single]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right single]
  rattle_block mapped
  simp only [byte_nonzero]
  by_cases nz : (m (r 3 + 4)).toNat ≠ 0
  · simp only [ite_eq_left nz]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [ite_eq_right nz]
  rattle_block mapped
  simp only [zeroAdd, readByte, overwrite_gpr, mask_nonzero]
  refine ⟨second, ?_⟩
  split <;> exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

#assert_axioms signature_left

end BtcLean.Impl.ISA.X86.Rattle
