import BtcLean.Impl.ISA.X86.WitnessAcceptCode

/-!
  # verifyWitnessProgram accepts the main stack on x86-64

  For a later version btcd calls witnessProgramAcceptStack. The compiler puts two copies of
  this function in verifyWitnessProgram. The script that leaves the program puts only its
  version below the program, so there is one item of one byte here.

  Checked claims:
  * If this byte is a true item, both copies keep this one item on the stack and go on. The
    memory does not change.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

/-- The first item of the stack at `main` has one byte. This byte is neither zero nor the
negative zero. -/
structure Single (p : Permissions) (m : Memory) (main ptr : Word) (byte : BitVec 8) : Prop where
  /-- Its row can be read. -/
  row : UserSpan p.readable main 16
  /-- Its address and its size. -/
  item : readLE m main 8 = ptr ∧ readLE m (main + 8) 8 = 1
  /-- The byte can be read. -/
  read : UserSpan p.readable ptr 1
  /-- Its value. -/
  value : readLE m ptr 1 = byte.zeroExtend 64
  /-- The item is true. -/
  true_ : byte ≠ 0 ∧ byte ≠ 0x80

variable {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data flags mark ptr : Word}
  {depth count cost size n : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {byte : BitVec 8}

/-- The address of the first byte of an item. -/
theorem from_zero (ptr : Word) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) + ptr = ptr := BitVec.zero_add _

/-- The code compares the byte with zero. -/
theorem byte_some (some_ : byte ≠ 0) :
    ¬(BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (BitVec.zeroExtend 64 byte)))) == (0 : Word)) = true := by
  simp only [BitVec.ofNat_eq_ofNat] at some_ ⊢
  bv_decide

/-- The code compares the byte with the negative zero. -/
theorem byte_positive (positive : byte ≠ 0x80) :
    ¬(BitVec.zeroExtend 64 byte <<< 56 == BitVec.zeroExtend 64 (-128 : BitVec 8) <<< 56) =
      true := by
  simp only [BitVec.ofNat_eq_ofNat] at positive ⊢
  bv_decide

set_option hygiene false in
/-- The test of the main stack, at the given offset. The code goes on at the offset 1953. -/
macro (name := takeTop) "take_top" : tactic => `(tactic| (
  go_step text 1953 run [r0, field% e 296 8 (word 1)]
  refine ⟨e.get user 296 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1953 run [r0, field% e 288 8 main]
  refine ⟨e.get user 288 8 (by decide), ?_⟩
  rw [show (word 1 + word 1 <<< 1) <<< 3 + -16 = 8 by decide,
    show (word 1 + word 1 <<< 1) <<< 3 + -24 = 0 by decide,
    show main + 0 = main from BitVec.add_zero _, S.item.1, S.item.2]
  refine ⟨S.row.field 8 8 (by decide), by simpa using S.row.field 0 8 (by decide), ?_⟩
  go_step text 1953 run []
  go_step text 1953 run []
  rw [from_zero, S.value]
  refine ⟨S.read, ?_⟩
  rw [ite_eq_right (byte_some S.true_.1)]
  go_step text 1953 run []
  go_step text 1953 run []
  rw [ite_eq_right (byte_positive S.true_.2)]
  go_step text 1953 run [r0]
  refine ⟨user.write (e.part 296 8 (by decide)).write, ?_⟩
  rw [store_same (show readLE s.mem (vm + 296) 8 = 1 from field% e 296 8 (word 1))]
  go_step text 1953 run []
  go_step text 1953 run []
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩))

/-- The default case, for flags that do not forbid the program. -/
theorem accepts (h : Kept p H layout sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 1733) sp g s) (r0 : s.regs 0 = vm)
    (S : Single p s.mem main ptr byte) (allowed : flags &&& 8192 = 0) :
    CheckedArrives p s fun u => Runs (here + word 1953) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have zero := first_flags e (.head _)
  refine from_pc run.pc ?_
  go_step text 1953 run [r0, zero]
  refine ⟨by simpa using e.get user 0 4 (by decide), ?_⟩
  rw [ite_eq_right (by
    revert allowed
    generalize flags = x
    intro allowed
    simp only [BitVec.ofNat_eq_ofNat] at allowed ⊢
    bv_decide)]
  take_top

/-- The case of a pay-to-anchor program. -/
theorem accepts_anchor (h : Kept p H layout sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 1680) sp g s) (r0 : s.regs 0 = vm)
    (S : Single p s.mem main ptr byte) :
    CheckedArrives p s fun u => Runs (here + word 1953) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  take_top

end BtcLean.Impl.ISA.X86.WitnessStart
