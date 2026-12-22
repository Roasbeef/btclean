import RattleVerifyRetire

/-!
  # Byte changes in the Core public return

  Change one byte at a time, leaving the original operation,
  start and length fixed. Every instruction in the 23-cycle
  path gets at least one test.

  Checked claims:
  * Thirty byte changes fail the original match under both decoders.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 65536

/-- Both decoder configurations match the original instruction and
reject the modified bytes as a match for that same operation. -/
def verifyChange (off pos : Nat) (v : Byte) : Bool :=
  let code := Verify.part
  (decodeAt code off).any fun (op, n) =>
    let changed := code.set! pos v
    let rule := if 836 ≤ off ∧ off < 855 then coreDispatch else spendOK
    covers rule code intel off (off + n) op && covers rule code amd off (off + n) op &&
      !covers rule changed intel off (off + n) op &&
      !covers rule changed amd off (off + n) op

/-- Changing the header advance, comparison or loop branch breaks
the original instruction match in both decoder configurations. -/
theorem verify_traversal_changes :
    verifyChange 798 800 0xf1 = true ∧ verifyChange 801 804 0x10 = true ∧
    verifyChange 805 807 0xc7 = true ∧ verifyChange 808 810 0xc8 = true ∧
    verifyChange 811 811 0x74 = true ∧ verifyChange 811 812 0xd4 = true := by
  decide +kernel

/-- Both configurations distinguish a different null test, branch,
capacity slot or array pointer from the checked original. -/
theorem verify_array_changes :
    verifyChange 813 815 0xec = true ∧ verifyChange 816 816 0x75 = true ∧
    verifyChange 816 817 0x11 = true ∧ verifyChange 818 821 0x98 = true ∧
    verifyChange 825 827 0xee = true := by
  decide +kernel

/-- A different subtraction register, ADD in place of SUB, a jump
or another call target no longer matches the checked request. -/
theorem verify_call_changes :
    verifyChange 828 830 0xef = true ∧ verifyChange 828 829 0x01 = true ∧
    verifyChange 831 831 0xe9 = true ∧ verifyChange 831 832 0xad = true := by
  decide +kernel

/-- Offsetting the saved copy, changing FS to GS or its displacement,
or changing either the condition or target breaks the guard check. -/
theorem verify_guard_changes :
    verifyChange 836 839 0xd0 = true ∧ verifyChange 840 840 0x65 = true ∧
    verifyChange 840 845 0x30 = true ∧ verifyChange 849 850 0x84 = true ∧
    verifyChange 849 851 0x0a = true := by
  decide +kernel

/-- A different restoring address, answer width or answer register
breaks the corresponding operation match. -/
theorem verify_answer_changes :
    verifyChange 855 858 0xd0 = true ∧ verifyChange 859 859 0x4c = true ∧
    verifyChange 859 861 0xe8 = true := by
  decide +kernel

/-- Changing the destination of any POP or replacing the final
RET with a NOP breaks the match in both decoders. -/
theorem verify_restore_changes :
    verifyChange 862 862 0x5d = true ∧ verifyChange 863 864 0x5d = true ∧
    verifyChange 865 866 0x5e = true ∧ verifyChange 867 868 0x5f = true ∧
    verifyChange 869 870 0x58 = true ∧ verifyChange 871 871 0x5b = true ∧
    verifyChange 872 872 0x90 = true := by
  decide +kernel

#assert_axioms verifyChange
#assert_axioms verify_traversal_changes
#assert_axioms verify_array_changes
#assert_axioms verify_call_changes
#assert_axioms verify_guard_changes
#assert_axioms verify_answer_changes
#assert_axioms verify_restore_changes

end BtcLean.Impl.ISA.X86.Rattle
