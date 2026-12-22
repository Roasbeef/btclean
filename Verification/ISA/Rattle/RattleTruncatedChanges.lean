import RattleVerifyChanges

/-!
  # Changed bytes on the x86-64 failed unlocking branch

  The public guard, register restores and RET already have tests.
  Check the twelve rows from the first interpreter return through
  the three taken branches, including both discarded call slots.

  Checked claims:
  * Both decoders reject fifteen individual byte changes as matches
    for the corresponding original operations at the original widths.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 65536

/-- Both decoders distinguish a different POP destination, saved
answer register, byte test, failure condition or branch target. -/
theorem truncated_result_changes :
    verifyChange 324 325 0x59 = true ∧ verifyChange 326 328 0xc5 = true ∧
    verifyChange 329 330 0x58 = true ∧ verifyChange 331 332 0xc9 = true ∧
    verifyChange 333 334 0x85 = true ∧ verifyChange 333 335 0x94 = true := by
  decide +kernel

/-- Both decoders distinguish the begin and end slots, the cursor,
the compared registers and the branch that skips item destruction. -/
theorem truncated_header_changes :
    verifyChange 736 739 0x80 = true ∧ verifyChange 743 746 0x88 = true ∧
    verifyChange 750 752 0xe7 = true ∧ verifyChange 753 755 0xde = true ∧
    verifyChange 756 756 0x75 = true ∧ verifyChange 756 757 0x35 = true := by
  decide +kernel

/-- Both decoders distinguish a different null register, condition
or target in the branch that skips the sized array delete. -/
theorem truncated_delete_changes :
    verifyChange 813 815 0xe4 = true ∧ verifyChange 816 816 0x75 = true ∧
    verifyChange 816 817 0x10 = true := by
  decide +kernel

#assert_axioms truncated_result_changes
#assert_axioms truncated_header_changes
#assert_axioms truncated_delete_changes

end BtcLean.Impl.ISA.X86.Rattle
