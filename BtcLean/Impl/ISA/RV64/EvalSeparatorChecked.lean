import BtcLean.Impl.ISA.RV64.EvalSeparatorLimit
import BtcLean.Impl.ISA.RV64.EvalSuccess

/-!
  # The active RV64 OP_CODESEPARATOR through the stack check

  GetScriptOp has succeeded and the operation count has room. The
  interpreter records the cursor in the frame and the opcode number
  in ScriptExecutionData before comparing the two stack lengths.

  Checked claims:
  * After charging the separator, the active branch with constant
    script code policy off reaches the depth-dependent successor.
  * The new suffix and the execution data field agree with the saved
    reader cursor and opcode position. All other memory is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base a b data start : Word} {n k nextByte pos : Nat}

/-- An active, charged separator records the suffix pointer and
opcode position, then branches on the exact combined stack depth. -/
theorem separatorChecked (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (arg : r 11 = 171) (active : r 24 = -1)
    (policy : readLE m (r 2 + 56) 8 &&& 0x10000 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (first : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + word (24 * n))
    (alt : readLE m (r 2 + 336) 8 = b) (last : readLE m (r 2 + 344) 8 = b + word (24 * k))
    (fits : 24 * n < 2 ^ 63) (altFits : 24 * k < 2 ^ 63)
    (cursor : readLE m (r 2 + 208) 8 = start + word nextByte) (index : r 23 = word pos)
    (field : readLE m (r 2 + 80) 8 = data) (output : Output p (r 2) (data + 36) 4) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = (if 1000 < n + k then base + 5608 else base + 508) ∧
      t.mem = separated m (r 2) data (word pos) ∧
      readLE t.mem (r 2 + 48) 8 = start +
        word (Script.CodeSeparator.executed nextByte (UInt32.ofNat pos) false).byteAfter ∧
      (readLE t.mem (data + 36) 4).truncate 32 = (UInt32.ofNat pos).toBitVec ∧
      ∀ j, j ∉ [11, 12, 13, 14, 15, 20, 25, 26] → t.regs j = r j) := by
  have fitsBody : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have span := region_span ex.2 fitsBody
  rw [BitVec.add_zero] at code span
  obtain ⟨⟨pc, s, mem⟩, test, target, same, low, high, _, _, kept⟩ :=
    separator code ⟨ex.1, span⟩ access aligned arg active policy
  dsimp only at target same low high kept
  subst pc mem
  have sp := kept 2 (by decide)
  have stk := kept 9 (by decide)
  obtain ⟨handler, fetch⟩ :=
    executableWindow image ex separatorCode_eq (by decide) (by decide) (by decide +kernel)
  obtain ⟨⟨pc, u, out⟩, path, dest, heap, depth, factor, hi, lo, regs⟩ :=
    recordSeparator (r := s) handler (sp.symm ▸ access) (sp.symm ▸ write) (sp.symm ▸ aligned)
      (stk.symm ▸ stack) (stk.symm ▸ sa) (by rw [BitVec.add_assoc]; exact inv)
      (by rw [BitVec.add_assoc]; exact read) (stk.symm ▸ first) (stk.symm ▸ finish)
      fits (sp.symm ▸ field) output.1 fetch
  dsimp only at dest heap depth factor hi lo regs
  rw [sp, kept 23 (by decide), index] at heap
  rw [BitVec.add_assoc] at dest
  change pc = base + 484 at dest
  subst pc out
  obtain ⟨check, allowed⟩ :=
    executableWindow image ex limitCode_eq (by decide) (by decide) (by decide +kernel)
  have now := path.mapped check allowed.2
  obtain ⟨t, limit, addr, final, saved⟩ :=
    separatorLimit now depth factor (lo.trans (low.trans alt)) (hi.trans (high.trans last))
      fits altFits allowed
  rw [BitVec.add_assoc] at limit
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at addr
  obtain ⟨suffix, position, _⟩ := separated_fields (pos := pos) cursor
    (output.2.field 48 8 (by decide))
  dsimp only at final saved
  rw [← final] at suffix position
  refine ⟨t, test.trans (path.trans limit), addr, final, suffix, position, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j11, j12, j13, j14, j15, j20, j25, j26⟩ := hj
  exact (saved j (by simp [j12, j14, j15, j20, j25, j26])).trans
    ((regs j (by simp [j11, j12, j15, j20, j25, j26])).trans
      (kept j (by simp [j13, j14, j15, j25, j26])))

end BtcLean.Impl.ISA.RV64.Eval
