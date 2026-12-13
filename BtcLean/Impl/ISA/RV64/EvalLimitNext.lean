import BtcLean.Impl.ISA.RV64.EvalLimit

/-!
  # Re-entering the RV64 interpreter loop

  After an opcode the interpreter checks both stack lengths. If
  the combined depth is within the limit and there are bytes left,
  it increments the opcode position and starts the next iteration.

  Checked claims:
  * For any two stack counts with sum at most 1000 the linked code
    continues at the reader loop when the cursor precedes the end.
  * The counter update is exact for every position below 10000.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base a b : Word} {n k pos : Nat}

/-- If the combined stack size is within the limit and another byte
remains, the linked tail of the loop increments the opcode position,
keeps memory intact and returns to the start of the next iteration. -/
theorem continueLoop (mapped : Text.Mapped base limitCode m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab2ac#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab2ac#64) 8)
    (start : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + word (24 * n))
    (alt : readLE m (r 2 + 336) 8 = b) (last : readLE m (r 2 + 344) 8 = b + word (24 * k))
    (size : n + k ≤ 1000) (more : (readLE m (r 2 + 208) 8).toNat < (r 27).toNat)
    (index : r 23 = word pos) (small : pos < 10000) (ex : TextAccess p base limitCode.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + -88 ∧ t.mem = m ∧ t.regs 23 = word (pos + 1) ∧
        ∀ j, j ∉ [12, 14, 15, 20, 23, 25, 26] → t.regs j = r j) := by
  obtain ⟨⟨pc, rs, out⟩, trace, addr, same, kept⟩ :=
    limit (n := n) (k := k) mapped access aligned stack sa inv read start finish alt last
      (by omega) (by omega) ex
  dsimp only at addr same kept
  rw [ite_eq_right (by omega)] at addr
  subst pc out
  have sp := kept 2 (by decide)
  obtain ⟨t, run, next, mem, position, regs⟩ :=
    advance (r := rs) mapped (sp.symm ▸ access) (sp.symm ▸ aligned) ex
  rw [sp, kept 27 (by decide), ite_eq_left more] at next
  rw [kept 23 (by decide), index, show word pos + 1 = word (pos + 1) from
    (BitVec.ofNat_add pos 1).symm, extend_small (by omega)] at position
  refine ⟨t, trace.trans run, next, mem, position, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨a, b, c, d, e, f, g⟩ := hj
  exact (regs j c e).trans (kept j (by simp [a, b, c, d, f, g]))

end BtcLean.Impl.ISA.RV64.Eval
