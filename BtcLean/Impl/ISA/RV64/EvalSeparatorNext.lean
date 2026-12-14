import BtcLean.Impl.ISA.RV64.EvalSeparatorChecked

/-!
  # Continuing after an RV64 OP_CODESEPARATOR

  With another byte remaining the interpreter advances the opcode
  number once. The two field stores leave the reader cursor intact.

  Checked claims:
  * A charged, active separator within the combined stack limit
    returns to the reader loop with the next opcode position.
  * The next byte boundary is recorded independently of that position.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word extend_small)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base a b data start : Word} {n k nextByte pos : Nat}

/-- The charged separator reaches the loop entry when both stacks
fit and another byte remains. It advances the ordinal once and saves
the current cursor as the start of the suffix. -/
theorem separatorNext (image : Text.Mapped base coreRV64EvalScript m)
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
    (fits : n + k ≤ 1000)
    (cursor : readLE m (r 2 + 208) 8 = start + word nextByte) (index : r 23 = word pos)
    (more : (start + word nextByte).toNat < (r 27).toNat) (small : pos < 10000)
    (field : readLE m (r 2 + 80) 8 = data) (output : Output p (r 2) (data + 36) 4) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 372 ∧ t.mem = separated m (r 2) data (word pos) ∧
      t.regs 23 = word (pos + 1) ∧ readLE t.mem (r 2 + 48) 8 = start + word nextByte ∧
      (readLE t.mem (data + 36) 4).truncate 32 = (UInt32.ofNat pos).toBitVec ∧
      ∀ j, j ∉ [11, 12, 13, 14, 15, 20, 23, 25, 26] → t.regs j = r j) := by
  obtain ⟨⟨pc, s, out⟩, path, addr, same, suffix, position, kept⟩ :=
    separatorChecked image ex access write aligned arg active policy stack sa inv read
      first finish alt last (by omega) (by omega) cursor index field output
  dsimp only at addr same suffix position kept
  rw [ite_eq_right (by omega)] at addr
  subst pc out
  have sp := kept 2 (by decide)
  have cur : readLE (separated m (r 2) data (word pos)) (r 2 + 208) 8 = start + word nextByte := by
    have gap : DisjointRead (data + 36) 4 (r 2 + 208) 8 := output.2.field 208 8 (by decide)
    rw [separated, gap.read_store]
    simp (disch := decide) only [store64, DisjointRead.read_field, cursor]
  obtain ⟨check, exec⟩ :=
    executableWindow image ex limitCode_eq (by decide) (by decide) (by decide +kernel)
  have now := path.mapped check exec.2
  dsimp only at now
  obtain ⟨t, run, target, mem, step, rest⟩ :=
    advance (r := s) now (sp.symm ▸ access) (sp.symm ▸ aligned) exec
  rw [sp, cur, kept 27 (by decide), ite_eq_left more, BitVec.add_assoc] at target
  rw [kept 23 (by decide), index, show word pos + 1 = word (pos + 1) from
    (BitVec.ofNat_add pos 1).symm, extend_small (by omega)] at step
  rw [BitVec.add_assoc] at run
  rw [← mem] at suffix position
  refine ⟨t, path.trans run, target, mem, step, suffix, position, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j11, j12, j13, j14, j15, j20, j23, j25, j26⟩ := hj
  exact (rest j j15 j23).trans (kept j (by simp [j11, j12, j13, j14, j15, j20, j25, j26]))

end BtcLean.Impl.ISA.RV64.Eval
