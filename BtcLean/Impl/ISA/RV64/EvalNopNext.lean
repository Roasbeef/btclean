import BtcLean.Impl.ISA.RV64.EvalNopToLimit
import BtcLean.Impl.ISA.RV64.EvalLimitNext

/-!
  # One active OP_NOP in Core RV64

  When another byte remains, the operation count and opcode
  position both advance by one. They advance in different places,
  the former before dispatch and the latter after the stack check.

  Checked claims:
  * The interpreter executes a counted OP_NOP and reaches the
    next iteration for any legal combined stack depth.
  * The count word is the only change to memory.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base a b : Word}
  {count n k pos : Nat}

/-- Given a successful OP_NOP read in an active base script with room
for one more operation, legal stack depth and a nonempty suffix, the
linked interpreter updates the count and position and loops. -/
theorem nopNext (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (safe : DisjointRead (r 2) 1744 base coreRV64EvalScript.size)
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (away : DisjointRead (r 2) 1744 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520)
    (op : readLE m (r 2 + 204) 4 = word 97)
    (old : readLE m (r 2 + 72) 8 = word count) (room : count < 201)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (outside : DisjointRead (r 2) 1744 (r 9) 24)
    (inv : Text.Mapped (base + 460 + 0x2ab2ac#64) coreRV64InverseThree m)
    (saved : DisjointRead (r 2) 1744 (base + 460 + 0x2ab2ac#64) coreRV64InverseThree.size)
    (invRead : DataAccess p.readable (base + 460 + 0x2ab2ac#64) 8)
    (start : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + word (24 * n))
    (alt : readLE m (r 2 + 336) 8 = b) (last : readLE m (r 2 + 344) 8 = b + word (24 * k))
    (depth : n + k ≤ 1000) (more : (readLE m (r 2 + 208) 8).toNat < (r 27).toNat)
    (index : r 23 = word pos) (small : pos < 10000) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + 372 ∧ t.mem = charged m (r 2) count ∧ t.regs 23 = word (pos + 1) ∧
        ∀ j, j ∉ [8, 11, 12, 13, 14, 15, 20, 23, 25, 26] → t.regs j = r j) := by
  obtain ⟨⟨pc, rs, out⟩, trace, addr, mem, keep⟩ :=
    nopToLimit mapped ex safe tab away read access write aligned success version active
      size op old room
  dsimp only at addr mem keep
  subst pc out
  have sp := keep 2 (by decide)
  have stk := keep 9 (by decide)
  have image := mapped.afterStore 8 (word (count + 1)) (safe.storeField 72 8 (by decide))
  obtain ⟨limitMap, limitEx⟩ :=
    executableWindow image ex limitCode_eq (by decide) (by decide) (by decide +kernel)
  have inverse := inv.afterStore 8 (word (count + 1)) (saved.storeField 72 8 (by decide))
  have offset := outside.storeField 72 8 (by decide)
  have head : DisjointRead (r 2 + 72) 8 (r 9) 8 := by simpa using offset.field 0 8 (by decide)
  have endPtr := offset.field 8 8 (by decide)
  obtain ⟨t, run, next, same, position, rest⟩ :=
    continueLoop (r := rs) (a := a) (b := b) (n := n) (k := k) limitMap
      (sp.symm ▸ access) (sp.symm ▸ aligned)
      (stk.symm ▸ stack) (stk.symm ▸ sa) inverse invRead
      (by rw [stk]; exact (head.read_store _ _).trans start)
      (by rw [stk]; exact (endPtr.read_store _ _).trans finish)
      (by rw [sp, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]; exact alt)
      (by rw [sp, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]; exact last)
      depth (by
        rw [sp, keep 27 (by decide), DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
        exact more)
      ((keep 23 (by decide)).trans index) small limitEx
  rw [BitVec.add_assoc] at next
  refine ⟨t, trace.trans run, next, same, position, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j8, j11, j12, j13, j14, j15, j20, j23, j25, j26⟩ := hj
  exact (rest j (by simp [j12, j14, j15, j20, j23, j25, j26])).trans
    (keep j (by simp [j8, j11, j12, j13, j14, j15]))

end BtcLean.Impl.ISA.RV64.Eval
