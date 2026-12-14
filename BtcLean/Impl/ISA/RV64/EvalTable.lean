import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.EvalDispatch

/-!
  # All linked RV64 interpreter jump table entries

  Checked claims:
  * Every one of the 108 signed table entries targets an even offset
    within the linked interpreter.
  * The opcode selects the actual relocated target. An out-of-range
    index branches to the default case without accessing the table.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {base : Word} {i : Nat}

/-- The signed displacement loaded from one pinned table slot. -/
def displacement (i : Nat) : Word :=
  ((readLE (Text.text 0#64 coreRV64EvalDispatch) (word (4 * i)) 4).truncate 32).signExtend 64

/-- The interpreter-relative byte offset selected by the linked table. -/
def handlerOffset (i : Nat) : Word :=
  if i ≤ 107 then 1318 + (0x365c6e + displacement i) else 840

/-- All linked handlers are aligned and inside EvalScript. -/
theorem handlerInside (i : Nat) :
    (handlerOffset i).toNat % 2 = 0 ∧ (handlerOffset i).toNat + 4 ≤ coreRV64EvalScript.size := by
  by_cases limit : i ≤ 107
  · have all : ∀ j < 108, (handlerOffset j).toNat % 2 = 0 ∧
        (handlerOffset j).toNat + 4 ≤ coreRV64EvalScript.size := by decide +kernel
    exact all i (by omega)
  · rw [handlerOffset, ite_eq_right limit]
    decide +kernel

private theorem jumpIndex (bound : i ≤ 176) :
    let x := word (79 + i)
    let d := ((x + -79).truncate 32).signExtend 64
    ((107#64).toNat < ((d.truncate 32).signExtend 64).toNat ↔ 107 < i) ∧
    d <<< 32 >>> 30 = word (4 * i) := by
  have all : ∀ j < 177,
      let x := word (79 + j)
      let d := ((x + -79).truncate 32).signExtend 64
      ((107#64).toNat < ((d.truncate 32).signExtend 64).toNat ↔ 107 < j) ∧
      d <<< 32 >>> 30 = word (4 * j) := by decide +kernel
  exact all i (by omega)

/-- The active base-version entry selects the signed table offset or
the default handler for every byte above OP_PUSHDATA4. -/
theorem jumpOpcode (code : Text.Mapped base dispatch m)
    (tab : Text.Mapped (base + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : i ≤ 107 → DataAccess p.readable (base + 0x365c6e#64 + word (4 * i)) 4)
    (op : r 11 = word (79 + i)) (bound : i ≤ 176) (ex : TextAccess p base dispatch.size) :
    CheckedArrives p ⟨base + 4, r, m⟩ (fun t =>
      t.pc = base + (handlerOffset i - 1318) ∧ t.mem = m ∧
      ∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → t.regs j = r j) := by
  obtain ⟨cmp, shifted⟩ := jumpIndex bound
  rv_block code
  rw [op]
  simp only [decide_eq_true_eq]
  by_cases limit : i ≤ 107
  case neg =>
    rw [ite_eq_left (by exact cmp.mpr (by omega)), handlerOffset, ite_eq_right limit]
    refine ⟨_, .refl, rfl, rfl, ?_⟩
    intro j a b c
    simp [put_apply, a, b, c]
  rw [ite_eq_right (by exact mt cmp.mp (by omega))]
  rv_block code
  rw [shifted, BitVec.add_comm (word (4 * i))]
  simp only [BitVec.reduceAdd, BitVec.reduceNeg]
  refine ⟨read limit, ?_⟩
  have inside : 4 * i + 4 ≤ coreRV64EvalDispatch.size := by
    change 4 * i + 4 ≤ 432
    omega
  rw [dispatch_offset tab (by decide +kernel) inside]
  have aligned : (handlerOffset i - 1318) &&& ~~~1 = handlerOffset i - 1318 := by
    have all : ∀ j < 108, (handlerOffset j - 1318) &&& ~~~1 = handlerOffset j - 1318 := by
      decide +kernel
    exact all i (by omega)
  have offset : displacement i + (base + 0x365c6e) = base + (handlerOffset i - 1318) := by
    rw [handlerOffset, ite_eq_left limit, BitVec.add_comm 1318, BitVec.add_sub_cancel,
      BitVec.add_comm (displacement i), BitVec.add_assoc]
  refine ⟨_, .refl, ?_, rfl, ?_⟩
  · change (displacement i + (base + 0x365c6e)) &&& ~~~1 = base + (handlerOffset i - 1318)
    rw [offset]
    exact Guard.aligned_add ex.1 aligned
  · intro j a b c
    simp [put_apply, a, b, c]

/-- Starting at the table selector in EvalScript, the linked code reaches
the selected handler with permissions to fetch its first instruction.
Only a3 through a5 may have changed. -/
theorem tableTarget (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : i ≤ 107 → DataAccess p.readable (base + 1318 + 0x365c6e#64 + word (4 * i)) 4)
    (op : r 11 = word (79 + i)) (bound : i ≤ 176) :
    CheckedArrives p ⟨base + 1322, r, m⟩ (fun t =>
      t.pc = base + handlerOffset i ∧ t.mem = m ∧
      (∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → t.regs j = r j) ∧
      TextAccess p t.pc 4) := by
  obtain ⟨code, exec⟩ :=
    executableWindow image ex dispatch_eq (by decide) (by decide) (by decide +kernel)
  obtain ⟨⟨pc, a, out⟩, run, dest, same, regs⟩ := jumpOpcode code tab read op bound exec
  dsimp only at dest same regs
  rw [BitVec.add_assoc] at run
  change pc = base + 1318 + (handlerOffset i - 1318) at dest
  rw [BitVec.add_assoc, BitVec.add_comm 1318, BitVec.sub_add_cancel] at dest
  subst pc out
  refine ⟨_, run, rfl, rfl, regs, ?_⟩
  obtain ⟨even, fits⟩ := handlerInside i
  have ok := ex.2.field _ _ fits
  rw [BitVec.ofNat_toNat] at ok
  refine ⟨?_, ok⟩
  have total := ex.2.1
  dsimp only
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (show base.toNat + (handlerOffset i).toNat <
    2 ^ 64 by omega), Nat.add_mod, ex.1, even]

end BtcLean.Impl.ISA.RV64.Eval
