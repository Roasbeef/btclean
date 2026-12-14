import BtcLean.Impl.ISA.RV64.EvalDupRead

/-!
  # RV64 Core dispatch after duplicating the key

  The verifier has already used the first table entry for OP_DUP.
  OP_HASH160 uses a different word in the same loaded table.

  Checked claims:
  * Dispatch preserves the version register s5.
  * The table survives growth, temporary deletion and the second
    reader call.
  * The linked dispatch charges operation two and reaches the
    handler at EvalScript + 1630 with the opcode in its spill slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Sequence (Context Inherited Images)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {bias base fn sp data stop guard canary array : Word} {r : Nat → Word}
  {s t u : State} {m heap out saved : Memory} {tail : List UInt8}
  {items : StackItems.Items} {count : Nat}

/-- A protected table is unchanged by OP_DUP and the following
opcode read, even when the main array has moved. -/
theorem tableAfterRead {a : Word} {code : Array (BitVec 8)}
    (table : Text.Mapped a code m) (span : Span live a code.size)
    (child : DisjointRead (sp + -112) 112 a code.size)
    (safe : Numeric.SeparateData r sp a code.size)
    (away : DisjointRead (r 10) 24 a code.size)
    (keep : Payload.CopiedReads live r sp m heap)
    (outside : (slots sp).Preserved 112 heap out) :
    Text.Mapped a code out := by
  intro i hi
  have fits : i + 1 ≤ code.size := hi
  have same := (outside _ _ (clearSlots (child.field i 1 fits)
    (safe.1.field i 1 fits))).trans (keep.field span child safe away i 1 fits)
  rw [readByte, readByte] at same
  apply Eq.trans _ (table i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- After OP_DUP the charged dispatch selects OP_HASH160 with a
second charge. The counter store is its only write. -/
theorem dispatchHash
    (prog : Program p m base sp guard canary r data stop (118 :: 169 :: tail))
    (decoded : DecodedAt base sp (data + 1) stop 1 1 169 r t)
    (mask : readLE t.mem (sp + 64) 8 = enabledMask)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch t.mem)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + 360) 4)
    (carry : Bool := false) :
    CheckedArrives p t (fun u =>
      WithInputs carry (u.pc = base + 1630) (u.regs 21 = t.regs 21) ∧
      u.mem = charged t.mem sp 1 ∧
      u.regs 11 = 169 ∧ u.regs 12 = 169 ∧
      Payload.Sequence.Registers r sp stop 1 u.regs ∧
      readLE u.mem (sp + 208) 8 = data + 2 ∧ readLE u.mem (sp + 72) 8 = 2 ∧
      readLE u.mem (sp + 204) 4 = 169 ∧ ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨site, ⟨top, gp, tp, stk, scr, err⟩, ok, ver,
    index, active, endPtr, _, _, old, _, cursor, opcode, vec⟩ := decoded
  dsimp only at site top gp tp stk scr err ok ver index active endPtr old cursor opcode vec
  dsimp only at mask exit table
  subst pc
  have noData : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have last := vec.2.1
    rw [BitVec.add_assoc] at last
    rw [vec.1, show readLE heap (sp + 320) 8 = 0 from last]
    decide
  obtain ⟨u, path, target, mem, op1, op2, keep⟩ :=
    dispatchOpcode (r := rs) (op := 169) (count := 1) exit.image exit.exec
      (top.symm ▸ prog.ready.safe) table (top.symm ▸ apart.1) (fun _ _ _ => read)
      (top.symm ▸ prog.access) (top.symm ▸ prog.write) (top.symm ▸ prog.aligned)
      ok ver active (top.symm ▸ noData) (top.symm ▸ opcode)
      (fun h => absurd h (by decide)) (top.symm ▸ mask) (top.symm ▸ old) (by decide)
  rw [top, ite_eq_left (by decide)] at mem
  have same : ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → u.regs j = rs j :=
    fun j hj => keep j hj (fun h => absurd h (by decide))
  rw [show opcodeOffset 169 1 = 1630 from by decide +kernel] at target
  refine ⟨u, path, WithInputs.intro target (same 21 (by decide)), mem, op1,
    op2 (by unfold CopiesOpcode; decide),
    ⟨⟨(same 2 (by decide)).trans top,
    (same 3 (by decide)).trans gp, (same 4 (by decide)).trans tp, (same 9 (by decide)).trans stk,
    (same 18 (by decide)).trans scr, (same 19 (by decide)).trans err⟩,
    (same 22 (by decide)).trans ver, (same 23 (by decide)).trans index,
    (same 24 (by decide)).trans active, (same 27 (by decide)).trans endPtr⟩, ?_, ?_, ?_, ?_⟩
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide), cursor, BitVec.add_assoc]
    rfl
  · rw [mem]
    exact readLE_store64 ..
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact opcode
  rw [mem]
  exact exit.charge prog.ready.safe 1

end BtcLean.Impl.ISA.RV64.Eval.Dup
