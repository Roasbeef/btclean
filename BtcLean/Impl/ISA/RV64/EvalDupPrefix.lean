import BtcLean.Impl.ISA.RV64.EvalDupEntry

/-!
  # RV64 OP_DUP at the start of a longer script

  Checked claims:
  * Dispatch retains the four saved signature arguments and s5.
  * The linked dispatch advances by one byte and charges the
    operation while retaining the original script limit.
  * The reader is empty and ready to read the next token.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

variable {guard canary data stop : Word} {u : State} {tail : List UInt8}

/-- The OP_DUP handler has the remaining script, an empty reader
and the interpreter's live state after charging one operation. -/
def Prefix (p : Permissions) (m : Memory) (r : Nat → Word)
    (base sp guard canary data stop : Word) (u : State) : Prop :=
  AtHandler p m r base sp guard canary stop 0 0 0x76 u ∧ u.pc = base + 4600 ∧
  readLE u.mem (sp + 208) 8 = data + 1 ∧ readLE u.mem (sp + 96) 8 = 0 ∧
  readLE u.mem (sp + 72) 8 = 1 ∧ readLE u.mem (sp + 112) 8 = r 12 &&& 64 ∧
  readLE u.mem (sp + 64) 8 = enabledMask ∧ References u.mem sp ∧
  Output.Header u.mem (sp + 312) 0 0 0

/-- The linked dispatch leaves exactly the unread suffix at the
new cursor, up to the original script end. -/
theorem Prefix.suffix
    (h : Prefix p m r base sp guard canary data stop u)
    (prog : Program p m base sp guard canary r data stop (0x76 :: tail)) :
    ScriptRange u.mem (data + 1) stop tail := by
  obtain ⟨_, _, _, _, _, _, _, _, frame, _⟩ := h.1
  have bytes : ScriptRange u.mem data stop (0x76 :: tail) := by
    apply prog.view.after
    intro i hi
    have fits : i + 1 ≤ (0x76 :: tail).length := hi
    have same := (frame _ _ (prog.reader.script.1.field i 1 fits)
      (prog.script.1.field i 1 fits)).trans (pending_read m (prog.script.2.field i 1 fits))
    rw [readByte, readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  exact bytes.drop (k := 1) (by simp)

/-- The first OP_DUP reaches its live table entry with one charged
operation, an empty push-data vector and the cursor one byte into
the actual locking program. The signature arguments survive dispatch. -/
theorem enterPrefix
    (prog : Program p m base sp guard canary r data stop (0x76 :: tail))
    (small : (0x76 :: tail).length ≤ 10000)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + 156) 4)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, m⟩ (fun u =>
      WithInputs carry (Prefix p m r base sp guard canary data stop u)
        (SigInputs r sp data u)) := by
  obtain ⟨t, path, decoded, frame, ⟨mask, s5, slots⟩, saved, exit⟩ :=
    firstTokenWithMask prog small (by decide) true
  obtain ⟨u, route, ⟨active, ver⟩, next, balanced, same⟩ :=
    handlerAtWithState prog decoded frame mask exit (by decide) (by decide)
      table apart reader (fun _ _ _ => read) true
  have target := active.1
  rw [show opcodeOffset 0x76 0 = 4600 by decide +kernel] at target
  obtain ⟨_, _, _, _, _, _, _, refs, _, _, minimal, _, _, vector⟩ := decoded
  have args : SigInputs r sp data u := by
    refine ⟨ver.trans s5, ?_⟩
    rw [same, ite_eq_left (by decide)]
    simpa (disch := decide) only [SigSlots, charged, DisjointRead.read_field] using slots
  refine ⟨u, path.trans route, WithInputs.intro ⟨active, target, next, balanced, ?_⟩ args⟩
  rw [same, ite_eq_left (by decide)]
  refine ⟨readLE_store64 .., ?_, ?_, ?_, ?_⟩
  · simpa (disch := decide) only [charged, DisjointRead.read_field] using minimal
  · simpa (disch := decide) only [charged, DisjointRead.read_field] using mask
  · simpa (disch := decide) only [charged, References, DisjointRead.read_field] using refs
  simpa (disch := decide) only [charged, Output.Header, BitVec.add_assoc,
    DisjointRead.read_field] using vector

end BtcLean.Impl.ISA.RV64.Eval.Dup
