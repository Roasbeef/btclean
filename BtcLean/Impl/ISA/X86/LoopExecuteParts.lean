import BtcLean.Impl.ISA.X86.ExecuteEnabledTable
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.LoopExecuteCode
/-!
  # The entry and the exits of btcd's x86-64 executeOpcode

  The method has a frame of 72 bytes with the saved frame pointer. It spills the
  address of the pushed bytes to its argument slots.

  Checked claims:
  * The stores at the entry stay in the frame and in the argument slots.
  * The jump table takes exactly the disabled opcodes to their error.
  * The call of the dispatcher passes the arguments of the method, and after
    the call the method returns the result of the dispatcher.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (puts puts_changes)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

variable {p : Permissions} {g sp : Word} {I : Word → Prop} {m : Memory} {r : Nat → Word}
  {f : Flags} {fs : Word} {s : State}

/-- The memory after the stores at the entry. The frame starts at `sp`. -/
def executeSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  puts m sp [(64, 8, r 5), (96, 8, r 1)]

/-- The method stores to its frame and to its argument slots. -/
theorem execute_writes (sp : Word) :
    Changes [(sp - word 72, 72), slots sp] m (executeSaved m (sp - word 72) r) := by
  have h := puts_changes (m := m) (sp := sp - word 72) (parts := [(0, 72), (80, 40)])
    (l := [(64, 8, r 5), (96, 8, r 1)]) rfl
  simp only [List.map_cons, List.map_nil] at h
  rwa [show sp - word 72 + word 0 = sp - word 72 from BitVec.add_zero _,
    show sp - word 72 + word 80 = sp + word 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h

/-- The method opens its frame. -/
theorem execute_opens (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (write : UserSpan p.writable sp 120) (stack : r 4 = sp + 72)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 72).toNat) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 23 ∧ t.regs 4 = sp ∧
        (∀ k, k ≠ 4 → k ≠ 5 → t.regs k = r k) ∧ t.mem = executeSaved m sp r) := by
  x86_block code
  x86_norm [stack]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (Execute.above room)]
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 64 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 96 8 (by decide)) fun code => ?_
  refine ⟨(ex.2 23 (by decide)).1, _, .refl, rfl, ?_, fun k four five => ?_, rfl⟩
  · simp only [put_apply, ↓reduceIte]
  · simp only [put_apply, four, five, ↓reduceIte]

/-- The method removes its frame and returns. -/
theorem execute_leaves (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable sp 80) (run : Runs (btcdAMD64ExecuteOpcodeBase + word 624) sp g s)
    (canonical : (readLE s.mem (sp + word 72) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 72) 8) (sp + word 80) g t ∧
      t.regs 0 = s.regs 0 ∧ t.mem = s.mem := by
  refine from_pc run.pc ?_
  x86_block code
  simp only [Runs.stack run, BitVec.reduceAdd]
  exact ⟨read.field 64 8 (by decide), read.field 72 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- The method returns nil without a call. -/
theorem execute_stops (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable sp 80) (run : Runs (btcdAMD64ExecuteOpcodeBase + word 630) sp g s)
    (canonical : (readLE s.mem (sp + word 72) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 72) 8) (sp + word 80) g t ∧
      t.regs 0 = 0 ∧ t.mem = s.mem := by
  refine from_pc run.pc ?_
  x86_block code
  simp only [Runs.stack run, BitVec.reduceAdd]
  exact ⟨read.field 64 8 (by decide), read.field 72 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- The method calls the dispatcher with its own arguments. -/
theorem execute_calls (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (write : UserSpan p.writable (sp - 8) 8)
    (run : Runs (btcdAMD64ExecuteOpcodeBase + word 619) sp g s) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64DispatchOpcodeBase (btcdAMD64ExecuteOpcodeBase + word 624) sp g s.mem t ∧
        ∀ k, k ≠ 4 → t.regs k = s.regs k := by
  refine from_pc run.pc ?_
  x86_block code
  simp only [Runs.stack run, BitVec.reduceAdd]
  exact ⟨write, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    fun k ne => by simp only [put_apply, ne, ↓reduceIte]⟩

private theorem every {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (UInt8.ofNat i)) (op : UInt8) :
    P op := by
  have := h ⟨op.toNat, op.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- The jump table marks exactly the disabled opcodes. -/
theorem disabled_bytes (op : UInt8) : (Opcode.ofByte op).isDisabled = true ↔
    126 ≤ op.toNat ∧ op.toNat ≤ 153 ∧ Execute.passesSwitch op.toNat = false := by
  revert op
  exact every (by decide +kernel)

/-- The method takes the disabled opcodes to their error. -/
theorem execute_switch {op : UInt8} (h : Executes p I m) (user : Canonical p)
    (code : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (table : Mapped btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets m)
    (read : UserSpan p.readable (r 3) 1) (byte : readLE m (r 3) 1 = wide op) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + word (
        if (Opcode.ofByte op).isDisabled = true then 49 else 129) ∧ t.mem = m ∧
      t.regs 2 = wide op ∧ ∀ k, k ≠ 2 → k ≠ 8 → k ≠ 9 → t.regs k = r k := by
  have kind := disabled_bytes op
  by_cases outer : op.toNat ≤ 125 ∨ 154 ≤ op.toNat
  · have on : ¬(Opcode.ofByte op).isDisabled = true := fun off => by have := kind.mp off; omega
    simp only [on]
    exact arrives_mono (Execute.enabledRange outer code h.code.1 read byte)
      fun t ⟨pc, mem, _, two, regs⟩ => ⟨pc, mem, two, regs⟩
  refine arrives_mono (Execute.switchEntry (by omega) (by omega) table (user.read h.read) code
    h.code.1 read byte) fun t ⟨pc, mem, _, two, regs⟩ => ⟨pc.trans ?_, mem, two, regs⟩
  rw [Execute.switchTarget, show 126 + (op.toNat - 126) = op.toNat by omega]
  cases on : Execute.passesSwitch op.toNat
  · have off := kind.mpr ⟨by omega, by omega, on⟩
    simp only [off, ↓reduceIte, Bool.false_eq_true]
    rfl
  · have live : ¬(Opcode.ofByte op).isDisabled = true := fun off => by
      have := (kind.mp off).2.2
      rw [on] at this
      cases this
    simp only [live, ↓reduceIte]
    rfl

end BtcLean.Impl.ISA.X86.Loop
