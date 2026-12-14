import BtcLean.Impl.ISA.RV64.ExecuteZero

/-!
  # The Step completion checks on RV64

  Step counts the main and alternate stacks after the opcode returns.
  At the end of the current script it checks conditional depth and
  calls DropN on the alternate stack, even at depth zero.

  Checked claims:
  * Main depth one and alternate depth zero pass the stack limit.
  * Equal signed cursor and length fields with balanced conditionals
    and a nil tokenizer error reach DropN with the opcode index advanced.
  * The single-byte script takes that path with index one.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- A nil error and an aggregate depth of one reach the opcode index update. -/
theorem stackLimit (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm)
    (one : readLE m (vm + 296) 8 = 1) (empty : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 214, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 240 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, saved, one, empty]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

/-- Step reaches DropN with the alternate stack address, depth zero
and the supplied opcode index. -/
def DropAt (m : Memory) (sp vm g next : Word) (t : State) : Prop :=
  t.pc = btcdRV64DropNBase ∧ t.regs 1 = btcdRV64EngineStepBase + 292 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = vm + 320 ∧ t.regs 11 = 0 ∧
  t.mem = storeLE 8 m (vm + 160) next

/-- Step reaches DropN with the alternate stack address, depth zero
and the opcode index updated to one. -/
def DropCall (m : Memory) (sp vm g : Word) (t : State) : Prop :=
  DropAt m sp vm g 1 t

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- At the end of the script Step increments the opcode
index and checks for a tokenizer error and unbalanced conditionals
before calling DropN on the alternate stack. -/
theorem terminalDone {ordinal : Word} (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 5 = vm) (idx : readLE m (vm + 160) 8 = ordinal)
    (nil : readLE m (vm + 248) 8 = 0)
    (done : signed32 (readLE m (vm + 204) 4) = signed32 (readLE m (vm + 184) 8))
    (depth : readLE m (vm + 360) 8 = 0)
    (alt : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 240, r, m⟩
      (DropAt m (r 2) vm (r 27) (ordinal + 1)) := by
  rv_block mapped
  simp only [ptr, idx, store64]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (ordinal + 1) (safe.storeField 160 8 (by decide))
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, nil]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, decide_eq_true_eq,
    BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  unfold signed32 at done
  rw [ite_eq_right (by rw [done]; exact lt_irrefl _)]
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, depth]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, alt]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At the end of the one-byte script Step increments the opcode
index and checks for a tokenizer error and unbalanced conditionals
before calling DropN on the alternate stack. -/
theorem singleDone (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 5 = vm) (idx : readLE m (vm + 160) 8 = 0)
    (nil : readLE m (vm + 248) 8 = 0) (cursor : readLE m (vm + 204) 4 = 1)
    (size : readLE m (vm + 184) 8 = 1) (depth : readLE m (vm + 360) 8 = 0)
    (alt : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 240, r, m⟩ (DropCall m (r 2) vm (r 27)) := by
  exact terminalDone (ordinal := 0) mapped ex safe read write align ptr idx nil
    (by rw [cursor, size]) depth alt

end BtcLean.Impl.ISA.RV64.Execute
