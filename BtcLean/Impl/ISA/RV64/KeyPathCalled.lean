import BtcLean.Impl.ISA.RV64.KeyPathRun
import BtcLean.Impl.ISA.RV64.ProgramServed
import BtcLean.Impl.ISA.RV64.ScriptHashLock

/-!
  # The call of verifyWitnessProgram for a Taproot output on RV64

  This module names the state in which Step calls verifyWitnessProgram.

  Checked claims:
  * The inputs and the header of the transaction keep their bytes if the engine
    keeps its fields.
  * The state at the call can be described relative to an earlier memory.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify upper)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {a : StackArea} {g vm wit : Word}
  {n cost : Nat} {m heap : Memory}

/-- The inputs and the header of the transaction inside the engine. -/
def Head (I : Word → Prop) (vm x : Word) : Prop := I x ∨ Inner (vm + 8) 64 x

private theorem byte_same {x : Word} (h : readLE heap x 1 = readLE m x 1) : heap x = m x := by
  have h : (heap x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using h
  simpa using congrArg (BitVec.setWidth 8) h

/-- The inputs and the header of the transaction keep their bytes. -/
theorem head_kept (same : ∀ x, I x → heap x = m x)
    (get : ∀ off k, 8 ≤ off → off + k ≤ 72 →
      readLE heap (vm + word off) k = readLE m (vm + word off) k) :
    ∀ x, Head I vm x → heap x = m x := by
  rintro x (mem | mem)
  · exact same x mem
  have at_ := ScriptHash.inner_at (o := vm + 8) x
  have low : (x - (vm + 8)).toNat < 64 := mem
  rw [show vm + 8 + word (x - (vm + 8)).toNat = vm + word (8 + (x - (vm + 8)).toNat) by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]; rfl] at at_
  have one := get (8 + (x - (vm + 8)).toNat) 1 (by omega) (by omega)
  rw [at_] at one
  exact byte_same one

/-- The table of inputs still names the same record. -/
theorem entry_kept {start : Word} {i : Nat} {P : Word → Prop} (both : ∀ x, P x → heap x = m x)
    (tx : TxRead.Spans P m start) (lt : i < TxRead.count m (start + 8)) :
    TxRead.entry heap (start + 8) i = TxRead.entry m (start + 8) i := by
  rw [TxRead.entry, TxRead.entry, show readLE heap (start + 8) 8 = readLE m (start + 8) 8 from
    TxRead.Spans.keep both (tx.header.field 8 8 (by decide))]
  exact TxRead.Spans.keep both (tx.ins.field (8 * i) 8 (by omega))

/-- The state at the call of verifyWitnessProgram. -/
structure Called (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm wit : Word) (n cost : Nat) (m : Memory) (s : State) : Prop where
  /-- The function starts. -/
  pc : s.pc = verify
  /-- The stack pointer of Step. -/
  stack : s.regs 2 = a.sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The return address in Step. -/
  link : s.regs 1 = btcdRV64EngineStepBase + 768
  /-- The engine and the witness. -/
  args : s.regs 10 = vm ∧ s.regs 11 = wit ∧ s.regs 12 = word n
  /-- The frame of Step above its argument space is an input of the call. -/
  frame : GoFrame p H ⟨a.sp, a.depth, 40⟩ g (fun x => I x ∨ upper a x) s.mem s.mem
  /-- The assertion cache is valid. -/
  cached : writerAssert.Cached p H s.mem
  /-- The engine belongs to Step. -/
  owned : GoOwned p H ⟨a.sp, a.depth, 40⟩ (fun x => I x ∨ upper a x) vm 440 s.mem
  /-- The heap has enough room. -/
  room : cost ≤ H.room s.mem
  /-- The inputs and the header of the transaction are unchanged. -/
  head : ∀ x, Head I vm x → s.mem x = m x
  /-- The fields of the engine outside its stacks and counters are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 152 ∨ 384 ≤ off →
    readLE s.mem (vm + word off) k = readLE m (vm + word off) k

/-- The same call seen from an earlier memory. -/
theorem Called.back {first : Memory} {s : State} (h : Called p H a g I vm wit n cost m s)
    (head : ∀ x, Head I vm x → m x = first x)
    (field : ∀ off k, off + k ≤ 440 → off + k ≤ 152 ∨ 384 ≤ off →
      readLE m (vm + word off) k = readLE first (vm + word off) k) :
    Called p H a g I vm wit n cost first s :=
  { h with
    head := fun x mem => (h.head x mem).trans (head x mem)
    field := fun off k fits part => (h.field off k fits part).trans (field off k fits part) }

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
