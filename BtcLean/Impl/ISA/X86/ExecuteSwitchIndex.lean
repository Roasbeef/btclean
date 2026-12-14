import BtcLean.Impl.ISA.X86.ExecutePushSpend

/-!
  # Leaving scriptSig in the linked x86-64 Step

  The alternate stack drop returns an ignored error. For a plain
  unlocking script the engine takes the index-zero branches and
  advances to the second header.

  Checked claims:
  * The operation and opcode counters reset and the script index becomes one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}

open RV64.Execute (Plain resetCounters)

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Two counters are reset before the script index advances. -/
def nextIndex (m : Memory) (vm : Word) : Memory :=
  storeLE 8 (resetCounters m vm) (vm + 152) 1

/-- With script index zero and P2SH disabled, Step advances to one
regardless of the error returned by DropN. -/
theorem advanceScript (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (frame : UserSpan p.readable sp 440) (read : UserSpan p.readable vm 440)
    (write : UserSpan p.writable vm 440)
    (top : r 4 = sp + 128) (saved : readLE m (sp + 384#64) 8 = vm)
    (plain : Plain m vm 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 453, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1217 ∧ t.regs 4 = sp + 128 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.mem = nextIndex m vm) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  obtain ⟨index, _, plain, _, _⟩ := plain
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  x86_execute_store mapped safe write
  simp only [zeroAdd]
  x86_execute_store mapped safe write
  rename_i image written
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, index]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, plain]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  x86_block image
  x86_block image
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
