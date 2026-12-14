import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyFields

/-!
  # Calling and returning from the RV64 verification helper

  Checked claims:
  * The helper and wrapper execute both linked return instructions,
    keeping the same two-word error interface.
  * A true PopBool result arrives back at dispatch with a nil error.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


variable {tag obj : Word}

variable {y : State}

/-- The helper restores the EQUALVERIFY wrapper frame with the given
two-word error value and no change to memory. -/
def VerifyBack (m : Memory) (tag obj : Word) (a : State) : Prop :=
  a.pc = btcdRV64OpcodeEqualVerifyBase + 68 ∧ a.regs 2 = verifySP ∧
  a.regs 27 = 0x6000 ∧ a.mem = m ∧ a.regs 10 = tag ∧ a.regs 11 = obj

/-- The concrete helper and wrapper epilogues restore the original
dispatcher with both words from the helper's return. -/
def VerifyExit (u y : State) (tag obj : Word) : Prop :=
  (∃ a, Returns permissions u (· = a) ∧ VerifyBack u.mem tag obj a ∧
    Returns permissions a (· = y)) ∧
  y.pc = btcdRV64DispatchOpcodeBase + 1632 ∧ y.regs 2 = dispatchBase old ∧
  y.regs 27 = 0x6000 ∧ y.mem = u.mem ∧ y.regs 10 = tag ∧ y.regs 11 = obj

/-- The wrapper reloads the original return link after either branch. -/
theorem verifyExit (body : Returns permissions u (VerifyBack u.mem tag obj))
    (code : EqualCode u.mem)
    (saved : readLE u.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632) :
    ∃ y, VerifyExit u y tag obj := by
  obtain ⟨p, a, path, ret, step, result⟩ := body
  obtain ⟨pc, sp, g, mem, left, right⟩ := id result
  obtain ⟨q, y, trace, decoded, last, back, top, tg, heap, first, second⟩ :=
    leaveVerify (r := a.regs) (m := a.mem) (mem.symm ▸ code.handler.1) code.handler.2.1 sp
      (mem.symm ▸ saved) (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at trace
  exact ⟨y, ⟨a, ⟨p, a, path, ret, step, rfl⟩, result, q, y, trace, decoded, last, rfl⟩,
    back, top, tg.trans g, heap.trans mem, first.trans left, second.trans right⟩

/-- A true slice test selects the nil return through both checked epilogues. -/
theorem CheckedBit.success (bit : CheckedBit s out u) (code : EqualCode u.mem)
    (saved : readLE out.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632)
    (yes : s.regs 10 = 1) : ∃ y, VerifyExit u y 0 0 := by
  obtain ⟨_, pc, top, thread, result, nil, _⟩ := id bit
  obtain ⟨p, a, path, ret, step, start, stack, g, mem, left, right⟩ :=
    verifyMatch code.verify.1 code.verify.2.1 top nil (result.trans yes)
      bit.saved.1 (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at path
  exact verifyExit ⟨p, a, path, ret, step, start, stack, g.trans thread, mem, left, right⟩
    code (bit.saved.2.2.2.trans saved)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
