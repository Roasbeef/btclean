import BtcLean.Impl.ISA.X86.EngineWitnessVerifyFields

/-!
  # The mismatch call on x86-64

  Checked claims:
  * The false result reaches the actual string helper with both
    linked string fragments and the +93 return link.
  * The two inputs concatenate to the exact 21-byte error text.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {u s t : State}

/-- The live helper entry binds both incoming slices and the
pushed return address to the checked caller. -/
def VerifyConcat (u a : State) : Prop :=
  CheckedTrace permissions u a ∧ a.pc = btcdAMD64ConcatString2Base ∧
  a.regs 4 = equalFrame + 328 ∧ a.regs 5 = equalFrame + 400 ∧ a.regs 14 = 0x6000 ∧
  a.fsBase = u.fsBase ∧ a.regs 46 = 0 ∧ a.regs 47 = 0 ∧
  a.regs 0 = 0 ∧ a.regs 3 = btcdAMD64EqualVerifyNameBase ∧ a.regs 1 = 14 ∧
  a.regs 7 = btcdAMD64VerifyFailedBase ∧ a.regs 6 = 7 ∧
  a.mem = storeLE 8 u.mem (equalFrame + 328) (btcdAMD64AbstractVerifyBase + 93) ∧
  readLE a.mem (a.regs 4) 8 = btcdAMD64AbstractVerifyBase + 93 ∧
  UserSpan permissions.readable (a.regs 3) (a.regs 1).toNat ∧
  UserSpan permissions.readable (a.regs 7) (a.regs 6).toNat ∧
  Btcd.RiscV.Text.Mapped btcdAMD64ConcatString2Base btcdAMD64ConcatString2 a.mem ∧
  UserSpan permissions.executable btcdAMD64ConcatString2Base btcdAMD64ConcatString2.size ∧
  message a.mem [(a.regs 3, a.regs 1), (a.regs 7, a.regs 6)] = VerifyMessage.bytes

/-- The false Boolean selects the linked opcode name and the
failure suffix before calling the runtime with a nil buffer. -/
theorem TestedEqual.concat (test : TestedEqual m sig h signature key s t v u)
    (miss : Hash160.hash160 key.data ≠ h)
    (code : EqualCode u.mem) (fields : VerifyFields u.mem) :
    ∃ a, VerifyConcat u a := by
  obtain ⟨_, pc, top, bp, thread, _, lo, hi, _, result, nil, _⟩ := test.bit
  rw [decide_eq_false miss] at result
  have run := verifyMismatch (f := u.flags) (fs := u.fsBase) code.verify.1 code.verify.2.1
    top nil result (readable (by decide)) (writable (by decide) (by decide))
    test.saved.2.2.1 fields.1 fields.2.1 (readable (by decide)) (readable (by decide))
  rw [← pc] at run
  obtain ⟨_, a, path, addr, rsp, base, g, tls, l, r, zero, ptr, len, suffix, width, mem⟩ := run
  refine ⟨a, path, addr, rsp, base.trans bp, g.trans thread, tls, l.trans lo, r.trans hi,
    zero, ptr, len, suffix, width, mem, ?_, ?_, ?_,
    Eval.preserve path code.concat.1 code.concat.2.1, code.concat.2.1, ?_⟩
  · rw [mem, rsp]
    exact readLE_store64 ..
  · rw [ptr, len]
    exact code.name.2.1
  · rw [suffix, width]
    exact code.failure.2.1
  rw [ptr, len, suffix, width, mem]
  exact VerifyMessage.amd64
    (code.name.1.afterStore 8 _ (separate (by decide) (by decide +kernel) (by decide)))
    (code.failure.1.afterStore 8 _ (separate (by decide) (by decide +kernel) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
