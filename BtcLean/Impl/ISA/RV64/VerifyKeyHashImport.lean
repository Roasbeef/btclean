import BtcLean.Impl.ISA.RV64.VerifyKeyHashContext

/-!
  # The resolved memset import after OP_DUP

  The unlocking script, the vector growth and the second opcode
  read all precede the fill. Its target still comes from the
  original ELF jump slot.

  Checked claims:
  * Copying the key preserves the stub and resolved target.
  * Every checked instruction preserves the read-only jump slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp low away fill)
open VerifySequencePool (permissions)
open VerifySequenceFixture (regs live kept frames)

variable {s t : State} {sig pk : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The loaded stub and its resolved target survive the unlocking
calls and the allocation, copy and release steps of OP_DUP. -/
theorem afterCopy (small : pk.length ≤ 10000)
    (call : EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 s)
    (keep : ∀ a k, Protected live sp low (regs 15) a k →
      readLE s.mem a k = readLE (memory sig pk) a k)
    (prior : Eval.Payload.CopiedReads live s.regs (child sp) s.mem t.mem)
    (images : Eval.Payload.Sequence.Images permissions live s.mem t.mem) :
    Import permissions t.mem 0 sp (regs 15) fill := by
  have env := ((legacy small).loaded (loaded small) frames gaps.write keep).2.2.2
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (regs 15) s.regs := ⟨.inr data, status⟩
  refine { env with
    text := images env.text env.exec (kept (by decide +kernel))
    resolved := ?_ }
  have safe := env.stable
  have same := prior.field (a := 0 + coreRV64MemsetSlot) (n := 8)
    (kept (by decide)) (away (by decide)) ⟨safe.2.1, fields.outside safe⟩
    (by rw [dst]; exact away (by decide)) 0 8 (by decide)
  exact same.trans env.resolved

omit supplied in
/-- The executable stub and its read-only jump slot are unchanged
across any checked trace in the verifier memory layout. -/
theorem afterTrace (lib : Import permissions s.mem 0 sp (regs 15) fill)
    (path : CheckedTrace permissions s t) : Import permissions t.mem 0 sp (regs 15) fill := by
  have unchanged : Tokenizer.Keeps (fun a => ¬permissions.writable a) s.mem t.mem :=
    fun _ protectedByte => path.frame protectedByte
  refine { lib with
    text := path.mapped lib.text lib.exec.2
    resolved := (unchanged.read ?_).trans lib.resolved }
  apply EngineWitness.interval (by decide)
  intro x lo hi
  change 0xd03d70 ≤ x.toNat at lo
  change x.toNat < 0xd03d70 + 8 at hi
  simp only [permissions]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
