import BtcLean.Impl.ISA.RV64.VerifyKeyHashFinalize

/-!
  # RV64 Core receives the selected key's SHA-256 digest

  Finalize resumes from the saved receiver. Its 32 output
  bytes are the input for the following RIPEMD-160 call.

  Checked claims:
  * The output is the independent SHA-256 of the supplied key.
  * The writes stay in the receiver, output and callee stack.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x y z : State}

variable {first : Memory}

/-- Finalize writes into its second argument and returns no value. -/
def afterFinalize (scratch : Memory) (z : State) : State :=
  returned z 0xdead scratch (Core.Sha.finalize z.mem (z.regs 10) (z.regs 11))

/-- The second response changes only the callee stack, the
SHA receiver and the 32-byte temporary. -/
theorem finalizeRead {a : Word} {n : Nat} (ctx : z.regs 10 = receiver)
    (dst : z.regs 11 = intermediate) (scratch : Memory)
    (low : DisjointRead 0x7000 scratchSize a n)
    (high : DisjointRead receiver 104 a n) (gap : DisjointRead intermediate 32 a n) :
    readLE (afterFinalize scratch z).mem a n = readLE z.mem a n := by
  simp only [afterFinalize, returned, ctx, dst]
  exact (scratchFrame scratch _ a n low).trans (Core.Sha.finalizeRead high gap)

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- Both primitive calls and the checked instructions between
them leave every read outside the temporary stack range intact. -/
theorem Finalizing.frames (entry : Finalizing sig hash signature key ptr address array fresh
    first x z start) (scratch : Memory) :
    Scan.Framed z.mem (afterFinalize scratch z).mem 0x7000 3224 ∧
    Scan.Framed x.mem (afterFinalize scratch z).mem 0x7000 3224 := by
  have last : Scan.Framed z.mem (afterFinalize scratch z).mem 0x7000 3224 := by
    intro a n gap
    exact finalizeRead entry.context entry.output scratch
      (by simpa using gap.storeField 0 scratchSize (by decide))
      (gap.storeField 2984 104 (by decide)) (gap.storeField 3192 32 (by decide))
  refine ⟨last, fun a n gap => (last a n gap).trans ?_⟩
  rw [entry.mem]
  exact writeFrame entry.writing.context first a n gap

/-- Each byte of the returned temporary equals the corresponding
byte of the independent SHA-256 digest of the initial key. -/
theorem Finalizing.digest (entry : Finalizing sig hash signature key ptr address array fresh
    first x z start) (scratch : Memory) (i : Nat) (hi : i < (Sha256.sha256 key).length) :
    (afterFinalize scratch z).mem (intermediate + word i) =
      (Sha256.sha256 key)[i].toBitVec := by
  have gap : DisjointRead 0x7000 scratchSize intermediate 32 := away (by decide)
  simp only [afterFinalize, returned, entry.context, entry.output]
  exact ((scratchFrame scratch _).byte gap (hi.trans_le (Sha256.sha256_length key).le)).trans
    (entry.state.digest entry.space.2 i hi)

omit supplied in
/-- The interpreter calls the linked RIPEMD-160 constructor with
a different context while retaining the SHA result pointer. -/
theorem ripemdLink (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (exec : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13042, r, m⟩ (fun t =>
      t.pc = coreRV64Ripemd160CtorBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13052 ∧
      t.regs 10 = child sp + 1152 ∧ t.regs 8 = child sp + 1152 ∧
      (∀ j, j ∉ [1, 8, 10] → t.regs j = r j) ∧ t.mem = m) := by
  rv_window mapped exec
  rw [top]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
