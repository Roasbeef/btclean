import BtcLean.Impl.ISA.RV64.VerifyKeyHashCompared
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualCall

/-!
  # The EQUALVERIFY result for a nullable prefix

  Checked claims:
  * The return sets the equality register exactly when the public key hashes to the commitment.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (kept)
open Core.SequencePool (reader)
variable {hash signature key : List UInt8} {ptr address array : Word} {u t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (prior)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the first pop the equality bit describes the original
key and commitment. Both operands still occupy their slots. -/
def VectorCompared (hash signature key : List UInt8) (ptr address array : Word) (u : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  u.pc = coreRV64EvalScriptBase + 6194 ∧
  u.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) ∧
  u.regs 25 = array ∧ u.regs 26 = array + 96 ∧
  u.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  readLE u.mem (child sp + 204) 4 = 136 ∧
  Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  VectorActive hash (hashItems ptr address signature key hash) array 3 3 (0x10000 + 24) u ctx

/-- For every sign-extended comparison reply, the interpreter
sets s0 to one exactly when the computed key digest matches the
locking script. No caller-saved register is assumed preserved. -/
theorem VectorAtCompare.test {ctx : LoopFrame}
    (call : VectorAtCompare hash signature key ptr address array s ctx)
    (size : hash.length = 20) (reply : Memcmp.Reply 20 s t) :
    CheckedArrives permissions t
      (fun u => VectorCompared hash signature key ptr address array u ctx) := by
  obtain ⟨_, link, left, right, start, stop, inv, code, empty, state⟩ := call
  obtain ⟨digest, literal⟩ := state.pair size
  have zero : t.regs 10 = 0 ↔ Hash160.hash160 key = hash :=
    reply.zero (Hash160.hash160_length key) size
      (by rw [left]; exact digest.2) (by rw [right]; exact literal.2)
  have keep := reply.2.2.1
  have loop : LoopRegs s.regs t.regs := by
    intro j hj
    apply keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega
  have prior := state.preserved reply.2.1 loop
  obtain ⟨image, ex⟩ := prior.image.interpreter size
  obtain ⟨u, path, pc, bit, rst, cur, kept, saved, mem⟩ :=
    Eval.Equal.equalityBit (r := t.regs) image ex
  rw [← link, ← reply.1] at path
  have same := mem.trans reply.2.1
  refine ⟨u, path, pc, ?_, rst.trans ((keep 25 (by decide)).trans start),
    cur.trans ((keep 26 (by decide)).trans stop), kept.trans ((keep 20 (by decide)).trans inv),
    same.symm ▸ code, same.symm ▸ empty,
    prior.preserved mem saved⟩
  simpa only [zero] using bit

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
