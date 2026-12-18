import BtcLean.Impl.ISA.X86.VerifyUnlockFlagCaller
import BtcLean.Impl.ISA.X86.VerifyUnlockPool
import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # The actual flag word reaches the unlocking interpreter

  The first interpreter starts with an empty stack. Consensus
  flags cannot enable SIGPUSHONLY or MINIMALDATA, so the same
  ordered reader and allocator contracts apply to this call.

  Checked claims:
  * The reached unlocking RET restores the caller at +324 with both data pushes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open VerifyWitness (low)
open Core.SplitScript (src)
open BtcLean.Impl.ISA.SpendImages
variable {sig pk : List UInt8} {left right : Script.Token}

/-- The two active policy tests have zero results on every
consensus word. The low bit remains the P2SH selection. -/
theorem flagRegisters.push (flags : Script.Flags) :
    let r := flagRegisters flags
    r 1 &&& 32 = 0 ∧ (r 1).truncate 32 &&& 64 = 0 ∧
      (r 1).truncate 32 &&& 1 = if flags.p2sh then 1 else 0 := by
  cases flags
  decide +revert +kernel

/-- The status, guard and release resources are independent of
the flags register. -/
theorem flagMemory.resources (m : Memory) (empty : Bool) (flags : Script.Flags)
    (sig : List UInt8) (small : pk.length ≤ 10000) :
    Zero permissions live live (flagMemory m empty sig pk) 0 sp low 0x6000 0xc0ffee
      (flagRegisters flags) := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have h := (Split.caller (sig := sig) small).1
  exact ⟨h.copy, h.image, h.text, h.subset, h.release, h.frame, h.active, h.key, h.status⟩

/-- VerifyScript and the first interpreter reach the checked RET
with ordered signature and public key slots, under the original
caller memory, witness emptiness and consensus word. -/
theorem flagMemory.unlock (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig [left, right]) (small : pk.length ≤ 10000) :
    ∃ array count ptr address t,
      UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
        (src + word sig.length) (flagRegisters flags) .unknown
        (flagMemory m empty sig pk) sig array count
        [(ptr, left.data), (address, right.data)] t := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨op, tail, rfl⟩ := List.exists_cons_of_ne_nil (show sig ≠ []
    from fun nil => by cases seq.nil_iff.mp nil)
  have e := KeyHash.entry seq (seq.pairLength.trans (by decide)) small (by simp)
  have allowed := flagRegisters.push flags
  have res := resources m empty flags (op :: tail) small
  obtain ⟨_, s, path, start⟩ :=
    reachUnlocking (r := flagRegisters flags) (f := .unknown) e.ctx e.warm rfl allowed.1
  obtain ⟨prog, env, nulls, apart, policy, initial⟩ :=
    res.unlockAdmitted e.ctx allowed.2.1 e.unlock e.sigBytes.1 e.sigBytes.2.1 e.sigBytes.2.2
      e.reader path start
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    exact ⟨e.sigObject.1, e.sigObject.2, e.unlock.object.1.storeField 1984 24 (by decide)⟩
  have supply : Supply s.mem 0 :=
    (Split.supply (sig := op :: tail) small).frame (fun _ safe => path.frame safe)
  have runtime := interpreterAt (data := src) (stop := src + word (op :: tail).length)
    supply start.1 (.inl rfl) rfl seq (by simp)
  have result := Eval.Payload.returns_sequence prog env nulls apart object
    (seq.pairLength.trans (by decide)) policy seq (by simp) runtime
  dsimp only at result
  rw [initial] at result
  obtain ⟨array, count, items, back, run, order, last, t, trace, retOp, step, done⟩ := result
  obtain ⟨⟨ptr, sig⟩, rest, rfl, sigEq, next⟩ := List.map_eq_cons_iff.mp order
  obtain ⟨⟨address, key⟩, lastItems, rfl, keyEq, nil⟩ := List.map_eq_cons_iff.mp next
  obtain rfl := List.map_eq_nil_iff.mp nil
  change sig = left.data at sigEq
  change key = right.data at keyEq
  subst sig key
  exact ⟨array, count, ptr, address, t, s, back, last, path, start, run, trace, retOp, step, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
