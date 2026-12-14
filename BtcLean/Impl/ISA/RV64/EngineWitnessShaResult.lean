import BtcLean.Impl.ISA.RV64.EngineWitnessShaAnswer

/-!
  # The concrete RV64 SHA-256 reply at Hash160 +128

  The checked trace ends at the SHA-256 primitive and takes one
  explicit service edge. The service is computed from the original
  register arguments and input memory. No instruction in the linked
  SHA-256 implementation is treated as a proof of that contract.

  Checked claims:
  * For any permitted scratch contents and selected key,
    the service returns all 32 bytes of Lean SHA-256 on that key.
  * The engine, both scriptSig items, saved input pointer, allocated
    result buffer and initialized stack output remain available.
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

/-- The live caller resumes at Hash160 +128 with both original items
and a complete SHA-256 digest. Its own output remains to be filled. -/
def AfterSha (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u back : State) : Prop :=
  ShaAnswer key u back ∧ HashLive m back.mem sig signature key ∧
  readLE back.mem (hashBase old + 168) 8 = u.regs 10 ∧
  readLE back.mem (hashBase old + 240) 8 = window 4 ∧
  ∀ j : Nat, j < 20 → back.mem (hashBase old + 144 + word j) = 0

/-- An arbitrary permitted SHA response preserves both original stack
entries, the saved input pointer and the caller's output storage. -/
theorem ShaAt.finish (run : ShaAt m i sig h signature key u)
    (response : ShaReturned u back) : AfterSha m sig signature key u back := by
  obtain ⟨_, _, call⟩ := run.1
  have answer := run.answer response
  have kept := run.2.1.afterStack (by decide) (by decide) answer.effect
  have same (a : Word) (gap : 0x7000 + (shaScratch + 64) ≤ a.toNat) (fit : a.toNat + 8 ≤ 2^64) :=
    answer.effect _ _ (separate (by decide) fit (.inl gap))
  have area : DisjointRead 0x7000 (shaScratch + 64) (hashBase old + 144) 20 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨answer, kept, (same _ (by decide) (by decide)).trans call.spill,
    (same _ (by decide) (by decide)).trans call.result,
    fun j hj => (answer.effect.byte area hj).trans (call.cleared j hj)⟩

/-- The same selected caller admits every choice of callee scratch
with the same digest at the reached return address. -/
def ShaResultIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ scratch, ∃ back, shaReply scratch u = some back ∧ AfterSha m sig signature key u back

/-- The same checkpoint in the original zero-filled caller. -/
def ShaResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ShaResultIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- For any selected input with two nonempty pushes, the reached
Sum256 service returns the exact digest of the second push. -/
theorem sha256ReplyIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ShaResultIn initial i sig h signature key := by
  obtain ⟨u, run⟩ := sha256In valid fit unlock size ok
  have req := run.request
  refine ⟨u, run, req, ?_⟩
  intro scratch
  obtain ⟨back, yes, answer⟩ := req.serve scratch
  exact ⟨back, yes, run.finish answer⟩

/-- The original caller specializes this path to its initial memory. -/
theorem sha256Reply (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ShaResult i count sig h signature key :=
  sha256ReplyIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
