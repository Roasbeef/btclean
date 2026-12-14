import BtcLean.Impl.ISA.X86.EngineWitnessEqualVerified
import BtcLean.Impl.ISA.X86.ExecuteEqualLeave

/-!
  # What the x86-64 EQUALVERIFY handler preserves

  Checked claims:
  * Both branches retain the dispatch and outer frames.
  * All engine reads other than the main depth agree with the
    charged handler entry. The TLS base is unchanged.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- Only a depth store in the engine and private stack writes may
affect earlier memory below the shared stack array. -/
def EqualKept (m heap : Memory) : Prop :=
  ∀ x n, RV64.Span (prior 2) x n → DisjointRead 0x7000 ((child old).toNat - 0x7000) x n →
    DisjointRead (window 0 + 296) 8 x n → readLE heap x n = readLE m x n

/-- Comparison, Boolean publication and pop, and either handler
return preserve both caller frames above the private stack. -/
theorem VerifiedEqual.higher (done : VerifiedEqual m sig h signature key u y left right)
    (test : TestedEqual m sig h signature key s t v u) : EqualKept s.mem y.mem := by
  obtain ⟨⟨seen, _⟩, ⟨e, post, enc, store, exit⟩, _⟩ := test.result
  obtain ⟨_, _, _, _, _, _, _, _, after, _⟩ := test.bit
  obtain ⟨_, _, _, _, _, _, _, _, same, _⟩ := exit
  intro x n held gap depth
  have room {j k : Nat} (hj : j ≤ 6) (lo : (window 2).toNat ≤ (window j).toNat)
      (small : k ≤ 0x10000) : Allocated permissions (prior 2) old (window j) k :=
    allocate (fun _ h => lt_of_lt_of_le h lo) hj small
  have box := (room (j := 5) (k := 24) (by decide) (by decide) (by decide)).apart held
  have msg := (room (j := 6) (k := 21) (by decide) (by decide) (by decide)).apart held
  have arr := (room (j := 2) (k := 72) (by decide) (by decide) (by decide)).apart held
  have frame : DisjointRead equalFrame 512 x n :=
    gap.storeField (equalFrame.toNat - 0x7000) 512 (by decide)
  have scratch : DisjointRead 0x7000 verifySpan x n := gap.storeField 0 verifySpan (by decide)
  have lo := held.mono (fun _ h => lt_of_lt_of_le h
    (by decide : (window 2).toNat ≤ (window 6).toNat))
  rw [done.result.writes _ _ scratch box msg, after, verifiedMemory_read _ frame depth, same,
    store.readAt depth (arr.storeField 48 24 (by decide)), enc.mem,
    boolHeap_keep _ _ lo (frame.storeField 288 8 (by decide)), seen.keep frame depth]

/-- The caller's TLS base survives all three nested handlers. -/
theorem VerifiedEqual.tls (done : VerifiedEqual m sig h signature key u y left right)
    (test : TestedEqual m sig h signature key s t v u) : y.fsBase = s.fsBase := by
  obtain ⟨⟨seen, _⟩, ⟨e, post, enc, store, exit⟩, _⟩ := test.result
  obtain ⟨_, _, _, _, _, compared, _⟩ := seen
  obtain ⟨_, _, _, _, _, stored, _⟩ := store
  obtain ⟨_, _, _, _, _, back, _⟩ := exit
  obtain ⟨_, _, _, _, _, popped, _⟩ := test.bit
  obtain ⟨_, _, _, _, returned, _⟩ := done.result.returned
  rw [returned, popped, back, stored, enc.thread.2, compared]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
