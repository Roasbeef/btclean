import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCall

/-!
  # Reading the actual size of the signature pattern

  The two storage paths produce different machine counts. Recover the
  exact count so that the later comparison uses the right location.

  Checked claims:
  * The builder sets the bias exactly when the encoded push exceeds 28 bytes.
  * The scan receives a nonempty pattern of at most 523 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {out : State}

variable [room : StackRoom (BitVec 64)]

/-- The prevector biases the count when the encoded pattern exceeds
the inline capacity. -/
def patternCount (n : Nat) : Nat := if n ≤ 28 then n else n + 29

/-- Inline storage lies inside the object. The first external buffer
starts at the fresh address supplied by the allocator. -/
def patternData (n : Nat) : Word := if n ≤ 28 then pushObject else signatureBuffer

/-- The stored count, base address and external pointer all agree with
the actual length of the encoded push in this memory. -/
def PatternAt (m : Memory) (data : Word) (n : Nat) : Prop :=
  0 < n ∧ n ≤ 523 ∧ readLE m (pushObject + 28) 4 = word (patternCount n) ∧
    data = patternData n ∧ (28 < n → readLE m pushObject 8 = signatureBuffer)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The count is always the true encoded size plus the bias only for
the allocated case. The actual header cannot represent an empty pattern. -/
theorem ScriptPush.pattern {ctx : LoopFrame}
    (h : ScriptPush script signature key ptr address array data t b out ctx)
    (bound : signature.length ≤ 520) :
    PatternAt out.mem data (Script.pushEncoding signature).length := by
  have total := Spend.signatureTotal bound
  have split := Spend.signatureGrowth bound
  refine ⟨?_, total, ?_⟩
  · rw [Spend.signaturePush_length bound]
    split_ifs <;> omega
  obtain ⟨_, _, _, _, _, _, _, _, cases⟩ := h.path
  unfold patternCount patternData
  rcases cases with ⟨short, loc, _, _, written⟩ | ⟨long, loc, _⟩
  · have le : (Script.pushEncoding signature).length ≤ 28 := by omega
    rw [ite_eq_left le, ite_eq_left le]
    refine ⟨?_, loc, by omega⟩
    have gap : DisjointRead (pushObject + 1) 27 (pushObject + 28) 4 := away (by decide)
    have apart : DisjointRead (pushObject + 1) signature.length (pushObject + 28) 4 := by
      simpa using gap.storeField 0 signature.length (by omega)
    rw [written.count apart (by omega), Spend.signaturePush bound, List.length_append,
      Spend.signatureHeader_length bound, ite_eq_left (by omega)]
  have gt := split.mpr long
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases h.pushed.object with inline | external
  · exact (Nat.not_le.mpr gt inline.2.1).elim
  exact ⟨external.1, loc, fun _ => external.2.trans loc⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
