import SailVerifySuffixFour
import BtcLean.Impl.ISA.Spend.SplitBoundary

/-!
  # A truncated PUSHDATA4 after a full stack of successful pushes

  The first 998 direct pushes precede a 520-byte PUSHDATA2 and a
  one-byte PUSHDATA1. The final PUSHDATA4 requests 7,474 bytes with
  7,473 left. Reducing the declared size by one makes it readable.

  Checked claims:
  * The selected script fills the entire 10,000-byte buffer.
  * Exactly 1,000 complete pushes precede the truncated payload.
  * Both checked Go returns and both Core statuses report the error
    for every flag set. The RV64 Core result pairs with Sail.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SuffixBoundary

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script (Token)
open Spend.SplitBoundary
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

private def pk := Script.payToPubKeyHashScript (List.replicate 20 0)

private theorem pkFits : pk.length ≤ 10000 := by decide +kernel

private def block (sig : List UInt8) (fits : sig.length ≤ 10000) : BtcLean.Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[tx sig fits], by change 1 < 2 ^ 64; decide⟩⟩

private def direct : Nat → List UInt8 → List UInt8
  | 0, more => more
  | n + 1, more => 1 :: 0 :: direct n more

private def short := (78 : UInt8) :: 50 :: 29 :: 0 :: 0 :: List.replicate 7473 2

private def finalPushes :=
  (77 : UInt8) :: 8 :: 2 :: (List.replicate 520 1 ++ 76 :: 1 :: 7 :: short)

/-- Exactly 1,000 pushes of positive data precede the truncated suffix. -/
def sig := direct 998 finalPushes

private theorem readDirect (n : Nat) (more : List UInt8) :
    Token.readAll (direct n more) =
      List.replicate n (⟨1, [0]⟩ : Token) ++ Token.readAll more := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have read : Token.read 1 (0 :: direct n more) = some (⟨1, [0]⟩, direct n more) := by
      simp [Token.read, Token.directPushLength, Token.lengthFieldSize,
        Serialize.decodeBitVecLE]
    rw [direct, Token.readAll_of_read_some read, ih, List.replicate_succ, List.cons_append]

private theorem finalReads :
    Token.readAll finalPushes = [⟨77, List.replicate 520 1⟩, ⟨76, [7]⟩] := by
  have wide : Token.read 77 (8 :: 2 :: (List.replicate 520 1 ++ 76 :: 1 :: 7 :: short)) =
      some (⟨77, List.replicate 520 1⟩, 76 :: 1 :: 7 :: short) := by decide +kernel
  have small : Token.read 76 (1 :: 7 :: short) = some (⟨76, [7]⟩, short) := by decide +kernel
  have fail : Token.read 78 (50 :: 29 :: 0 :: 0 :: List.replicate 7473 2) = none := by
    decide +kernel
  rw [finalPushes, Token.readAll_of_read_some wide, Token.readAll_of_read_some small,
    short, Token.readAll_of_read_none fail]

/-- Reducing only the final declared length by one consumes the entire payload. -/
theorem repaired :
    Token.read 78 (49 :: 29 :: 0 :: 0 :: List.replicate 7473 2) =
      some (⟨78, List.replicate 7473 2⟩, []) := by decide +kernel

/-- The selected script reaches the size and stack limits simultaneously. -/
theorem limits : sig.length = 10000 ∧ (Token.readAll sig).length = 1000 ∧
    (∀ t ∈ Token.readAll sig, 0 < t.data.length ∧ t.data.length ≤ 520) ∧
    ¬ Spend.Parses sig := by
  have size : sig.length = 10000 := by decide +kernel
  refine ⟨size, ?_, ?_, ?_⟩
  · rw [sig, readDirect, finalReads, List.length_append, List.length_replicate]
    decide
  · intro t h
    rw [sig, readDirect, finalReads] at h
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨_, rfl⟩ | rfl | rfl <;> decide +kernel
  rw [Spend.Parses, size, sig, readDirect, finalReads]
  decide +kernel

private theorem fits : sig.length ≤ 10000 := limits.1.le

private theorem weight : (block sig fits).WeightWithinLimit := by decide +kernel

/-- At both the script and depth limits, the four checked returns
reject the third input with Go error 27 and Core status 15. The
paired Sail return reaches that same RV64 Core state. -/
theorem reject (mr mx : Memory) (flags : Script.Flags) :
    Script.scriptCheck flags (coins pk pkFits) 2 (tx sig fits) = false ∧
      ∃ rv x rc xc, Spend.Malformed.SuffixObserved mr mx flags (tx sig fits) 2
        (input sig fits) (coin pk pkFits) rv x rc xc ∧
        FullSuffix.Paired flags (tx sig fits) 2 (input sig fits) (coin pk pkFits) rc ∧
        readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 ∧
        (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
        (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  obtain ⟨_, depth, bounds, malformed⟩ := limits
  have pos : 1 ≤ (Token.readAll sig).length := by omega
  obtain ⟨no, rv, x, rc, xc, run, paired, _⟩ :=
    FullSuffix.agree_four_of_weight (tx := tx sig fits) (i := 2) (input := input sig fits)
      (coins := coins pk pkFits) (coin := coin pk pkFits) mr mx flags weight (.head _)
      rfl rfl rfl fits pkFits pos depth.le bounds malformed (by decide +kernel)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, re, xe, _, _, rs, xs⟩ := run.readbacks
  exact ⟨no, rv, x, rc, xc, run, paired, re, xe, rs, xs⟩

set_option linter.hashCommand false in
#assert_axioms repaired
set_option linter.hashCommand false in
#assert_axioms limits
set_option linter.hashCommand false in
#assert_axioms reject

end BtcLean.Impl.ISA.RV64.SailCheck.SuffixBoundary
