import SailVerifyFullTruncated
import BtcLean.Impl.ISA.Spend.SplitBoundary

/-!
  # Two selected transactions beyond the old scriptSig page

  The transaction contains three inputs. Only the third carries the
  incomplete payload. Check the first extra byte and the last allowed
  byte with the same four terminal states used in the agreement proof.

  Checked claims:
  * Both selected transactions satisfy the block weight bound.
  * A four-byte length one greater than the remaining payload gives
    Go code 27 and Core status 15 for every flag set.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.FullBoundary

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend.SplitBoundary
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

private def pk := Script.payToPubKeyHashScript (List.replicate 20 0)

private theorem pkFits : pk.length ≤ 10000 := by decide +kernel

private def block (sig : List UInt8) (fits : sig.length ≤ 10000) : BtcLean.Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[tx sig fits], by change 1 < 2 ^ 64; decide⟩⟩

/-- A selected bounded block produces the four errors for every flag set. -/
def Checked (sig : List UInt8) (size : Nat) : Prop :=
  sig.length = size ∧ ∃ fits : sig.length ≤ 10000, (block sig fits).WeightWithinLimit ∧
    ∀ (mr mx : Memory) (flags : Script.Flags),
      Script.scriptCheck flags (coins pk pkFits) 2 (tx sig fits) = false ∧
      ∃ rv x rc xc, Spend.Malformed.FourObserved mr mx flags (tx sig fits) 2
        (input sig fits) (coin pk pkFits) rv x rc xc ∧
        FullTruncated.Paired flags (tx sig fits) 2 (input sig fits) (coin pk pkFits) rc ∧
        readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 ∧
        (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
        (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15

private theorem probe (tail : List UInt8) (size : Nat) (width : tail.length + 1 = size)
    (fits : (78 :: tail).length ≤ 10000) (weight : (block (78 :: tail) fits).WeightWithinLimit)
    (failed : Script.Token.read 78 tail = none) : Checked (78 :: tail) size := by
  let sig := 78 :: tail
  refine ⟨width, fits, weight, ?_⟩
  intro mr mx flags
  obtain ⟨no, rv, x, rc, xc, run, paired, _⟩ :=
    FullTruncated.agree_four_of_weight (tx := tx sig fits) (i := 2) (input := input sig fits)
      (coins := coins pk pkFits) (coin := coin pk pkFits) (op := 78) (tail := tail) mr mx
      flags weight (.head _) rfl rfl rfl rfl fits failed pkFits (by decide +kernel)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, re, xe, _, _, rs, xs⟩ := run.readbacks
  exact ⟨no, rv, x, rc, xc, run, paired, re, xe, rs, xs⟩

/-- The first length beyond the original page has 3,836 bytes of
a requested 3,837. All four callers reject. -/
theorem beyond : Checked (78 :: 253 :: 14 :: 0 :: 0 :: List.replicate 3836 1) 3841 :=
  probe _ _ (by simp only [List.length_cons, List.length_replicate])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At the consensus limit, only 9,995 of the requested 9,996 bytes
remain. Both clients report their original errors on both processors. -/
theorem limit : Checked (78 :: 12 :: 39 :: 0 :: 0 :: List.replicate 9995 1) 10000 :=
  probe _ _ (by simp only [List.length_cons, List.length_replicate])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option linter.hashCommand false in
#assert_axioms beyond
set_option linter.hashCommand false in
#assert_axioms limit

end BtcLean.Impl.ISA.RV64.SailCheck.FullBoundary
