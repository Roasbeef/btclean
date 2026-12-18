import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagMemory

/-!
  # RV64 VerifyScript arguments under consensus flags

  Each client word can vary independently of the script data. The
  witness header contains just the two observed cursor values and
  its capacity end.

  Checked claims:
  * The original scripts, checker and transaction remain available.
  * The selected witness view is readable and the word has no policy bits.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded parts)
open EngineWitness (Segment)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {m : Memory} {empty : Bool}
  {r : Nat → Word} {s t u v : State} {tokens : List Script.Token}

/-- Both scripts, the checker object and its code share the same
initial image as the witness header, and the transaction bytes
are unchanged by loading the header and the scripts. -/
theorem entry (m : Memory) (empty : Bool) (flags : Flags)
    (short : sig.length ≤ 3840) (small : pk.length ≤ 10000) :
    let r := registers flags
    Core.Legacy.Loader.Entry (initial m empty sig pk) m sig pk (r 10) (r 11) (r 14)
      (coreRV64TransactionCheckerVTableBase + 16) coreRV64CheckECDSASignatureBase
      0x64ed34 coreRV64CheckECDSASignature := by
  have old := legacyEntry (fallback := Core.SequenceWitness.install m empty) short small
  refine ⟨?_, old.sigStorage, old.sigBytes, old.pkStorage, old.pkBytes,
    old.argument, old.table, old.method, old.verify, old.mapped⟩
  intro a inside
  have gap : DisjointRead Core.SequenceWitness.address 24 a 1 := by
    apply Core.SequenceWitness.apart
    unfold Core.Legacy.region at inside
    omega
  have same := (Core.SequenceWitness.frame m empty).byte gap (by decide : 0 < 1)
  exact (old.keep a inside).trans (by simpa [word] using same)

/-- The word in a3 carries the P2SH and WITNESS bits, and no
SIGPUSHONLY, MINIMALDATA or CLEANSTACK policy bits. -/
theorem masks (f : Flags) :
    let r := registers f
    r 13 = (Spend.coreFlagWord f).zeroExtend 64 ∧
    r 13 &&& 32 = 0 ∧ r 13 &&& 64 = 0 ∧ r 13 &&& 256 = 0 ∧
    r 13 &&& 1 = (if f.p2sh then 1 else 0) ∧
    r 13 &&& 2048 = (if f.witness then 2048 else 0) := by
  cases f
  decide +revert +kernel

/-- The witness argument is nonnull, protected by the allocation
contract and readable in the same memory as the checked entry. -/
theorem witness (m : Memory) (empty : Bool) (flags : Flags)
    (sig : List UInt8) (small : pk.length ≤ 10000) :
    let r := registers flags
    r 12 = Core.SequenceWitness.address ∧ r 12 ≠ 0 ∧
      Protected live sp low (r 15) (selected 0 r) 16 ∧
      WitnessView permissions (initial m empty sig pk) (selected 0 r) empty := by
  change (0x4900 : Word) = _ ∧ (0x4900 : Word) ≠ 0 ∧
    Protected live sp low (regs 15) 0x4900 16 ∧
    WitnessView permissions (initial m empty sig pk) 0x4900 empty
  exact ⟨rfl, by decide, ⟨kept (by decide), away (by decide),
    VerifySequenceFixture.outside (by decide)⟩, VerifySequenceFixture.readable (by decide),
    by decide, (cursors m empty sig small).1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
