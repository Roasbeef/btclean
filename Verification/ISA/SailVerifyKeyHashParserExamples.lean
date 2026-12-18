import SailVerifyKeyHashParserCases

/-!
  # The four paired long-signature returns

  Checked claims:
  * All four callers observe their selected digest, Boolean
    and status. The order scalar reaches verification with a
    reset pair. The bad length takes the earlier parser exit.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Spend.LegacyHashExample
open Core.SecpParse (pointBytes pairBytes faithful_example)

/-- A measured signature execution with a concrete faithful
encoding restores the public caller and returns the stated bit
and status on the same path as the digest readback. -/
def Caller (f : Fixture) (method : UInt8) (ok : Bool) (value : Word) (status : BitVec 32) : Prop :=
  ∃ x final,
    Execution pointBytes pairBytes f.tx 2 f.coin f.input f.hash f.signature f.key
      method ok x final ∧
    ShaReply.argument x.mem (x.regs 10) 32 =
      (Script.Sighash.legacy (Spend.keyHashCode f.hash f.signature.data) f.tx 2
        method.toUInt32).bytes ∧
    final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
    final.regs 10 = value ∧ (readLE final.mem 0x4000 4).truncate 32 = status

/-- One consistent choice of replies gives the paired result
for the selected input under the concrete encoding. -/
theorem Example.caller {f : Fixture} {method : UInt8} {ok : Bool} (run : Example f method ok) :
    Caller f method ok (if ok then 1 else 0) (if ok then 0 else 2) :=
  (run.2 _ _ faithful_example).witness

/-- The two passing and two failing examples return the actual
public Booleans and status words through the same checker. -/
theorem returns :
    Caller laxAll 1 true 1 0 ∧ Caller laxSingle 0x83 true 1 0 ∧
    Caller laxOrder 1 false 0 2 ∧ Caller laxMalformed 0x83 false 0 2 :=
  ⟨examples.1.caller, examples.2.1.caller, examples.2.2.1.caller, examples.2.2.2.caller⟩

/-- Overflow produces a zero pair and enters verification. A bad
length fails parsing before verification. Both paths reject. -/
theorem failureBranches :
    Der.parseLax laxOrder.signature.data.dropLast = some (0, 0) ∧
    Public pointBytes pairBytes laxOrder.tx 2 laxOrder.coin laxOrder.input
      laxOrder.hash laxOrder.signature laxOrder.key 1 false ∧
    Der.parseLax laxMalformed.signature.data.dropLast = none ∧
    Rejected pointBytes laxMalformed.tx 2 laxMalformed.coin laxMalformed.input
      laxMalformed.hash laxMalformed.signature laxMalformed.key 0x83 := by
  obtain ⟨order, bad⟩ := lax_parses.2.2
  obtain ⟨long, short⟩ := examples.2.2
  have a := long.2 _ _ faithful_example
  have b := short.2 _ _ faithful_example
  rw [Outcome, ite_eq_left ⟨long.1.2.2.2.1, by rw [order]; rfl⟩] at a
  rw [Outcome, ite_eq_right (fun h => by have none := h.2; rw [bad] at none; cases none)] at b
  exact ⟨order, a, bad, b.2⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.Example.caller
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.returns
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.failureBranches

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
