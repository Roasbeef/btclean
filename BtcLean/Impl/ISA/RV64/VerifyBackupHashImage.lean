import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedEntry
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagEntry

/-!
  # Recovering the RV64 transaction under a witness header

  The static image at the hash call still contains the caller's transaction.
  The installed witness cursor and the loader's script page are disjoint
  from the selected transaction and checker fields.

  Checked claims:
  * The caller's region survives both installations and the checked trace.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word}

variable {empty : Bool}

/-- Every transaction and checker byte agrees with the original caller
through both the witness installation and the protected static image. -/
theorem keepsInstalled
    (h : KeyHash.ImageAt (supplied := ⟨Core.SequenceWitness.install m empty⟩) hash heap)
    (size : hash.length = 20) : Tokenizer.Keeps Core.Legacy.region m heap := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  intro a inside
  have fixed : KeyHash.staticByte a := by
    unfold Core.Legacy.region at inside
    unfold KeyHash.staticByte
    omega
  have prior := Core.Legacy.Loader.keeps (fallback := Core.SequenceWitness.install m empty)
    (sig := []) (legacySpace small) a inside
  have page : ¬(a - 0x2000).toNat < 4096 := by
    unfold Core.Legacy.region at inside
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  rw [Core.Legacy.Loader.memory, Core.SplitScript.install, ite_eq_right page] at prior
  have gap : DisjointRead Core.SequenceWitness.address 24 a 1 := by
    apply Core.SequenceWitness.apart
    unfold Core.Legacy.region at inside
    omega
  have same := (Core.SequenceWitness.frame m empty).byte gap (by decide : 0 < 1)
  exact (h a fixed).trans (prior.trans (by simpa [word] using same))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
