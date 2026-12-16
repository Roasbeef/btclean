import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSetup
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubScratch

/-!
  # Local writes at the first RV64 signing call

  The live slots include the two hash modes, the original destination
  and the preserved registers. Neither the receiver construction nor
  the version stores may alter any of them.

  Checked claims:
  * The callee area and the receiver are inside the private stack.
  * The original saved words, stack guard and masked mode survive.
  * The input-selection bit is read back from its actual slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {hash : List UInt8}

/-- Clearing and initializing the receiver stays below the signature checker. -/
theorem ready_writes (m : Memory) : PubWrites m (ready (clear m 13)) := by
  intro a n gap
  exact ready_read _ (gap.storeField 304 32 (by decide)) (gap.storeField 944 104 (by decide))

/-- All changes up to the first Write call stay below the caller. -/
theorem AtVersion.writes (h : AtVersion method s t) : PubWrites s.mem t.mem := by
  intro a n gap
  rw [h.mem, versionMem]
  exact ((gap.storeField 476 4 (by decide)).read_store _ _).trans
    (((gap.storeField 352 8 (by decide)).read_store _ _).trans (ready_writes s.mem a n gap))

/-- The link, saved registers, original mode and result pointer remain
in their entry slots despite the receiver and two local stores. -/
theorem AtVersion.saved (h : AtVersion method s t) (old : HashSaved r s.mem) :
    HashSaved r t.mem := by
  rw [h.mem]
  simpa (disch := exact away (by decide)) only [HashSaved, versionMem, store64,
    DisjointRead.read_store, ready_read] using old

/-- The low five method bits survive in the first slot, and the next
slot holds the exact ANYONECANPAY mask. -/
theorem AtVersion.modes (h : AtVersion method s t)
    (old : readLE s.mem (hashFrame + 8) 8 = word method.toNat &&& 31) :
    readLE t.mem (hashFrame + 8) 8 = word method.toNat &&& 31 ∧
    readLE t.mem (hashFrame + 16) 8 = mask method := by
  rw [h.mem, versionMem, DisjointRead.read_store (away (by decide)),
    DisjointRead.read_store (away (by decide)), ready_read _ (away (by decide))
      (away (by decide)), old, DisjointRead.read_store (away (by decide)), readLE_store64]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
