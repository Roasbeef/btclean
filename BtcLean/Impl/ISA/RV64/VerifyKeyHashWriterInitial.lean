import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterClear

/-!
  # The initialized signing receiver in RV64 Core

  SignatureHash stores the receiver immediately below its canary.
  The constructor uses a separate frame below the hash routine.

  Checked claims:
  * The saved guard and the process guard agree at the final test.
  * The constructor establishes all eight initial hash words and a
    zero count, preserving reads outside the two local regions.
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

/-- The SHA constructor allocates 32 bytes below the signing stack pointer. -/
def base : Word := hashFrame + -32

/-- The guard and the initial chaining words are in place before the last two stores. -/
def started (m : Memory) : Memory :=
  shaWords (store64 m (base + 8) 0xc0ffee) context

/-- The constructor saves the actual return address and clears the count. -/
def ready (m : Memory) : Memory :=
  shaClose (started m) base context (coreRV64SignatureHashBase + 228)

/-- Installing all eight words leaves both copies of the guard equal. -/
theorem started_guard (value : readLE m 0x6028 8 = 0xc0ffee) :
    readLE (started m) (base + 8) 8 = readLE (started m) 0x6028 8 := by
  have frame := shaWords_frame (store64 m (base + 8) 0xc0ffee) context
  rw [started, frame _ _ (away (by decide)), frame _ _ (away (by decide)),
    readLE_store64, DisjointRead.read_store (away (by decide)), value]

/-- The initialized receiver represents the empty SHA-256 message. -/
theorem ready_initial (m : Memory) : Core.Sha.Initial (ready m) context := by
  constructor
  · intro i
    have fit : 4 * i.val + 4 ≤ 32 := by omega
    have count : DisjointRead (context + 96) 8 context 32 := away (by decide)
    have link : DisjointRead (base + 24) 8 context 32 := away (by decide)
    have same : readLE (ready m) (context + word (4 * i.val)) 4 =
        readLE (started m) (context + word (4 * i.val)) 4 :=
      ((count.field _ _ fit).read_store _ _).trans ((link.field _ _ fit).read_store _ _)
    rw [same]
    exact shaWords_read _ _ _
  exact readLE_store64 ..

/-- Outside the receiver and the 32-byte constructor frame every read
keeps its value from before the clearing stores. -/
theorem ready_read (m : Memory) {a : Word} {n : Nat}
    (callee : DisjointRead base 32 a n) (ctx : DisjointRead context 104 a n) :
    readLE (ready (clear m 13)) a n = readLE m a n := by
  have small : DisjointRead context 32 a n := fun i h => Nat.le_trans (by decide) (ctx i h)
  exact ((ctx.storeField 96 8 (by decide)).read_store _ _).trans
    (((callee.storeField 24 8 (by decide)).read_store _ _).trans
      ((shaWords_frame _ _ _ _ small).trans (((callee.storeField 8 8 (by decide)).read_store
        _ _).trans (clear_frame m _ _ ctx))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
