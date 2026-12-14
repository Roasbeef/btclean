import BtcLean.Impl.ISA.Core.ShaState
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaReturn

/-!
  # RV64 Core constructor memory

  The constructor uses a 32-byte frame below the interpreter.
  The guard save and link save lie outside the receiver.

  Checked claims:
  * The saved guard and its source agree after initialization.
  * The eight words and count establish the shared SHA-256 state.
  * All reads outside the frame and context retain their value.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

/-- The interpreter's SHA-256 receiver is a local at offset 1352. -/
def receiver : Word := child sp + 1352

/-- The constructor saves a guard and writes the initial hash. -/
def entered (m : Memory) : Memory :=
  shaWords (store64 m (child sp + -24) 0xc0ffee) receiver

/-- The link save and count reset complete the constructor stores. -/
def constructed (m : Memory) : Memory := finishSha (entered m) (coreRV64EvalScriptBase + 13000)

/-- The callee can reload the same guard from its frame and the
original source after all eight state words have been installed. -/
theorem entered_guard (value : readLE m 0x6028 8 = 0xc0ffee) :
    readLE (entered m) (child sp + -24) 8 = readLE (entered m) 0x6028 8 := by
  have frame := shaWords_frame (store64 m (child sp + -24) 0xc0ffee) receiver
  rw [entered, frame _ _ (away (by decide)), frame _ _ (away (by decide)),
    readLE_store64, DisjointRead.read_store (away (by decide)), value]

/-- At return, every initial word and the empty input count match
the shared SHA-256 context predicate. -/
theorem constructed_initial (m : Memory) : Core.Sha.Initial (constructed m) receiver := by
  constructor
  · intro i
    have fit : 4 * i.val + 4 ≤ 32 := by omega
    have count : DisjointRead (child sp + 1448) 8 receiver 32 := away (by decide)
    have link : DisjointRead (child sp + -8) 8 receiver 32 := away (by decide)
    have same : readLE (constructed m) (receiver + word (4 * i.val)) 4 =
        readLE (entered m) (receiver + word (4 * i.val)) 4 :=
      ((count.field _ _ fit).read_store _ _).trans ((link.field _ _ fit).read_store _ _)
    rw [same]
    exact shaWords_read _ _ _
  exact readLE_store64 ..

/-- Only the constructor stack frame and the supplied receiver
can change across the call. -/
theorem constructed_read (m : Memory) {a : Word} {n : Nat}
    (callee : DisjointRead (child sp + -32) 32 a n)
    (ctx : DisjointRead receiver 104 a n) :
    readLE (constructed m) a n = readLE m a n := by
  have small : DisjointRead receiver 32 a n := fun i h => (Nat.le_trans (by decide) (ctx i h))
  exact ((ctx.storeField 96 8 (by decide)).read_store _ _).trans
    (((callee.storeField 24 8 (by decide)).read_store _ _).trans
      ((shaWords_frame _ _ _ _ small).trans ((callee.storeField 8 8 (by decide)).read_store _ _)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
