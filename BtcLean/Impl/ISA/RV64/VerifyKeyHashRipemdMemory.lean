import BtcLean.Impl.ISA.Core.RipemdState
import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdReturn

/-!
  # The RV64 Core RIPEMD-160 constructor frame

  The constructor uses a 32-byte frame below the interpreter.
  The guard save and link save lie outside the receiver.

  Checked claims:
  * The saved guard and its source agree after initialization.
  * The five words and count establish the shared RIPEMD-160 state.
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

/-- The constructor saves a guard and writes the initial hash. -/
def enteredRipemd (m : Memory) : Memory :=
  ripemdWords (store64 m (child sp + -24) 0xc0ffee) ripemdReceiver

/-- The link save and count reset complete the constructor stores. -/
def constructedRipemd (m : Memory) : Memory :=
  finishRipemd (enteredRipemd m) (coreRV64EvalScriptBase + 13052)

/-- The callee can reload the same guard from its frame and the
original source after all five state words have been installed. -/
theorem enteredRipemd_guard (value : readLE m 0x6028 8 = 0xc0ffee) :
    readLE (enteredRipemd m) (child sp + -24) 8 = readLE (enteredRipemd m) 0x6028 8 := by
  have frame := ripemdWords_frame (store64 m (child sp + -24) 0xc0ffee) ripemdReceiver
  rw [enteredRipemd, frame _ _ (away (by decide)), frame _ _ (away (by decide)),
    readLE_store64, DisjointRead.read_store (away (by decide)), value]

/-- At return, every initial word and the empty input count match
the shared RIPEMD-160 context predicate. -/
theorem constructedRipemd_initial (m : Memory) :
    Core.Ripemd.Initial (constructedRipemd m) ripemdReceiver := by
  constructor
  · intro i
    have fit : 4 * i.val + 4 ≤ 20 := by omega
    have count : DisjointRead (child sp + 1240) 8 ripemdReceiver 20 := away (by decide)
    have link : DisjointRead (child sp + -8) 8 ripemdReceiver 20 := away (by decide)
    have same : readLE (constructedRipemd m) (ripemdReceiver + word (4 * i.val)) 4 =
        readLE (enteredRipemd m) (ripemdReceiver + word (4 * i.val)) 4 :=
      ((count.field _ _ fit).read_store _ _).trans ((link.field _ _ fit).read_store _ _)
    rw [same]
    exact ripemdWords_read _ _ _
  exact readLE_store64 ..

/-- Only the constructor stack frame and the supplied receiver
can change across the call. -/
theorem constructedRipemd_read (m : Memory) {a : Word} {n : Nat}
    (callee : DisjointRead (child sp + -32) 32 a n)
    (ctx : DisjointRead ripemdReceiver 96 a n) :
    readLE (constructedRipemd m) a n = readLE m a n := by
  have small : DisjointRead ripemdReceiver 20 a n := fun i h => (Nat.le_trans (by decide) (ctx i h))
  exact ((ctx.storeField 88 8 (by decide)).read_store _ _).trans
    (((callee.storeField 24 8 (by decide)).read_store _ _).trans
      ((ripemdWords_frame _ _ _ _ small).trans
        ((callee.storeField 8 8 (by decide)).read_store _ _)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
