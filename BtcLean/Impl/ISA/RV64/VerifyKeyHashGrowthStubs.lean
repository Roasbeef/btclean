import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthRequest
import BtcLean.Impl.ISA.RV64.VerifyScriptImage

/-!
  # The RV64 signature growth library calls

  Core uses different stubs for the allocation and for the copy of the
  existing header. Both load an installed pointer from the pinned slot.

  Checked claims:
  * The helper reaches malloc and memcpy without losing any call argument.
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
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked malloc stub loads its own resolved slot and jumps
to the service with all call arguments intact. -/
theorem ImageAt.malloc (h : ImageAt hash m) (size : hash.length = 20)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MallocPLTBase, r, m⟩
      (AtGrowthStub 0x5500 r m) :=
  h.toScript.malloc (keyHashSmall size) r

/-- The linked memcpy stub loads its own resolved slot and jumps
to the service with all call arguments intact. -/
theorem ImageAt.memcpy (h : ImageAt hash m) (size : hash.length = 20)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MemcpyPLTBase, r, m⟩
      (AtGrowthStub 0x5700 r m) :=
  h.toScript.memcpy (keyHashSmall size) r

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
