import BtcLean.Crypto.Sha256
import BtcLean.Impl.ISA.Initial

/-!
  # The initial Core SHA-256 context on both architectures

  Both constructors install eight little-endian 32-bit chaining
  words and a 64-bit count. A count of zero means no buffered
  input, so unused block bytes need no initial value.

  Checked claims:
  * Writes outside the receiver preserve the initial state.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)

/-- The receiver holds the eight specification words and a
zero count. None of its block storage is yet in use. -/
def Initial (m : Memory) (ctx : Word) : Prop :=
  (∀ i : Fin 8, (readLE m (ctx + word (4 * i.val)) 4).truncate 32 =
    (Sha256.initialHash[i.val]'i.isLt).toBitVec) ∧ readLE m (ctx + 96) 8 = 0

/-- The eight initial words and zero byte count survive any
framed write disjoint from the 104-byte context. -/
theorem Initial.after {m heap : Memory} {ctx base : Word} {size : Nat}
    (init : Initial m ctx) (frame : Scan.Framed m heap base size)
    (gap : DisjointRead base size ctx 104) : Initial heap ctx := by
  refine ⟨fun i => ?_, (frame _ _ (gap.field 96 8 (by decide))).trans init.2⟩
  exact (congrArg (BitVec.truncate 32) (frame _ _ (gap.field (4 * i.val) 4 (by omega)))).trans
    (init.1 i)

end BtcLean.Impl.ISA.Core.Sha
