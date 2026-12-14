import BtcLean.Crypto.Ripemd160
import BtcLean.Impl.ISA.Initial

/-!
  # The initial Core RIPEMD-160 context on both architectures

  Both constructors install five little-endian 32-bit chaining
  words and a 64-bit count. A count of zero means no buffered
  input. Core puts a single count after the block buffer.

  Checked claims:
  * A disjoint write preserves both zero and nonzero counts.
-/

namespace BtcLean.Impl.ISA.Core.Ripemd

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)

/-- The receiver holds the five specification words and a
total number of bytes written before the first compression. -/
def StateAt (m : Memory) (ctx count : Word) : Prop :=
  (∀ i : Fin 5, (readLE m (ctx + word (4 * i.val)) 4).truncate 32 =
    (Ripemd160.initialHash[i.val]'i.isLt).toBitVec) ∧ readLE m (ctx + 88) 8 = count

/-- A new receiver has no pending message bytes. -/
def Initial (m : Memory) (ctx : Word) : Prop := StateAt m ctx 0

/-- The five initial words and the byte count survive any
framed write disjoint from the 96-byte context. -/
theorem StateAt.after {m heap : Memory} {ctx base count : Word} {size : Nat}
    (init : StateAt m ctx count) (frame : Scan.Framed m heap base size)
    (gap : DisjointRead base size ctx 96) : StateAt heap ctx count := by
  refine ⟨fun i => ?_, (frame _ _ (gap.field 88 8 (by decide))).trans init.2⟩
  exact (congrArg (BitVec.truncate 32) (frame _ _ (gap.field (4 * i.val) 4 (by omega)))).trans
    (init.1 i)

/-- A disjoint write leaves a new receiver ready for input. -/
theorem Initial.after {m heap : Memory} {ctx base : Word} {size : Nat}
    (init : Initial m ctx) (frame : Scan.Framed m heap base size)
    (gap : DisjointRead base size ctx 96) : Initial heap ctx :=
  StateAt.after init frame gap

end BtcLean.Impl.ISA.Core.Ripemd
