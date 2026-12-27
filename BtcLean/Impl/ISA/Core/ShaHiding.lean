import BtcLean.Impl.ISA.Core.Bip143.OutputBytes
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.Hiding

/-!
  # Hash contexts and the hidden ranges

  Checked claims:
  * A hash context, a byte string or a transaction output outside the hidden
    ranges is the same in the full memory and in the view without them.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Bip143 (outputBytes scriptData scriptLength)
open Sha (Absorbed Buffered)
open ShaReply (argument)

variable {rs : List (Word × Nat)} {blank m heap : Memory} {a obj amount len : Word}
  {bytes input : List UInt8}

/-- The full memory differs from the view only in the hidden ranges. -/
theorem reveal_changes : Changes rs (hide rs blank m) m := fun x out =>
  (hide_changes x out).symm

/-- A slice outside the hidden ranges. -/
theorem hide_argument (gap : Clear rs a len.toNat) :
    argument (hide rs blank m) a len = argument m a len := hide_changes.argument gap

/-- A hash context outside the hidden ranges. -/
theorem Sha.Buffered.revealed (h : Buffered (hide rs blank m) a bytes) (gap : Clear rs a 104) :
    Buffered m a bytes := h.changes reveal_changes gap

/-- A context that takes in more bytes. -/
theorem Sha.Absorbed.revealed (h : Absorbed (hide rs blank m) (hide rs blank heap) a input)
    (gap : Clear rs a 104) : Absorbed m heap a input := fun bytes prior fits =>
  (h bytes (prior.changes hide_changes gap) fits).revealed gap

/-- The length of an output script. -/
theorem hide_scriptLength (gap : Clear rs obj 32) :
    scriptLength (hide rs blank m) obj = scriptLength m obj := by
  unfold scriptLength
  rw [show readLE (hide rs blank m) (obj + 28) 4 = _ from hide_read (gap.field 28 4 (by decide))]

/-- The place of an output script. -/
theorem hide_scriptData (gap : Clear rs obj 32) :
    scriptData (hide rs blank m) obj = scriptData m obj := by
  unfold scriptData
  rw [show readLE (hide rs blank m) (obj + 28) 4 = _ from hide_read (gap.field 28 4 (by decide)),
    hide_read (fun r mem i lt => gap r mem i (by omega))]

/-- The serialized output. -/
theorem hide_outputBytes (gap : Clear rs obj 32)
    (script : Clear rs (scriptData m obj) (scriptLength m obj)) :
    outputBytes (hide rs blank m) amount obj = outputBytes m amount obj := by
  unfold outputBytes
  rw [hide_scriptLength gap, hide_scriptData gap, hide_argument]
  have less : (Tokenizer.word (scriptLength m obj)).toNat ≤ scriptLength m obj := by
    rw [Tokenizer.word, BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  exact fun r mem i lt => script r mem i (by omega)

end BtcLean.Impl.ISA.Core
