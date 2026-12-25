import BtcLean.Impl.ISA.Core.Bip341.Leaf
import BtcLean.Script.Sighash.Taproot

/-!
  # Core's execution data in a Taproot signature hash

  The object passes the annex hash and the tapscript fields. It also
  caches the hash of the output that SINGLE signs. The routine fills this
  cache on its first use.

  Checked claims:
  * The object survives every write in the stack block.
  * A new cache entry for the same input leaves a valid object.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script.Sighash.Taproot
open BtcLean.Serialize
open ShaReply (argument)

/-- A ScriptExecutionData object for the annex and the extension. -/
structure ExecData (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory) (exec : Word)
    (i : Nat) (body : TxBody) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) : Prop where
  /-- The object is a caller range. -/
  area : Foreign ok z sp exec 121
  /-- It is aligned. -/
  even : exec.toNat % 8 = 0
  /-- The annex fields are set. -/
  checked : readLE m (exec + 40#64) 1 = 1
  /-- The next byte tells whether there is an annex. -/
  present : readLE m (exec + 41#64) 1 = if annex.isSome then 1 else 0
  /-- The hash of the annex. -/
  annexed : ∀ a, annex = some a → argument m (exec + 42#64) 32#64 = shaAnnex a
  /-- A filled cache holds the hash of the signed output. -/
  single : i < body.outputs.val.length →
    readLE m (exec + 120#64) 1 = 0 ∨ readLE m (exec + 120#64) 1 = 1 ∧
      argument m (exec + 88#64) 32#64 = shaSingleOutput body.outputs.val i
  /-- The tapscript fields. -/
  leaf : ∀ e, ext = some e → Leaf m exec e

variable {ok : Word → Prop} {z : Word × Nat} {sp exec : Word} {m heap : Memory}
  {os : List (Word × Nat)} {i : Nat} {body : TxBody} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

/-- Changes behind the first 88 bytes leave a valid object if the cache is
valid. -/
theorem ExecData.refill {rs : List (Word × Nat)}
    (h : ExecData ok z sp m exec i body annex ext) (keep : Changes rs m heap)
    (gap : Clear rs exec 88)
    (single : i < body.outputs.val.length →
      readLE heap (exec + 120#64) 1 = 0 ∨ readLE heap (exec + 120#64) 1 = 1 ∧
        argument heap (exec + 88#64) 32#64 = shaSingleOutput body.outputs.val i) :
    ExecData ok z sp heap exec i body annex ext := by
  have head : Clear rs exec 40 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using gap.field 0 40 (by decide)
  exact { h with
    checked := (keep.read (gap.field 40 1 (by decide))).trans h.checked
    present := (keep.read (gap.field 41 1 (by decide))).trans h.present
    annexed := fun a some =>
      (keep.argument (gap.field 42 32 (by decide))).trans (h.annexed a some)
    single := single
    leaf := fun e some => (h.leaf e some).after keep head }

/-- The object survives every change outside it. -/
theorem ExecData.keep {rs : List (Word × Nat)}
    (h : ExecData ok z sp m exec i body annex ext) (keep : Changes rs m heap)
    (gap : Clear rs exec 121) : ExecData ok z sp heap exec i body annex ext := by
  have head : Clear rs exec 88 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using gap.field 0 88 (by decide)
  refine h.refill keep head fun lt => ?_
  rw [keep.read (gap.field 120 1 (by decide)), keep.argument (gap.field 88 32 (by decide))]
  exact h.single lt

/-- The object survives every write in the block. -/
theorem ExecData.after (h : ExecData ok z sp m exec i body annex ext)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    ExecData ok z sp heap exec i body annex ext := h.keep keep (h.area.2.clear fit)

end BtcLean.Impl.ISA.Core.Bip341
