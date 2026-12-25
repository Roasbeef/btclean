import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Sighash.ScriptPathExtension

/-!
  # The tapscript fields of Core's execution data

  For a tapscript signature the caller has stored the leaf hash and the
  position of the last code separator. Each has a byte that tells that it
  is set.

  Checked claims:
  * The fields survive every change outside their 40 bytes.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Script.Sighash (ScriptPathExtension)
open ShaReply (argument)

/-- The first 40 bytes of the execution data hold the extension `e`. -/
structure Leaf (m : Memory) (exec : Word) (e : ScriptPathExtension) : Prop where
  /-- The leaf hash is set. -/
  hashed : readLE m exec 1 = 1
  /-- The leaf hash. -/
  hash : argument m (exec + 1#64) 32#64 = e.tapleafHash.bytes
  /-- BIP342 has only key version zero. -/
  version : e.keyVersion = 0
  /-- The position is set. -/
  placed : readLE m (exec + 33#64) 1 = 1
  /-- The position of the last code separator. -/
  position : (readLE m (exec + 36#64) 4).truncate 32 = e.codeSeparatorPosition.toBitVec

variable {m heap : Memory} {exec : Word} {e : ScriptPathExtension} {rs : List (Word × Nat)}

/-- The fields survive every change outside their bytes. -/
theorem Leaf.after (h : Leaf m exec e) (keep : Changes rs m heap) (gap : Clear rs exec 40) :
    Leaf heap exec e := by
  have field (o k : Nat) (fits : o + k ≤ 40) := keep.read (gap.field o k fits)
  have first : readLE heap exec 1 = readLE m exec 1 := by
    simpa using keep.read (gap.field 0 1 (by decide))
  exact ⟨first.trans h.hashed, (keep.argument (gap.field 1 32 (by decide))).trans h.hash,
    h.version, (field 33 1 (by decide)).trans h.placed,
    by rw [field 36 4 (by decide)]; exact h.position⟩

end BtcLean.Impl.ISA.Core.Bip341
