import BtcLean.Impl.ISA.HashSlice
import BtcLean.Script.Sighash.Taproot

/-!
  # The options of the btcd BIP341 signature hash

  The caller of calcTaprootSignatureHashRaw passes closures that fill an
  options object. The object holds the annex hash and the three values of the
  BIP342 extension. This module states which options an object represents.

  Checked claims:
  * The representation depends only on the object and the two hashes that it
    points to.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash

/-- The object at `q` represents the annex and the extension. Each byte that
the hash function reads has the property `P`. -/
structure OptionsAt (P : Word → Prop) (m : Memory) (q : Word) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) : Prop where
  /-- The fields of the object. -/
  object : Span P q 64
  /-- The object is aligned. -/
  aligned : q.toNat % 8 = 0
  /-- The extension flag. -/
  flag : m q = if ext.isSome then 1 else 0
  /-- Without an annex the slice of its hash is nil. -/
  plain : annex = none → readLE m (q + 8) 8 = 0
  /-- The hash of the annex. -/
  annexed : ∀ a, annex = some a → readLE m (q + 8) 8 ≠ 0 ∧
    HashSlice P m (q + 8) (Taproot.shaAnnex a)
  /-- The leaf hash, the key version and the code separator position. -/
  leaf : ∀ e, ext = some e → HashSlice P m (q + 32) e.tapleafHash.bytes ∧
    m (q + 56) = e.keyVersion.toBitVec ∧
    readLE m (q + 60) 4 = e.codeSeparatorPosition.toBitVec.zeroExtend 64

variable {P : Word → Prop} {m heap : Memory} {q : Word}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

/-- The object keeps its meaning if its bytes and the hashes do. -/
theorem OptionsAt.kept (h : OptionsAt P m q annex ext) (same : ∀ x, P x → heap x = m x) :
    OptionsAt P heap q annex ext where
  object := h.object
  aligned := h.aligned
  flag := (same _ (by simpa using h.object.2 0 (by decide))).trans h.flag
  plain none := (read_kept same (h.object.field 8 8 (by decide))).trans (h.plain none)
  annexed a some := by
    obtain ⟨ptr, slice⟩ := h.annexed a some
    exact ⟨fun zero => ptr ((read_kept same (h.object.field 8 8 (by decide))).symm.trans zero),
      slice.kept same (h.object.field 8 24 (by decide))⟩
  leaf e some := by
    obtain ⟨slice, key, pos⟩ := h.leaf e some
    exact ⟨slice.kept same (h.object.field 32 24 (by decide)),
      (same _ (h.object.2 56 (by decide))).trans key,
      (read_kept same (h.object.field 60 4 (by decide))).trans pos⟩

end BtcLean.Impl.ISA.Taproot
