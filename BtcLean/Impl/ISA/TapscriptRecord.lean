import BtcLean.Impl.ISA.TaprootVerifier

/-!
  # The record of a tapscript signature verifier in btcd

  newBaseTapscriptSigVerifier returns a record of 288 bytes. It holds the
  record of a Taproot verifier at offset 120 and a pointer to the script engine
  at its end. The engine points to the context of the script path, which holds
  the annex, the position of the last code separator and the leaf hash. Both
  64-bit targets use the same layout.

  Checked claims:
  * The fields of the engine and of the context lie in permitted memory.
  * The context depends only on the bytes that the record gives access to.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The context at `x` of a script path holds the annex and the extension. -/
structure LeafContext (P : Word → Prop) (m : Memory) (x : Word) (annex : Option (List UInt8))
    (ext : ScriptPathExtension) : Prop where
  /-- The context lies in permitted memory. -/
  span : Span P x 60
  /-- The context is aligned. -/
  aligned : x.toNat % 8 = 0
  /-- Without an annex its slice is nil. -/
  plain : annex = none → readLE m x 8 = 0
  /-- The annex. -/
  annex : ∀ a, annex = some a → readLE m x 8 ≠ 0 ∧ SliceAt P m x a
  /-- The position of the last code separator. -/
  position : readLE m (x + 24) 4 = ext.codeSeparatorPosition.toBitVec.zeroExtend 64
  /-- The leaf hash. -/
  leaf : ShaReply.argument m (x + 28) 32 = ext.tapleafHash.bytes
  /-- BIP342 defines only this key version. -/
  version : ext.keyVersion = 0

/-- The engine at `vm` points to the context of a script path. -/
def EngineLeaf (P : Word → Prop) (m : Memory) (vm : Word) (annex : Option (List UInt8))
    (ext : ScriptPathExtension) : Prop :=
  Span P (vm + 424) 8 ∧ vm.toNat % 8 = 0 ∧ LeafContext P m (readLE m (vm + 424) 8) annex ext

/-- The context of the script path that the record at `r` gives access to. -/
def contextAt (m : Memory) (r : Word) : Word := readLE m (readLE m (r + 280) 8 + 424) 8

/-- The record at `r` ends with a pointer to an engine on a script path. -/
def RecordLeaf (P : Word → Prop) (m : Memory) (r : Word) (annex : Option (List UInt8))
    (ext : ScriptPathExtension) : Prop :=
  Span P r 288 ∧ r.toNat % 8 = 0 ∧ EngineLeaf P m (readLE m (r + 280) 8) annex ext

variable {P : Word → Prop} {m heap : Memory} {x vm : Word} {annex : Option (List UInt8)}
  {ext : ScriptPathExtension}

/-- The context stays valid if its bytes and those of its annex do. -/
theorem LeafContext.kept (h : LeafContext P m x annex ext) (same : ∀ y, P y → heap y = m y) :
    LeafContext P heap x annex ext := by
  have first : readLE heap x 8 = readLE m x 8 :=
    read_kept same (by simpa using h.span.field 0 8 (by decide))
  exact {
    h with
    plain := fun none => first.trans (h.plain none)
    annex := fun a some => ⟨first.trans_ne (h.annex a some).1,
      (h.annex a some).2.kept same (by simpa using h.span.field 0 24 (by decide))⟩
    position := (read_kept same (h.span.field 24 4 (by decide))).trans h.position
    leaf := by
      refine Eq.trans ?_ h.leaf
      unfold ShaReply.argument
      congr 1
      funext j
      exact congrArg UInt8.ofBitVec (same _ ((h.span.field 28 32 (by decide)).2 j j.isLt)) }

/-- The engine keeps its context if the bytes stay the same. -/
theorem EngineLeaf.kept (h : EngineLeaf P m vm annex ext) (same : ∀ y, P y → heap y = m y) :
    EngineLeaf P heap vm annex ext :=
  ⟨h.1, h.2.1, by rw [read_kept same h.1]; exact h.2.2.kept same⟩

end BtcLean.Impl.ISA.Taproot
