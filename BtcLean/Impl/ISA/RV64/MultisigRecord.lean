import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.RV64.EngineHeaders
import BtcLean.Impl.ISA.Spend.SignatureParse

/-!
  # The signature record of btcd's RV64 opcodeCheckMultiSig

  The opcode keeps each signature in a record of 32 bytes. The first 24 bytes
  hold the slice. Byte 25 says that the walk has parsed the signature, and
  byte 24 says that the parser accepted it.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The record at `rec` holds the signature `x`. -/
structure Record (flags : Script.Flags) (rec : Word) (x : Item) (m : Memory) : Prop where
  /-- The slice of the signature with its hash type. -/
  slice : SliceAt m rec x.ptr (word x.bytes.length) (word x.cap)
  /-- The walk has not parsed the signature, or it keeps the result. -/
  state : readLE m (rec + 25) 1 = 0 ∨
    readLE m (rec + 25) 1 = 1 ∧ Spend.derFault flags x.bytes = none ∧
      readLE m (rec + 24) 1 =
        if Spend.signatureParses x.bytes.dropLast then 1 else 0

variable {flags : Script.Flags} {rec : Word} {x : Item} {m heap : Memory}

/-- The record depends on its 32 bytes only. -/
theorem Record.same (h : Record flags rec x m)
    (same : ∀ off n, off + n ≤ 32 →
      readLE heap (rec + BitVec.ofNat 64 off) n = readLE m (rec + BitVec.ofNat 64 off) n) :
    Record flags rec x heap where
  slice := ⟨(same 0 8 (by decide)).trans h.slice.1, (same 8 8 (by decide)).trans h.slice.2.1,
    (same 16 8 (by decide)).trans h.slice.2.2⟩
  state := h.state.imp (same 25 1 (by decide)).trans fun ⟨one, fine, bit⟩ =>
    ⟨(same 25 1 (by decide)).trans one, fine, (same 24 1 (by decide)).trans bit⟩

end BtcLean.Impl.ISA.RV64.Multisig
