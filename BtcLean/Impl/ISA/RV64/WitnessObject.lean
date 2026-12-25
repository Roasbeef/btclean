import BtcLean.Impl.ISA.RV64.EcdsaRecord
import BtcLean.Impl.ISA.SegwitArgs

/-!
  # The segwit verifier object in btcd

  Verify reads its inputs from the verifier that OP_CHECKSIG built and from
  the engine to which it points.

  Checked claims:
  * The object stays valid while its bytes, those of the engine and those of
    its slices do.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object at `c` belongs to the engine at `vm`. The signature hash reads
the arguments `v`. -/
structure WitnessObject (P : Word → Prop) (m : Memory) (c vm : Word) (v : Segwit.Args)
    (key der : List UInt8) : Prop where
  /-- Both objects are aligned. -/
  aligned : c.toNat % 8 = 0 ∧ vm.toNat % 8 = 0
  /-- The object lies in permitted memory. -/
  span : Span P c 112
  /-- So does the engine. -/
  engineSpan : Span P vm 440
  /-- The engine. -/
  engine : readLE m c 8 = vm
  /-- The signature without its hash type. -/
  der : SliceAt P m (c + 32) der
  /-- The public key. -/
  key : SliceAt P m (c + 56) key
  /-- The script code. -/
  script : readLE m (c + 80) 8 = v.script ∧ readLE m (c + 88) 8 = v.size ∧
    readLE m (c + 96) 8 = v.cap
  /-- The hash type. -/
  type : readLE m (c + 104) 4 = v.hashType.toBitVec.zeroExtend 64
  /-- The capacities are valid Go capacities. -/
  caps : (readLE m (c + 48) 8).toNat < 2 ^ 63 ∧ (readLE m (c + 72) 8).toNat < 2 ^ 63
  /-- The transaction is part of the engine. -/
  tx : v.tx = vm + 8
  /-- The index of the signed input. -/
  index : readLE m (vm + 72) 8 = v.index
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The caller supplied the cached hashes. -/
  hashes : readLE m (vm + 96) 8 = v.hashes ∧ v.hashes ≠ 0
  /-- The amount of the spent output. -/
  amount : readLE m (vm + 416) 8 = v.amount

variable {P : Word → Prop} {m heap : Memory} {c vm : Word} {v : Segwit.Args}
  {key der : List UInt8}

/-- The object stays valid if the permitted bytes do. -/
theorem WitnessObject.kept (h : WitnessObject P m c vm v key der)
    (same : ∀ x, P x → heap x = m x) : WitnessObject P heap c vm v key der := by
  have part (off k : Nat) (fits : off + k ≤ 112) :
      readLE heap (c + word off) k = readLE m (c + word off) k :=
    read_kept same (h.span.field off k fits)
  have field (off k : Nat) (fits : off + k ≤ 440) :
      readLE heap (vm + word off) k = readLE m (vm + word off) k :=
    read_kept same (h.engineSpan.field off k fits)
  have first : readLE heap c 8 = readLE m c 8 := by
    have := part 0 8 (by decide)
    rwa [show c + word 0 = c from BitVec.add_zero _] at this
  exact {
    aligned := h.aligned
    span := h.span
    engineSpan := h.engineSpan
    engine := first.trans h.engine
    der := h.der.kept same (h.span.field 32 24 (by decide))
    key := h.key.kept same (h.span.field 56 24 (by decide))
    script := ⟨(part 80 8 (by decide)).trans h.script.1, (part 88 8 (by decide)).trans h.script.2.1,
      (part 96 8 (by decide)).trans h.script.2.2⟩
    type := (part 104 4 (by decide)).trans h.type
    caps := ⟨(congrArg BitVec.toNat (part 48 8 (by decide))).trans_lt h.caps.1,
      (congrArg BitVec.toNat (part 72 8 (by decide))).trans_lt h.caps.2⟩
    tx := h.tx
    index := (field 72 8 (by decide)).trans h.index
    cache := (field 88 8 (by decide)).trans h.cache
    hashes := ⟨(field 96 8 (by decide)).trans h.hashes.1, h.hashes.2⟩
    amount := (field 416 8 (by decide)).trans h.amount }

/-- More bytes may be permitted. -/
theorem WitnessObject.mono {Q : Word → Prop} (h : WitnessObject P m c vm v key der)
    (sub : ∀ x, P x → Q x) : WitnessObject Q m c vm v key der :=
  { h with
    span := h.span.mono sub
    engineSpan := h.engineSpan.mono sub
    der := { h.der with span := h.der.span.mono sub }
    key := { h.key with span := h.key.span.mono sub } }

end BtcLean.Impl.ISA.RV64.WitnessVerify
