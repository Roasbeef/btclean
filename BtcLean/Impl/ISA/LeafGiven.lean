import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.TapscriptCheck

/-!
  # What the signature opcodes of a tapscript read

  A signature check in a tapscript commits to the transaction, the spent
  outputs, the annex and the leaf hash. btcd finds them through the engine and
  through the record of the script path. No opcode changes them. The layout is
  the same on both architectures.

  Checked claims:
  * The facts depend only on the inputs, and more inputs do no harm.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot (engineArgs read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The engine at `vm` and the record of the script path at `tap` hold the
transaction, the spent outputs, the annex and the leaf hash of the spend. The
services accept lengths up to `most`. -/
structure LeafGiven (p : Permissions) (I : Word → Prop) (m : Memory) (vm tap : Word)
    (spend : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256) (most : Nat) : Prop where
  /-- The fields of the engine from the index of the input to the slice of the
  spent outputs. -/
  fields : Span (Seen p I) (vm + 72) 56
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The memory holds the transaction of the spend. -/
  body : spend.tx.body = TxRead.body m (vm + 8)
  /-- The arguments of the signature hash, for every hash type. -/
  hash : ∀ kind, Taproot.Given p I m (engineArgs m vm kind) kind spend.index spend.spentOutputs most
  /-- The record does not wrap around. -/
  fits : tap.toNat + 60 ≤ 2 ^ 64
  /-- The slice of the annex. -/
  slice : Span (Seen p I) tap 24
  /-- Without an annex the slice is nil. -/
  plain : annex = none → readLE m tap 8 = 0
  /-- The annex. -/
  annex : ∀ a, annex = some a → readLE m tap 8 ≠ 0 ∧ SliceAt (Seen p I) m tap a ∧
    (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- The place of the leaf hash. -/
  place : Span (Seen p I) (tap + 28) 32
  /-- The leaf hash. -/
  leaf : ShaReply.argument m (tap + 28) 32 = leaf.bytes
  /-- The services accept every stack item. -/
  most : 520 ≤ most

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {vm tap : Word}
  {spend : SpendContext} {annex : Option (List UInt8)} {leaf : Hash256} {most : Nat}

/-- The engine passes the same arguments if its fields stay the same. -/
private theorem same_args {P : Word → Prop} (span : Span P (vm + 72) 56)
    (same : ∀ y, P y → heap y = m y) (kind : UInt8) :
    engineArgs heap vm kind = engineArgs m vm kind := by
  have field (off : Nat) (inner : off + 8 ≤ 56) :
      readLE heap (vm + 72 + word off) 8 = readLE m (vm + 72 + word off) 8 :=
    read_kept same (span.field off 8 inner)
  have a := field 0 (by decide)
  have b := field 24 (by decide)
  have c := field 32 (by decide)
  have d := field 40 (by decide)
  rw [BitVec.add_assoc] at a b c d
  unfold engineArgs
  rw [show (72 : Word) + word 0 = 72 by decide] at a
  rw [show (72 : Word) + word 24 = 96 by decide] at b
  rw [show (72 : Word) + word 32 = 104 by decide] at c
  rw [show (72 : Word) + word 40 = 112 by decide] at d
  rw [a, b, c, d]

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem LeafGiven.steady (h : LeafGiven p I m vm tap spend annex leaf most)
    (same : ∀ x, I x → J x ∧ heap x = m x) : LeafGiven p J heap vm tap spend annex leaf most := by
  have both : ∀ x, Seen p I x → heap x = m x := fun x mem => (same x mem.2).2
  have more {b : Word} {n : Nat} (s : Span (Seen p I) b n) : Span (Seen p J) b n :=
    s.mono fun x mem => ⟨mem.1, (same x mem.2).1⟩
  have first : readLE heap tap 8 = readLE m tap 8 :=
    read_kept both (by simpa using h.slice.field 0 8 (by decide))
  exact {
    fields := more h.fields
    cache := by
      have field := read_kept both (h.fields.field 16 8 (by decide))
      rw [BitVec.add_assoc, show (72 : Word) + word 16 = 88 by decide] at field
      exact field.trans h.cache
    body := h.body.trans ((h.hash 0).tx.body both).symm
    hash := fun kind => by
      rw [same_args h.fields both]
      exact (h.hash kind).kept (fun x mem => (same x mem).2) fun x mem => (same x mem).1
    fits := h.fits
    slice := more h.slice
    plain := fun none => first.trans (h.plain none)
    annex := fun a some => by
      obtain ⟨full, slice, short⟩ := h.annex a some
      have kept := slice.kept both h.slice
      exact ⟨first.trans_ne full, { kept with span := more kept.span }, short⟩
    place := more h.place
    leaf := by
      refine Eq.trans ?_ h.leaf
      unfold ShaReply.argument
      congr 1
      funext i
      exact congrArg UInt8.ofBitVec (both _ (h.place.2 i i.isLt))
    most := h.most }

end BtcLean.Impl.ISA.Loop
