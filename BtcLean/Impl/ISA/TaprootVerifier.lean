import BtcLean.Impl.ISA.SliceAt
import BtcLean.Impl.ISA.TaprootArgs
import BtcLean.Impl.ISA.TaprootChosen
import BtcLean.Impl.ISA.SchnorrRecord
import BtcLean.Crypto.Secp256k1.Schnorr
import BtcLean.Script.Sighash.Taproot

/-!
  # The record of a Taproot signature verifier in btcd

  newTaprootSigVerifier returns a record of 160 bytes. It holds the public key,
  the signature with and without its hash type, the arguments of the signature
  hash and the annex. Both 64-bit targets use the same layout.

  The slice of an absent annex is nil. btcd therefore tests the address of the
  slice and not its length.

  Checked claims:
  * The record depends only on its own bytes and on the bytes of its slices.
  * A callee can treat parts of the frame and new objects as inputs.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The record at `c` of a verifier whose signature cache is `sc`. With a cache
the key has 32 bytes, and the record also holds the signature with its hash
type, whose first 64 bytes are the signature. -/
structure VerifierWith (P : Word → Prop) (m : Memory) (c : Word) (v : Args)
    (key sig : List UInt8) (annex : Option (List UInt8)) (sc : Word) : Prop where
  /-- The record is aligned. -/
  aligned : c.toNat % 8 = 0
  /-- The record lies in permitted memory. -/
  span : Span P c 160
  /-- A key of 32 bytes is not at address zero. -/
  full : key.length = 32 → readLE m c 8 ≠ 0
  /-- With a cache the key has 32 bytes, and the signature with its hash type
  starts with the signature. -/
  whole : sc ≠ 0 → key.length = 32 ∧ ∃ w, SliceAt P m (c + 24) w ∧ w.take 64 = sig
  /-- The public key. -/
  key : SliceAt P m c key
  /-- The signature without its hash type. -/
  sig : SliceAt P m (c + 48) sig
  /-- The hash type. -/
  type : readLE m (c + 72) 4 = typeWord v
  /-- The signature cache. -/
  cache : readLE m (c + 80) 8 = sc
  /-- The cached hashes. -/
  hashes : readLE m (c + 88) 8 = v.hashes
  /-- The transaction. -/
  tx : readLE m (c + 96) 8 = v.tx
  /-- The index of the signed input. -/
  index : readLE m (c + 104) 8 = v.index
  /-- Without an annex its slice is nil. -/
  plain : annex = none → readLE m (c + 112) 8 = 0
  /-- The annex. -/
  annex : ∀ a, annex = some a → readLE m (c + 112) 8 ≠ 0 ∧ SliceAt P m (c + 112) a
  /-- The table of spent outputs. -/
  prevs : readLE m (c + 136) 8 = v.prevs
  /-- The length of that table. -/
  count : readLE m (c + 144) 8 = v.count

/-- The record at `c` of a verifier without a signature cache. -/
abbrev VerifierAt (P : Word → Prop) (m : Memory) (c : Word) (v : Args) (key sig : List UInt8)
    (annex : Option (List UInt8)) : Prop :=
  VerifierWith P m c v key sig annex 0

variable {P : Word → Prop} {m heap : Memory} {c sc : Word} {v : Args} {key sig : List UInt8}
  {annex : Option (List UInt8)}

/-- The record stays valid if its bytes and those of its slices do. -/
theorem VerifierWith.kept (h : VerifierWith P m c v key sig annex sc)
    (same : ∀ x, P x → heap x = m x) : VerifierWith P heap c v key sig annex sc := by
  have part (off k : Nat) (fits : off + k ≤ 160) :
      readLE heap (c + word off) k = readLE m (c + word off) k :=
    read_kept same (h.span.field off k fits)
  have first : readLE heap c 8 = readLE m c 8 := by
    have := part 0 8 (by decide)
    rwa [show c + word 0 = c from BitVec.add_zero _] at this
  have head : Span P c 24 := by simpa [word] using h.span.field 0 24 (by decide)
  exact {
    aligned := h.aligned
    span := h.span
    key := h.key.kept same head
    full := fun size => first.trans_ne (h.full size)
    sig := h.sig.kept same (h.span.field 48 24 (by decide))
    type := (part 72 4 (by decide)).trans h.type
    cache := (part 80 8 (by decide)).trans h.cache
    whole := fun nonzero =>
      let ⟨size, w, at_, part⟩ := h.whole nonzero
      ⟨size, w, at_.kept same (h.span.field 24 24 (by decide)), part⟩
    hashes := (part 88 8 (by decide)).trans h.hashes
    tx := (part 96 8 (by decide)).trans h.tx
    index := (part 104 8 (by decide)).trans h.index
    plain := fun none => (part 112 8 (by decide)).trans (h.plain none)
    annex := fun a some => ⟨(part 112 8 (by decide)).trans_ne (h.annex a some).1,
      (h.annex a some).2.kept same (h.span.field 112 24 (by decide))⟩
    prevs := (part 136 8 (by decide)).trans h.prevs
    count := (part 144 8 (by decide)).trans h.count }

/-- The verdict of the verifier: a signature hash exists and the signature
verifies over it. A signature in a script also commits to its leaf. -/
def verdict (outs : List TxOut) (tx : Tx) (i : Nat) (kind : UInt8)
    (annex : Option (List UInt8)) (key sig : List UInt8)
    (ext : Option Script.Sighash.ScriptPathExtension := none) : Bool :=
  match Script.Sighash.taproot outs tx i kind annex ext with
  | some hash => Secp256k1.Schnorr.verify key hash.bytes sig
  | none => false

/-- Slices of the caller become inputs of its callee. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.sources {p : RV64.Permissions} {H : GoHeap}
    {a : StackArea} {g : Word} {I : Word → Prop} {start : Memory} {os : List (Word × Nat)}
    (f : GoFrame p H a g I start m) (own : ∀ r ∈ os, Source p H a m r.1 r.2) :
    GoFrame p H a g (Among I os) m m := by
  refine f.rebase.protect (fun y mem => ?_) fun y mem => ?_
  all_goals
    obtain ⟨r, mem, near⟩ := mem
    have one := own r mem
  · have off := one.2.2.2 _ near
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at off
  have safe := one.2.1.2 _ near
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at safe

/-- A new object lies outside a larger part of the frame. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.taller {p : RV64.Permissions} {H : GoHeap}
    {a : StackArea} {g o : Word} {I J : Word → Prop} {start : Memory} {top n : Nat}
    (own : GoOwned p H ⟨a.sp, a.depth, top⟩ J o n heap) (f : GoFrame p H a g I start m)
    (free : ∀ j, j < n → ¬H.live m (o + word j)) (sub : ∀ x, I x → J x) :
    GoOwned p H a I o n heap :=
  { own with
    off := ⟨own.off.1, fun j hj => f.used.free_off f.held (free j hj)⟩
    apart := fun x mem => own.apart x (sub x mem) }

/-- The callee may read these slices. -/
theorem Among.span {p : RV64.Permissions} {I : Word → Prop} {os : List (Word × Nat)}
    {r : Word × Nat} (read : Span p.readable r.1 r.2) (mem : r ∈ os) :
    Span (fun x => p.readable x ∧ Among I os x) r.1 r.2 :=
  ⟨read.1, fun i hi => ⟨read.2 i hi, .inr ⟨r, mem, (Near.span read).2 i hi⟩⟩⟩

/-- A copy of a slice header describes the same slice. -/
theorem _root_.BtcLean.Impl.ISA.SliceAt.copy {Q : Word → Prop} {a b : Word} {bytes : List UInt8}
    (h : SliceAt P m a bytes) (same : ∀ x, P x → heap x = m x) (sub : ∀ x, P x → Q x)
    (ptr : readLE heap b 8 = readLE m a 8) (len : readLE heap (b + 8) 8 = readLE m (a + 8) 8)
    (cap : readLE heap (b + 16) 8 = readLE m (a + 16) 8) : SliceAt Q heap b bytes := by
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by have := h.room; have := (readLE m (a + 16) 8).isLt; omega)
  refine ⟨len.trans h.size, by rw [cap]; exact h.room, by rw [ptr]; exact h.span.mono sub, ?_⟩
  rw [ptr]
  refine Eq.trans ?_ h.bytes
  unfold ShaReply.argument
  congr 1
  funext j
  exact congrArg UInt8.ofBitVec (same _ (h.span.2 j (j.isLt.trans_eq small)))

end BtcLean.Impl.ISA.Taproot
