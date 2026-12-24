import BtcLean.Impl.ISA.RV64.VerifyStackRoom
import BtcLean.Impl.ISA.RV64.VerifyVectorBound
import BtcLean.Impl.ISA.RV64.EvalInitialPublished

/-!
  # A nonempty signature beside any key vector

  The CHECKSIG helper always copies a nonempty signature. The key can
  still be a null vector with no allocation. Both forms share the same
  stack array, so the helper only needs the two headers.

  Checked claims:
  * SignatureStore.after preserves both vectors under any framed write.
  * A pair of nonempty items has the original owned form in each direction.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Tokenizer (word)
open Core.SequencePool (reader)
open Core.StackItems (Items)
open Eval.Payload.Sequence (Store protect)
open Eval.Payload.Initial (Slots)

set_option maxRecDepth 65536

variable {m heap : Memory} {hash signature key : List UInt8} {ptr address array : Word}
  {items : Items} {p : Permissions} {keep : Word → Prop} {stack buf cursor : Word}
  {count cap position : Nat} {s t : State} {ctx : LoopFrame}

variable [room : StackRoom (BitVec 64)]

/-- The caller's two operands with a nonempty signature. The key may be
null, in which case its header is present but no payload is allocated. -/
structure SignatureStore (m : Memory) (signature key : List UInt8) (ptr address array : Word) :
    Prop extends Slots permissions live m (sp + 56) [(ptr, signature), (address, key)]
      array room.slots room.buffer room.size where
  /-- The builder and both encoding calls dereference the signature. -/
  signed : 0 < signature.length

/-- Any write outside the stack object and the protected vectors keeps
the pair, whether or not the key has an allocation. -/
theorem SignatureStore.after (h : SignatureStore m signature key ptr address array)
    (header : ∀ i, i + 8 ≤ 24 →
      readLE heap (sp + 56 + word i) 8 = readLE m (sp + 56 + word i) 8)
    (same : ∀ a k, Span (protect live [(ptr, signature), (address, key)] array room.slots) a k →
      (∀ b n, Span live b n → DisjointRead b n a k) → readLE heap a k = readLE m a k) :
    SignatureStore heap signature key ptr address array :=
  ⟨⟨h.pos, h.fits, h.header.after header, h.toSlots.afterReads same, h.reader⟩, h.signed⟩

omit room in
/-- A stack in which every item owns an allocation also has the vector form. -/
theorem slots_of_store (h : Store p keep m stack items array count buf cap) :
    Slots p keep m stack items array count buf cap :=
  ⟨h.pos, h.fits, h.header, ⟨h.contents.1, h.contents.2.1.backed, h.contents.2.2⟩, h.reader⟩

omit room in
/-- If no item is empty, every vector owns its allocation again. -/
theorem store_of_slots (h : Slots p keep m stack items array count buf cap)
    (full : ∀ item ∈ items, 0 < item.2.length) :
    Store p keep m stack items array count buf cap := by
  have eq : Core.StackItems.buffers items = items := by
    apply List.filter_eq_self.mpr
    intro item member
    simpa using List.ne_nil_of_length_pos (full item member)
  have owned := h.contents.2.1.owned
  rw [eq] at owned
  exact ⟨h.pos, h.fits, h.header, ⟨h.contents.1, owned, h.contents.2.2⟩, h.reader⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

omit room in
/-- The interpreter with nonempty items is a vector interpreter. -/
theorem Active.toVector (h : Active hash items array position count cursor s ctx) :
    VectorActive hash items array position count cursor s ctx :=
  ⟨h.image, h.control, h.baseVersion, h.caller, h.current, h.vector, slots_of_store h.store⟩

omit room in
/-- A vector interpreter whose items are all nonempty has the original form. -/
theorem VectorActive.toOwned (h : VectorActive hash items array position count cursor s ctx)
    (full : ∀ item ∈ items, 0 < item.2.length) :
    Active hash items array position count cursor s ctx :=
  ⟨h.image, h.control, h.baseVersion, h.caller, h.current, h.vector, store_of_slots h.store full⟩

omit room in
/-- The original CHECKSIG call is also a call on the two vectors. -/
theorem AtSigCall.toVector (h : AtSigCall hash signature key ptr address array s t ctx) :
    VectorAtSigCall hash signature key ptr address array s t ctx := by
  obtain ⟨pc, op, saved, byte, reader, active⟩ := h.entry
  exact ⟨⟨pc, op, saved, byte, reader, active.toVector⟩, h.trace, h.args, h.image, h.exec,
    h.active.toVector, h.mem, h.preserved, h.inverse⟩

omit room in
/-- Every vector passed by the original CHECKSIG call is nonempty. -/
theorem AtSigCall.signed (h : AtSigCall hash signature key ptr address array s t ctx) :
    0 < signature.length :=
  h.active.store.contents.2.1.head.1

omit room in
/-- With two nonempty operands, a vector call has the original owned form. -/
theorem VectorAtSigCall.toOwned
    (h : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length) (keyed : 0 < key.length) :
    AtSigCall hash signature key ptr address array s t ctx := by
  have full : ∀ item ∈ [(ptr, signature), (address, key)], 0 < item.2.length := by
    simp [signed, keyed]
  obtain ⟨pc, op, saved, byte, reader, active⟩ := h.entry
  exact ⟨⟨pc, op, saved, byte, reader, active.toOwned full⟩, h.trace, h.args, h.image, h.exec,
    h.active.toOwned full, h.mem, h.preserved, h.inverse⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
