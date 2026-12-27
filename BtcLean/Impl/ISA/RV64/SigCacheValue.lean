import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.RV64.BufferKeep
import BtcLean.Impl.ISA.RV64.SigCacheSlot

/-!
  # The six words of an entry in btcd's signature cache on RV64

  Exists copies a value from the map to its frame, and Add copies one from its
  frame to the map. A value has six words, the slices of the signature and of
  the key.

  Checked claims:
  * Memory that keeps the bytes outside a frame has the same words of a value
    there.
  * A store to the place of a new value keeps what a routine knows about its
    frame.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Layout)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g e : Word} {depth cost n : Nat} {I : Word → Prop}
  {start first : Memory} {l done : Fields}

/-- Six known words. -/
abbrev six (o : Nat) (x : Nat → Word) : Fields :=
  [(o, 8, x 0), (o + 8, 8, x 1), (o + 16, 8, x 2), (o + 24, 8, x 3), (o + 32, 8, x 4),
    (o + 40, 8, x 5)]

/-- The value at `e` lies outside the `n` bytes at `sp`, and `a` is one of its
bytes. -/
def Away (n : Nat) (sp e a : Word) : Prop :=
  (∀ i, i < 48 → n ≤ (e + word i - sp).toNat) ∧ (a - e).toNat < 48

/-- Such a byte lies outside those bytes. -/
theorem Away.far {a : Word} (h : Away n sp e a) : n ≤ (a - sp).toNat := by
  have one := h.1 _ h.2
  rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at one

/-- Memory that keeps these bytes has the same words of the value. -/
theorem Away.read {q m : Memory} (same : ∀ a, Away n sp e a → q a = m a)
    (span : Span p.readable e 48) (far : ∀ i, i < 48 → n ≤ (e + word i - sp).toNat) (off : Nat)
    (fits : off + 8 ≤ 48) : readLE q (e + word off) 8 = readLE m (e + word off) 8 := by
  have low := span.1
  refine BtcLean.Impl.ISA.Taproot.read_kept same ⟨(span.field off 8 fits).1, fun i hi => ⟨far, ?_⟩⟩
  have bound := e.isLt
  rw [word, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- A routine stores a word of a new value to its place. -/
theorem Slot.store {L : Layout} {rs : List (Word × Nat)} {m m0 : Memory} {base pc w a : Word}
    {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop} (slot : Slot p H e)
    (b : Stage p H L rs sp g depth I start first l cost m) (text : Linked p I start (base, code))
    (f : Filled e 48 m0 done m) (off : Nat) (at_ : a = e + word off)
    (avoid : Avoid done [(off, 8)] 48) (fits : off + 8 ≤ 48 ∧ off % 8 = 0)
    (run : ∀ q, Stage p H L rs sp g depth I start first l cost q →
      Filled e 48 m0 ((off, 8, w) :: done) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m a w⟩ post := by
  subst at_
  have low := slot.write.1
  have even := slot.aligned
  have writes : Changes [(e, 48)] m (storeLE 8 m (e + word off) w) :=
    .store (List.mem_singleton_self _) fits.1 rfl _ _
  have next := b.step (qs := []) (slot.shared sp _ _ writes) nofun nofun
  refine ⟨⟨?_, slot.write.field off 8 fits.1⟩, run _ next
    (f.store low off 8 avoid fits.1 (Method.read_word _ _ _)) (text.now next.kept.frame)⟩
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.SigCache
