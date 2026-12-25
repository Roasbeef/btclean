import BtcLean.Impl.ISA.RV64.MethodTactic
import BtcLean.Impl.ISA.RV64.WireBench

/-!
  # The blocks of a serializer routine on RV64

  A block of a routine writes only its own frame. This module follows the
  words that the routine knows there, and the bytes that it changed. The
  tactics are those of the stack methods, for this record.

  Checked claims:
  * A store to the frame changes no byte outside the two parts that belong to
    the routine, and it keeps the other known words.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Method (Layout)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine at `S` inside one block. The memory `first` is the one at the
start of the block, and `l` lists the known words of the frame. -/
structure Held (p : Permissions) (H : GoHeap) (L : Layout) (S : Spot) (first : Memory)
    (l : Fields) (m : Memory) : Prop where
  /-- The frame and its known words. -/
  kept : Method.Kept p H L S.sp S.g S.depth S.I S.start first l 0 m
  /-- The block writes only its frame and its argument slots. -/
  writes : Changes (zone S.sp L.frame L.args) first m

namespace Held

variable {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {first m : Memory}
  {l l' : Fields} {w x base pc link : Word} {code : Array (BitVec 8)} {r : Nat → Word}
  {post : State → Prop}

/-- Some known words are no longer needed. -/
theorem forget (h : Held p H L S first l m) (sub : ∀ q ∈ l', q ∈ l) : Held p H L S first l' m :=
  ⟨h.kept.forget sub, h.writes⟩

/-- The code of the routine is in place. -/
theorem now (h : Held p H L S first l m) {t : Word × Array (BitVec 8)}
    (code : Linked p S.I S.start t) : Mapped t.1 t.2 m := code.now h.kept.frame

/-- A slice of the caller keeps its value. -/
theorem load (h : Held p H L S first l m) {a : Word} {n : Nat}
    (source : Source p H (S.area L.top) first a n) (off k : Nat) (fits : off + k ≤ n) :
    readLE m (a + BitVec.ofNat 64 off) k = readLE first (a + BitVec.ofNat 64 off) k :=
  h.kept.effect.read (source.2.1.field off k fits)
    fun r mem => (h.kept.clear source r mem).field off k fits

/-- The routine stores a word and continues with its code in place. -/
theorem put (h : Held p H L S first l m) (text : Linked p S.I S.start (base, code)) (off k : Nat)
    (avoid : Avoid l [(off, k)] L.top) (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (small : off < 2 ^ 64)
    (value : ∀ q, readLE (storeLE k q (S.sp + word off) w) (S.sp + word off) k = x)
    (run : ∀ q, Held p H L S first ((off, k, x) :: l) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (S.sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (S.sp + word off) w⟩ post := by
  have next := h.kept.save off k avoid fits.1 (value m)
  have size : (word off).toNat = off := Nat.mod_eq_of_lt small
  refine ⟨⟨h.kept.lined off k fits.1.inside fits.2.1 fits.2.2.1 fits.2.2.2,
    h.kept.frame.held.high h.kept.frame.held.write fits.1.inside⟩,
    run _ ⟨next, spill _ _ (by rw [size]; exact fits.1) _ h.writes⟩ (text.now next.frame)⟩

/-- The routine stores a value that it does not need again. -/
theorem lose (h : Held p H L S first l m) (text : Linked p S.I S.start (base, code)) (off k : Nat)
    (avoid : Avoid l [(off, k)] L.top) (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (small : off < 2 ^ 64)
    (run : ∀ q, Held p H L S first l q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (S.sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (S.sp + word off) w⟩ post := by
  have next := (h.kept.save (w := w) off k avoid fits.1 rfl).forget fun q mem => .tail _ mem
  have size : (word off).toNat = off := Nat.mod_eq_of_lt small
  refine ⟨⟨h.kept.lined off k fits.1.inside fits.2.1 fits.2.2.1 fits.2.2.2,
    h.kept.frame.held.high h.kept.frame.held.write fits.1.inside⟩,
    run _ ⟨next, spill _ _ (by rw [size]; exact fits.1) _ h.writes⟩ (text.now next.frame)⟩

/-- The prologue stores the return address in the first word of the frame. -/
theorem saveLink (h : Held p H L S first l m) (text : Linked p S.I S.start (base, code))
    (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (run : ∀ q, Held p H L S first ((0, 8, link) :: l) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable S.sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m S.sp link⟩ post := by
  have next := h.put (pc := pc) (r := r) (w := link) text 0 8 (x := link) avoid
    ⟨.inl (by omega), rfl, by decide, by decide⟩ (by decide) (fun q => Method.read_word _ _ q) run
  rwa [show S.sp + word 0 = S.sp from BitVec.add_zero S.sp] at next

end Held

/-- A frame whose words are not known yet. -/
theorem Line.held {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {msg : List UInt8}
    {m : Memory} (h : Line p H S (L.frame + 8 + L.args) msg m) : Held p H L S m [] m :=
  ⟨⟨h.frame, .refl, nofun, nofun⟩, fun _ _ => rfl⟩

/-- `wire_put code h text off x value` continues after a store of 8 bytes to
the offset `off` of the frame. The word there reads back as `x`. -/
macro (name := wirePut) "wire_put " code:ident h:ident text:ident off:num x:term:max
    value:term:max : tactic =>
  `(tactic| (
    refine Held.put $h $code $off 8 (x := $x) (of_decide_eq_true rfl) (by decide) (by decide)
      (fun q => Eq.trans (Method.read_word _ _ q) $value) fun _ $h $text => ?_))

/-- `wire_lose code h text off k` continues after a store of `k` bytes to the
offset `off` of the frame. The routine does not need the value again. -/
macro (name := wireLose) "wire_lose " code:ident h:ident text:ident off:num k:num : tactic =>
  `(tactic| (
    refine Held.lose $h $code $off $k (of_decide_eq_true rfl) (by decide) (by decide)
      fun _ $h $text => ?_))

/-- `wire_open code h text run F K back` runs the prologue of a routine with a
frame of `F` bytes that compares the address `K` of its frame with the stack
bound. The fact `back` gives the return address. -/
macro (name := wireOpen) "wire_open " code:ident h:ident text:ident run:ident F:num K:num
    back:ident : tactic =>
  `(tactic| (
    have low := (Method.Kept.guard (k := $K) (Held.kept $h) (by decide) (by decide)).1
    rv_step $text:ident $run:ident [Method.Runs.thread $run]
    refine ⟨⟨(GoFrame.guard (Method.Kept.frame (Held.kept $h))).1,
      (GoFrame.guard (Method.Kept.frame (Held.kept $h))).2.1⟩, ?_⟩
    have pass : decide ((readLE _ (_ + 16) 8).toNat < (_ + word $K : Word).toNat) = true :=
      decide_eq_true low
    erw [ite_eq_left pass]
    clear low pass
    have down : (word $F + -$F : Word) = 0 := by decide
    rv_step $text:ident $run:ident [$back:term, down]
    refine Held.saveLink $h $code (of_decide_eq_true rfl) (by decide) fun _ $h $text => ?_
    rv_step $text:ident $run:ident [$back:term, down]
    refine Held.saveLink (Held.forget (l' := []) $h nofun) $code (of_decide_eq_true rfl)
      (by decide) fun _ $h $text => ?_
    clear down))

end BtcLean.Impl.ISA.RV64.Wire
