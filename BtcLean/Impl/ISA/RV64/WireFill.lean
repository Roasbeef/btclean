import BtcLean.Impl.ISA.RV64.WireStand
import BtcLean.Impl.ISA.X86.GoStores

/-!
  # Stores to a slice of a serializer routine on RV64

  Checked claims:
  * A store of the next byte of the slice keeps the facts of the frame. The
    slice then holds one more byte.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Method (Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state `t` after a call in the state `s` that stored `out` at `o`. The
routine used `n` spill bytes, and the writer still holds `msg`. -/
structure Filled (p : Permissions) (H : GoHeap) (S : Spot) (n : Nat) (o : Word)
    (out msg : List UInt8) (s t : State) : Prop where
  /-- The routine returned. -/
  back : Runs (s.regs 1) S.sp S.g t
  /-- The slice holds the bytes. -/
  stored : Stored o out t.mem
  /-- The writer holds the same message. -/
  took : S.port.Took p H msg s.mem t.mem
  /-- Only the slice and the spill slots change. -/
  effect : GoEffect p writerAssert H S.sp
    (S.port.parts s.mem ++ [(o, out.length)] ++ [(S.sp + 8, n)]) 0 s.mem t.mem

variable {p : Permissions} {H : GoHeap} {L : Layout} {S : Spot} {os : List (Word × Nat)}
  {link : Word} {first m : Memory} {l : Fields} {cost size : Nat} {msg out : List UInt8}
  {a o v base pc : Word} {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop}

/-- The routine stores the next byte and continues with its code in place. -/
theorem Stand.fill (h : Stand p H L S os link first l cost msg m)
    (text : Linked p S.I S.start (base, code)) (one : (o, size) ∈ os) (stored : Stored o out m)
    (x : UInt8) (byte : v.truncate 8 = x.toBitVec) (at_ : a = o + word out.length)
    (room : out.length + 1 ≤ size) (narrow : size < 2 ^ 63)
    (run : ∀ q, Stand p H L S os link first l cost msg q → Mapped base code q →
      Stored o (out ++ [x]) q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 1 ∧ CheckedArrives p ⟨pc, r, storeLE 1 m a v⟩ post := by
  subst at_
  have own := h.bench.extra _ one
  have bench := h.bench.mark one (.store (List.mem_singleton_self _) room rfl _ v)
  refine ⟨⟨Nat.mod_one _, own.write.field _ 1 room⟩, run _ ⟨bench, ⟨bench.frame, .refl,
    fun q mem => ?_, h.held.kept.inside⟩, fun _ _ => rfl⟩ (text.now bench.frame)
    (X86.stored_append stored rfl (fun i hi => ?_) (by omega))⟩
  · exact (h.bench.keep one (.store (List.mem_singleton_self _) room rfl _ v)
      (h.held.kept.inside q mem)).trans (h.held.kept.holds q mem)
  obtain rfl : i = 0 := by simpa using hi
  simpa using byte

/-- After the return, the caller sees the slice and the spill slots. -/
theorem Stand.filled {s t : State} {top : Nat} (line : Line p H S top msg s.mem)
    (h : Stand p H L (S.push L.frame) [(o, size)] link s.mem l 0 msg t.mem)
    (deep : L.frame ≤ S.depth) (back : Runs (s.regs 1) S.sp S.g t) (stored : Stored o out t.mem)
    (width : out.length = size) : Filled p H S L.args o out msg s t :=
  ⟨back, stored, h.bench.took, width ▸ lift_zone line.frame h.bench.effect deep⟩

end BtcLean.Impl.ISA.RV64.Wire
