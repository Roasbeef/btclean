import BtcLean.Impl.ISA.RV64.WireBench
import BtcLean.Impl.ISA.RV64.WirePool

/-!
  # A frame after the return of a borrowed buffer on RV64

  A routine takes a free buffer, writes through it and gives it back. The facts
  of its frame then hold as if the buffer had never been there.

  Checked claims:
  * After the return of the buffer, only the object behind the writer and the
    stack changed since the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The same frame with another buffer. -/
abbrev Spot.take (S : Spot) (b : Word) : Spot := { S with b := b }

variable {p : Permissions} {H : GoHeap} {S : Spot} {link b : Word} {first m m' heap : Memory}
  {cost more k n : Nat} {msg out : List UInt8}

/-- A gift of the buffer keeps the slots of the frame. -/
theorem Bench.stay (h : Bench p H (S.take b) k n [(b, 8)] link m more out m')
    (gift : GoGift p writerAssert H S.sp b 8 [] 0 m' heap) {off w : Nat}
    (fits : off + w ≤ k + 8 + n) :
    readLE heap (S.sp + word off) w = readLE m' (S.sp + word off) w :=
  gift.read (h.frame.slot fits) ((h.extra _ (.head _)).frame h.frame fits).flip fun _ no =>
    absurd no List.not_mem_nil

/-- The routine gives the buffer back. -/
theorem Bench.restore (h : Bench p H S k n [] link first cost msg m)
    (grant : Granted p H b 8 first m) (u : Bench p H (S.take b) k n [(b, 8)] link m more out m')
    (gift : GoGift p writerAssert H S.sp b 8 [] 0 m' heap) :
    Bench p H S k n [] link first (cost + more) out heap := by
  have mine := u.extra _ (.head _)
  have none : ∀ x, S.I x → Outside [] x := fun _ _ r no => absurd no List.not_mem_nil
  have frame := u.frame.given gift mine mine.apart none
  have link' := u.stay gift (off := 0) (w := 8) (by omega)
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at link'
  have ⟨holds, same⟩ := u.sink.gifted gift (u.clear _ (.head _))
  have table : S.Named p H heap := by
    have old := u.table
    obtain ⟨sp, depth, g, tab, d, c, _ | ⟨fee, most⟩, I, start⟩ := S
    · exact gift.tables _ old
    exact old
  have own : GoEffect p writerAssert H S.sp (S.port.parts first ++ [] ++ zone S.sp k n)
      (cost + more) first m' :=
    h.effect.renew u.effect fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with part | one
        · rcases h.took.fresh q part with old | free
          · exact .inl ⟨q, List.mem_append_left _ (List.mem_append_left _ old), .refl q⟩
          exact .inr free
        obtain rfl := List.mem_singleton.mp one
        exact .inr grant.2.2.2.1
      exact .inl ⟨q, List.mem_append_right _ mem, .refl q⟩
  have took : S.port.Took p H out first m' :=
    h.took.trans u.took h.effect.grown u.effect.grown
  exact ⟨⟨frame, table, holds⟩, nofun, nofun,
    own.release grant.2.2.2.1 (gift.mono fun r no => absurd no List.not_mem_nil),
    took.stay holds same, link'.trans u.link⟩

end BtcLean.Impl.ISA.RV64.Wire
