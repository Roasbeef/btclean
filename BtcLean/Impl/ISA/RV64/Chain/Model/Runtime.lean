import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Model.Take

/-!
  # A simple runtime

  Checked claims:
  * `runtime`: the simple library meets all contracts of the runtime.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `newobject` reads the size from the type. -/
def newObject (s : State) : State :=
  let n := (readLE s.mem (s.regs 10) 8).toNat
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k, take s.mem n fun _ => 0⟩

/-- `gcWriteBarrier` returns the buffer. -/
def barrier (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 24 then buffer else s.regs k, s.mem⟩

variable {serve : Word → State → State} {pc : Word} {n : Nat}

private theorem leads_barrier (at_ : serve pc = barrier) (small : n ≤ 64) :
    Barrier (program serve) pc n := by
  intro S r m _
  refine leads_serve at_ .refl (Grows.refl.returned rfl rfl ⟨?_, ?_, fun x hit => ?_⟩)
  · intro k mem
    refine ite_eq_right ?_
    rintro rfl
    revert mem
    decide
  · refine ⟨⟨show 0x10000040 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩, ?_, fun i lt => ?_⟩
    · change 0x10000040 + n ≤ _
      omega
    · change 0x10000040 + n ≤ _
      omega
    · change 0x10000000 ≤ (buffer + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change 0x10000000 ≤ (0x10000040 + i % 2 ^ 64) % 2 ^ 64
      dsimp only at lt
      omega
  · have hit : (x - buffer).toNat < n := hit
    refine ⟨?_, fun mine => ?_, fun live => live.2 (lt_of_lt_of_le hit small)⟩
    · change 0x10000000 ≤ x.toNat
      bv_omega
    · have mine : (x - counter).toNat < 8 := mine
      bv_omega

/-- The simple library meets the contracts of the runtime. -/
theorem runtime (new : serve 0x29c90#64 = newObject) (one : serve 0x81b30#64 = barrier)
    (two : serve 0x81b40#64 = barrier) (four : serve 0x81b60#64 = barrier) :
    Runtime (program serve) where
  flag := ⟨by decide, by decide, fun _ _ => trivial⟩
  newObject S r m n al ready type size small whole dvd := by
    have eq : (readLE m (r 10) 8).toNat = n := by
      rw [read_agree (a := r 10) (n := 8) fun x hit =>
          ready.world.still x (type x (lt_of_lt_of_le hit (show 8 ≤ 48 by decide))), size,
        BitVec.toNat_ofNat]
      omega
    have room : 8 * ((n + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    have grows : Grows (r 2) [(r 2 + 8#64, 8)] 0x10000 m (take m n fun _ => 0) :=
      (take_grows room).le (by omega)
    have out : Leads (program serve).p (program serve).lib ⟨0x29c90#64, r, m⟩
        (Returned (program serve) ⟨0x29c90#64, r, m⟩ [(r 2 + 8#64, 8)] 0x10000 fun q heap =>
          Fresh (program serve) m heap [] (q 10, n) ∧
            Owned access.readable access.writable al (q 10, n) ∧ Zeros heap (q 10) n) := by
      refine leads_serve new ?_ ?_
      · simp only [newObject, eq]
        exact grows.frozen
      · simp only [newObject, eq]
        exact grows.returned rfl rfl
          ⟨take_fresh room, take_owned al dvd room, fun i lt => take_byte room lt⟩
    exact out
  barrier1 := leads_barrier one (by decide)
  barrier2 := leads_barrier two (by decide)
  barrier4 := leads_barrier four (by decide)

end BtcLean.Impl.ISA.RV64.Chain.Model
