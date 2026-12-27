import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Model.Digits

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

/-- `makeslice` multiplies the size of an element by the capacity. -/
def makeSlice (s : State) : State :=
  let n := (readLE s.mem (s.regs 10) 8).toNat * (s.regs 12).toNat
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k, take s.mem n fun _ => 0⟩

/-- `convT` copies a value of the size in the type. -/
def box (s : State) : State :=
  let n := (readLE s.mem (s.regs 10) 8).toNat
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k,
    take s.mem n fun i => s.mem (s.regs 11 + BitVec.ofNat 64 i)⟩

/-- `convT32` and `convT64` store the low `n` bytes of the argument. -/
def boxWord (n : Nat) (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k,
    take s.mem n fun i => BitVec.ofNat 8 ((s.regs 10).toNat / 256 ^ i)⟩

/-- `fmt.Sprintf` returns an empty string. -/
def print (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else if k = 11 then 0#64 else s.regs k, s.mem⟩

/-- A function that does nothing, for `Debugf` and `wbMove`. -/
def silent (s : State) : State := ⟨s.regs 1, s.regs, s.mem⟩

/-- A function that only returns nil. -/
def nothing (s : State) : State := ⟨s.regs 1, fun k => if k = 10 then 0#64 else s.regs k, s.mem⟩

/-- `memmove` copies bytes. -/
def move (s : State) : State :=
  ⟨s.regs 1, s.regs, fun x =>
    if (x - s.regs 10).toNat < (s.regs 12).toNat then s.mem (s.regs 11 + (x - s.regs 10))
    else s.mem x⟩

variable {serve : Word → State → State} {pc : Word} {n : Nat}

/-- The write barrier meets its contract. -/
theorem leads_barrier (at_ : serve pc = barrier) (small : n ≤ 64) :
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
    · change 0x0f001000 ≤ (buffer + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change 0x0f001000 ≤ (0x10000040 + i % 2 ^ 64) % 2 ^ 64
      dsimp only at lt
      omega
  · have hit : (x - buffer).toNat < n := hit
    refine ⟨?_, fun mine => ?_, fun live => live.2 (lt_of_lt_of_le hit small)⟩
    · change 0x0f001000 ≤ x.toNat
      bv_omega
    · have mine : (x - counter).toNat < 8 := mine
      bv_omega

private theorem type_size {G : Program} {S : Given} {r : Nat → Word} {m : Memory}
    {rs l : List (Word × Nat)} {depth cost n : Nat} (ready : Ready G S r m rs l depth cost)
    (type : Within S.I (r 10, 48)) (size : readLE S.start (r 10) 8 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) : (readLE m (r 10) 8).toNat = n := by
  rw [read_agree (a := r 10) (n := 8) fun x hit =>
    ready.world.still x (type x (lt_of_lt_of_le hit (show 8 ≤ 48 by decide))), size,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- A function that returns a new object with the bytes `f`. -/
theorem leads_take {S : Given} {r : Nat → Word} {m : Memory} {rs l : List (Word × Nat)}
    {depth cost al : Nat} {f : Nat → BitVec 8} {g : State → State} (at_ : serve pc = g)
    (eq : g ⟨pc, r, m⟩ = ⟨r 1, fun k => if k = 10 then next m else r k, take m n f⟩)
    (ready : Ready (program serve) S r m rs l depth cost) (enough : n + 7 ≤ cost)
    (dvd : 8 % al = 0) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ rs cost fun q heap =>
        Fresh (program serve) m heap [] (q 10, n) ∧
          Owned access.readable access.writable al (q 10, n) ∧
          ∀ i < n, heap (q 10 + BitVec.ofNat 64 i) = f i) := by
  have room : 8 * ((n + 7) / 8) ≤ heap.room m := by
    have : cost ≤ heap.room m := ready.room
    omega
  have grows : Grows (r 2) rs cost m (take m n f) := (take_grows room).le (by omega)
  refine leads_serve at_ ?_ ?_
  · rw [eq]
    exact grows.frozen
  · rw [eq]
    exact grows.returned rfl rfl
      ⟨take_fresh room, take_owned al dvd room, fun i lt => take_byte room lt⟩

private theorem leads_box (at_ : serve pc = box) : Box (program serve) pc := by
  intro S r m n al ready type size small _ dvd _
  refine leads_take at_ ?_ ready (le_trans (Nat.add_le_add_right small 7)
    (show 4096 + 7 ≤ 0x10000 by decide)) dvd
  simp only [box, type_size ready type size (by omega)]

private theorem leads_boxWord (at_ : serve pc = boxWord n) (dvd : 8 % n = 0) (some : 0 < n)
    (small : n ≤ 8) : BoxWord (program serve) pc n := by
  intro S r m ready
  refine (leads_take at_ rfl ready (le_trans (Nat.add_le_add_right small 7)
    (show 8 + 7 ≤ 0x10000 by decide)) dvd).mono fun t h => { h with out := ?_ }
  obtain ⟨fresh, own, bytes⟩ := h.out
  refine ⟨fresh.ne_zero some, fun x hit => ⟨(fresh x hit).2.2.1, (fresh x hit).2.1, ?_⟩,
    fun x hit _ live => ?_, own.toShown, ?_⟩
  · by_contra! both
    obtain ⟨_, mem, _⟩ := (fresh x hit).2.2.2 (ready.world.stack x both.1
      (lt_of_lt_of_le both.2 ready.stack.high))
    cases mem
  · obtain ⟨_, mem, _⟩ := (fresh x hit).2.2.2 live
    cases mem
  · rw [readLE_toNat _ _ small]
    exact number_bytes bytes

private theorem leads_move (at_ : serve 0x81cd8#64 = move) {S : Given} {r : Nat → Word}
    {m : Memory} {rs l : List (Word × Nat)} {depth : Nat} (size : r 12 = BitVec.ofNat 64 n)
    (ready : Ready (program serve) S r m ((r 10, n) :: rs) l depth 0) (small : n < 2 ^ 32) :
    Leads (program serve).p (program serve).lib ⟨0x81cd8#64, r, m⟩
      (Returned (program serve) ⟨0x81cd8#64, r, m⟩ ((r 10, n) :: rs) 0 fun _ heap =>
        ∀ i < n, heap (r 10 + BitVec.ofNat 64 i) = m (r 11 + BitVec.ofNat 64 i)) := by
  have eq : (r 12).toNat = n := by
    rw [size, BitVec.toNat_ofNat]
    omega
  have grows : Grows (r 2) ((r 10, n) :: rs) 0 m (move ⟨0x81cd8#64, r, m⟩).mem := by
    refine .stores (serve := serve) (S := S) (w := [(r 10, n)]) (fun x off => ?_)
      (fun s mem => ?_) fun s mem => ?_
    · refine ite_eq_right ?_
      dsimp only
      rw [eq]
      exact outside_iff.mp off _ (.head _)
    · obtain rfl := List.mem_singleton.mp mem
      exact ready.able _ (.head _)
    · obtain rfl := List.mem_singleton.mp mem
      exact .head _
  refine leads_serve at_ grows.frozen (grows.returned rfl rfl fun i lt => ?_)
  have at_ : r 10 + BitVec.ofNat 64 i - r 10 = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [move, at_, eq]
  rw [ite_eq_left (by rw [BitVec.toNat_ofNat]; omega)]

/-- The simple library meets the contracts of the runtime. -/
theorem runtime (new : serve 0x29c90#64 = newObject) (one : serve 0x81b30#64 = barrier)
    (two : serve 0x81b40#64 = barrier) (three : serve 0x81b50#64 = barrier)
    (four : serve 0x81b60#64 = barrier) (five : serve 0x81b70#64 = barrier)
    (moved : serve 0x2a2a8#64 = silent)
    (slice : serve 0x7e078#64 = makeSlice) (conv : serve 0x26b98#64 = box)
    (noptr : serve 0x26be8#64 = box) (conv32 : serve 0x26ca8#64 = boxWord 4)
    (conv64 : serve 0x7a0a0#64 = boxWord 8) (copy : serve 0x81cd8#64 = move)
    (text : serve 0xcc9c8#64 = print) :
    Runtime (program serve) where
  flag := ⟨by decide, by decide, fun _ _ => trivial⟩
  newObject S r m n al ready type size small _ dvd := by
    refine leads_take new ?_ ready (le_trans (Nat.add_le_add_right small 7)
      (show 4096 + 7 ≤ 0x10000 by decide)) dvd
    simp only [newObject, type_size ready type size (by omega)]
  barrier1 := leads_barrier one (by decide)
  barrier2 := leads_barrier two (by decide)
  barrier3 := leads_barrier three (by decide)
  barrier4 := leads_barrier four (by decide)
  barrier5 := leads_barrier five (by decide)
  barrierMove S r m n _ _ _ _ _ _ := leads_serve moved .refl (Grows.refl.returned rfl rfl trivial)
  makeSlice S r m n len cap al ready type size _ room few _ many _ _ dvd := by
    refine leads_take slice ?_ ready ?_ dvd
    · simp only [makeSlice, type_size ready type size (by omega), room, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    · change _ ≤ 0x10000 + _
      omega
  convT := leads_box conv
  convTnoptr := leads_box noptr
  convT32 := leads_boxWord conv32 (by decide) (by decide) (by decide)
  convT64 := leads_boxWord conv64 (by decide) (by decide) (by decide)
  memmove S r m n ready size small _ _ := leads_move copy size ready small
  sprintf S r m l k ready _ _ _ _ _ _ :=
    leads_serve text .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      ⟨Nat.zero_le _, fun _ hit => absurd hit (Nat.not_lt_zero _),
        take_owned (m := m) (n := 0) 1 rfl (Nat.zero_le _)⟩)

end BtcLean.Impl.ISA.RV64.Chain.Model
