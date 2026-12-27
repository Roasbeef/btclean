import BtcLean.Impl.ISA.RV64.Chain.Model.Digits
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # A simple runtime on x86-64

  Checked claims:
  * `leads_take`: a function that returns a new object meets a contract.
  * `runtime`: the simple library meets all contracts of the runtime.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (access heap Grows next take buffer counter number_bytes
  take_grows take_byte)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `newobject` reads the size from the type. -/
def newObject (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else s.regs k)
    (take s.mem (readLE s.mem (s.regs 0) 8).toNat fun _ => 0)

/-- `gcWriteBarrier` returns the buffer. -/
def barrier (s : State) : State := back s (fun k => if k = 11 then buffer else s.regs k) s.mem

/-- `makeslice` multiplies the size of an element by the capacity. -/
def makeSlice (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else s.regs k)
    (take s.mem ((readLE s.mem (s.regs 0) 8).toNat * (s.regs 1).toNat) fun _ => 0)

/-- `convT` copies a value of the size in the type. -/
def box (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else s.regs k)
    (take s.mem (readLE s.mem (s.regs 0) 8).toNat fun i => s.mem (s.regs 3 + BitVec.ofNat 64 i))

/-- `convT32` and `convT64` store the low `n` bytes of the argument. -/
def boxWord (n : Nat) (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else s.regs k)
    (take s.mem n fun i => BitVec.ofNat 8 ((s.regs 0).toNat / 256 ^ i))

/-- `fmt.Sprintf` returns an empty string. -/
def print (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else if k = 3 then 0#64 else s.regs k) s.mem

/-- A function that does nothing, for `Debugf` and `wbMove`. -/
def silent (s : State) : State := back s s.regs s.mem

/-- A function that only returns nil. -/
def nothing (s : State) : State := back s (fun k => if k = 0 then 0#64 else s.regs k) s.mem

/-- `memmove` copies bytes. -/
def move (s : State) : State :=
  back s s.regs fun x =>
    if (x - s.regs 0).toNat < (s.regs 1).toNat then s.mem (s.regs 3 + (x - s.regs 0))
    else s.mem x

variable {serve : Word → State → State} {pc fs : Word} {n al depth cost : Nat} {S : Given}
  {r : Nat → Word} {f : Flags} {m : Memory} {rs l : List (Word × Nat)} {byte : Nat → BitVec 8}
  {g : State → State}

/-- The write barrier meets its contract. -/
theorem leads_barrier (at_ : serve pc = barrier) (small : n ≤ 64) :
    Barrier (program serve) pc n := by
  intro S r f m fs ready
  refine leads_back at_ rfl ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨fun k mem => ?_, ?_, ?_⟩
  · simp only [barrierKeeps, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl
  · refine Low.owned (fun x hit => ?_) ⟨⟨show 0x10000040 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩,
      ?_, fun i lt => ?_⟩
    · have hit : (x - buffer).toNat < n := hit
      change x.toNat < 2 ^ 47
      bv_omega
    · change 0x10000040 + n ≤ _
      omega
    · change 0x10000040 + n ≤ _
      omega
    · change 0x0f001000 ≤ (buffer + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change 0x0f001000 ≤ (0x10000040 + i % 2 ^ 64) % 2 ^ 64
      dsimp only at lt
      omega
  · intro x hit
    have hit : (x - buffer).toNat < n := hit
    refine ⟨⟨?_, ?_⟩, fun mine => ?_, fun live => live.2 (lt_of_lt_of_le hit small)⟩
    · change x.toNat < 2 ^ 47
      bv_omega
    · change 0x0f001000 ≤ x.toNat
      bv_omega
    · have mine : (x - counter).toNat < 8 := mine
      bv_omega

private theorem type_size (ready : Ready (program serve) S r m rs l depth cost)
    (type : Within S.I (r 0, 48)) (size : readLE S.start (r 0) 8 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) : (readLE m (r 0) 8).toNat = n := by
  rw [read_agree (a := r 0) (n := 8) fun x hit =>
    ready.world.still x (type x (lt_of_lt_of_le hit (show 8 ≤ 48 by decide))), size,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- A function that returns a new object with the bytes `byte`. -/
theorem leads_take (at_ : serve pc = g)
    (eq : g ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩ (fun k => if k = 0 then next m else r k)
      (take m n byte))
    (ready : Ready (program serve) S r m rs l depth cost) (enough : n + 7 ≤ cost)
    (dvd : 8 % al = 0) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ rs cost fun q heap =>
        Fresh (program serve).base m heap [] (q 0, n) ∧
          Owned (reads access) (writes access) al (q 0, n) ∧
          ∀ i < n, heap (q 0 + BitVec.ofNat 64 i) = byte i) := by
  have room : 8 * ((n + 7) / 8) ≤ heap.room m := by
    have : cost ≤ heap.room m := ready.room
    omega
  exact leads_back at_ eq ready ((take_grows room).le (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨take_fresh room, take_owned al dvd room, fun i lt => take_byte room lt⟩

private theorem leads_box (at_ : serve pc = box) : Box (program serve) pc := by
  intro S r f m fs n al ready type size small _ dvd _
  refine leads_take at_ ?_ ready (le_trans (Nat.add_le_add_right small 7)
    (show 4096 + 7 ≤ 0x10000 by decide)) dvd
  simp only [box, type_size ready type size (by omega)]

private theorem leads_boxWord (at_ : serve pc = boxWord n) (dvd : 8 % n = 0) (some : 0 < n)
    (small : n ≤ 8) : BoxWord (program serve) pc n := by
  intro S r f m fs ready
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

private theorem leads_move (at_ : serve pc = move) (size : r 1 = BitVec.ofNat 64 n)
    (ready : Ready (program serve) S r m ((r 0, n) :: rs) l depth 0) (small : n < 2 ^ 32) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ ((r 0, n) :: rs) 0 fun _ heap =>
        Copy m heap (r 0) (r 3) n) := by
  have eq : (r 1).toNat = n := by
    rw [size, BitVec.toNat_ofNat]
    omega
  refine leads_back at_ rfl ready (grows_stores (S := S) (serve := serve) (w := [(r 0, n)])
    (fun x off => ?_) (fun s mem => ?_) fun s mem => ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun i lt => ?_
  · refine ite_eq_right ?_
    dsimp only
    rw [eq]
    exact outside_iff.mp off _ (.head _)
  · obtain rfl := List.mem_singleton.mp mem
    exact ready.able _ (.head _)
  · obtain rfl := List.mem_singleton.mp mem
    exact .head _
  · have at_ : r 0 + BitVec.ofNat 64 i - r 0 = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [at_, eq]
    rw [ite_eq_left (by rw [BitVec.toNat_ofNat]; omega)]

/-- The simple library meets the contracts of the runtime. -/
theorem runtime (new : serve 0x421c20#64 = newObject) (one : serve 0x4901e0#64 = barrier)
    (two : serve 0x490200#64 = barrier) (three : serve 0x490220#64 = barrier)
    (four : serve 0x490240#64 = barrier) (five : serve 0x490260#64 = barrier)
    (moved : serve 0x4223c0#64 = silent)
    (slice : serve 0x48adc0#64 = makeSlice) (conv : serve 0x41de00#64 = box)
    (noptr : serve 0x41de80#64 = box) (conv32 : serve 0x41df80#64 = boxWord 4)
    (conv64 : serve 0x485e20#64 = boxWord 8) (copy : serve 0x490940#64 = move)
    (text : serve 0x4f2660#64 = print) :
    Runtime (program serve) where
  flag := ⟨by decide, by decide, fun i lt => ⟨by
    change (barrierFlag + BitVec.ofNat 64 i).toNat < 2 ^ 47
    dsimp only at lt
    bv_omega, trivial⟩⟩
  newObject S r f m fs n al ready type size small _ dvd := by
    refine leads_take new ?_ ready (le_trans (Nat.add_le_add_right small 7)
      (show 4096 + 7 ≤ 0x10000 by decide)) dvd
    simp only [newObject, type_size ready type size (by omega)]
  barrier1 := leads_barrier one (by decide)
  barrier2 := leads_barrier two (by decide)
  barrier3 := leads_barrier three (by decide)
  barrier4 := leads_barrier four (by decide)
  barrier5 := leads_barrier five (by decide)
  barrierMove S r f m fs n ready _ _ _ _ _ :=
    leads_back moved rfl ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial
  makeSlice S r f m fs n len cap al ready type size _ room few _ many _ _ dvd := by
    refine leads_take slice ?_ ready ?_ dvd
    · simp only [makeSlice, type_size ready type size (by omega), room, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    · change _ ≤ 0x10000 + _
      omega
  convT := leads_box conv
  convTnoptr := leads_box noptr
  convT32 := leads_boxWord conv32 (by decide) (by decide) (by decide)
  convT64 := leads_boxWord conv64 (by decide) (by decide) (by decide)
  memmove S r f m fs n ready size small _ _ := leads_move copy size ready small
  sprintf S r f m fs l k ready _ _ _ _ _ _ :=
    leads_back text rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨Nat.zero_le _, fun _ hit => absurd hit (Nat.not_lt_zero _),
        take_owned (m := m) (n := 0) 1 rfl (Nat.zero_le _)⟩

end BtcLean.Impl.ISA.X86.Chain.Model
