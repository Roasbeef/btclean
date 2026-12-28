import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime
import BtcLean.Impl.ISA.RV64.Decode.DecodeLibrary
import BtcLean.Impl.ISA.RV64.Decode.ScriptPools

/-!
  # Simple pools for btcd's block reader

  These pools are always empty. A send does not succeed, a returned object is never used again, and
  each request gets a new object from the heap.

  Checked claims:

  * `scriptPools`: these functions meet the contracts of the pools.
  * `decodeLibrary`: the simple library meets the contracts of the other functions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go Chain.Model

/-- The address of the structure for the class `i`. -/
def poolAt (i : Nat) : Word := BitVec.ofNat 64 (0x0e001000 + 64 * i)

/-- A send or a receive that finds no partner. X10 says so. -/
def decline (s : State) : State := ⟨s.regs 1, fun k => if k = 10 then 0#64 else s.regs k, s.mem⟩

/-- A new object with these words and zeros behind them. -/
def record (m : Memory) (n : Nat) (words : List Word) : Memory :=
  take m n fun i => BitVec.ofNat 8 ((words[i / 8]?.getD 0#64).toNat / 256 ^ (i % 8))

/-- `Pool.Get` makes a new object. The address of the pool gives its kind. -/
def fetch (s : State) : State :=
  if s.regs 10 = arenaPool then
    ⟨s.regs 1, fun k => if k = 10 then arenaType else if k = 11 then next s.mem else s.regs k,
      record s.mem 72 []⟩
  else
    let size := chunkSize (((s.regs 10).toNat - 0x0e001008) / 64)
    let len := BitVec.ofNat 64 size
    ⟨s.regs 1, fun k => if k = 10 then chunkType else if k = 11 then next s.mem else s.regs k,
      record s.mem (24 + size) [next s.mem + 24#64, len, len]⟩

/-- `convTstring` stores the address and the length of a string. -/
def boxString (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k,
    record s.mem 16 [s.regs 10, s.regs 11]⟩

variable {serve : Word → State → State} {m : Memory} {n : Nat} {words : List Word}

private theorem next_at (m : Memory) : (next m).toNat = 0x10000100 + 8 * used m := by
  have := used_le m
  rw [next, BitVec.toNat_ofNat]
  omega

/-- The words of a new object. -/
theorem record_word (room : 8 * ((n + 7) / 8) ≤ heap.room m) {i : Nat} (lt : 8 * i + 8 ≤ n) :
    readLE (record m n words) (next m + BitVec.ofNat 64 (8 * i)) 8 = words[i]?.getD 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [readLE_toNat _ _ le_rfl]
  refine (number_bytes (v := (words[i]?.getD 0#64).toNat) fun j less => ?_).trans
    (Nat.mod_eq_of_lt (BitVec.isLt _))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, record, take_byte room (by omega),
    show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

private theorem room_for {S : Given} {r : Nat → Word} {rs l : List (Word × Nat)} {depth cost : Nat}
    (ready : Ready (program serve) S r m rs l depth cost) (enough : n + 7 ≤ cost) :
    8 * ((n + 7) / 8) ≤ heap.room m := by
  have : cost ≤ heap.room m := ready.room
  omega

/-- A function that declines meets each contract that allows it. -/
theorem leads_decline {pc : Word} {r : Nat → Word} {rs : List (Word × Nat)} {cost : Nat}
    {out : (Nat → Word) → Memory → Prop} (at_ : serve pc = decline)
    (ok : ∀ q heap, q 10 = 0#64 → out q heap) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ rs cost out) :=
  leads_serve at_ .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl (ok _ _ rfl))

/-- A function that forgets the ranges that it gets. -/
theorem leads_forget {pc : Word} {r : Nat → Word} {rs gs : List (Word × Nat)} {cost : Nat}
    (at_ : serve pc = silent) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Gave (program serve) ⟨pc, r, m⟩ rs gs cost fun _ _ => True) :=
  leads_serve at_ .refl (((Grows.refl.le (Nat.zero_le _)).returned rfl rfl trivial).gave gs)

/-- A new object is not a part of itself behind its first bytes. -/
private theorem halves {a : Word} {k l : Nat} (small : k + l < 2 ^ 63) :
    Apart (a, k) (a + BitVec.ofNat 64 k, l) := fun x one two => by
  have one : (x - a).toNat < k := one
  have two : (x - (a + BitVec.ofNat 64 k)).toNat < l := two
  bv_omega

/-- The simple pools meet their contracts. -/
theorem scriptPools (send : serve 0x234e0#64 = decline) (receive : serve 0x23518#64 = decline)
    (put : serve 0x8aa50#64 = silent) (get : serve 0x8aae0#64 = fetch) :
    ScriptPools (program serve) poolAt where
  send S r m c i _ _ _ _ _ _ _ :=
    (leads_decline send fun q heap (zero : q 10 = 0#64) => by rw [zero]; rfl).mono fun _ => .inl
  put S r m c i _ _ _ _ _ _ := leads_forget put
  receive S r m i _ _ _ _ _ :=
    leads_decline receive fun q heap (zero : q 10 = 0#64) some => absurd (by rw [zero]; rfl) some
  get S r m i few ready at_ := by
    have large : chunkSize i ≤ 4194304 := by
      unfold chunkSize
      split <;> decide
    have cost : (program serve).fee + 2 * chunkSize i = 0x10000 + 2 * chunkSize i := rfl
    have room := room_for (n := 24 + chunkSize i) ready (by omega)
    have near := next_at m
    have base : (r 10).toNat = 0x0e001008 + 64 * i := by
      rw [at_, poolAt, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      omega
    have other : r 10 ≠ arenaPool := fun eq => by
      rw [eq] at base
      change 0xa77540 = _ at base
      omega
    have kind : ((r 10).toNat - 0x0e001008) / 64 = i := by omega
    generalize hw : [next m + 24#64, BitVec.ofNat 64 (chunkSize i),
      BitVec.ofNat 64 (chunkSize i)] = words
    have eq : fetch ⟨0x8aae0#64, r, m⟩ = ⟨r 1, fun k => if k = 10 then chunkType else
        if k = 11 then next m else r k, record m (24 + chunkSize i) words⟩ := by
      simp only [fetch, ite_eq_right other, kind, hw]
    have grows : Grows (r 2) [(r 2 + 8#64, 8)] ((program serve).fee + 2 * chunkSize i) m
        (record m (24 + chunkSize i) words) := (take_grows room).le (by omega)
    have fresh := take_fresh (serve := serve) (old := []) (f := fun j =>
      BitVec.ofNat 8 ((words[j / 8]?.getD 0#64).toNat / 256 ^ (j % 8))) room
    have own := take_owned (m := m) 8 rfl room
    have first := record_word (words := words) room (i := 0) (by omega)
    have second := record_word (words := words) room (i := 1) (by omega)
    have third := record_word (words := words) room (i := 2) (by omega)
    subst hw
    have used := used_le m
    have front : Part (next m, 24) (next m, 24 + chunkSize i) := fun x hit => by
      have hit : (x - next m).toNat < 24 := hit
      change (x - next m).toNat < 24 + chunkSize i
      omega
    have back : Part (next m + 24#64, chunkSize i) (next m, 24 + chunkSize i) := fun x hit => by
      have hit : (x - (next m + 24#64)).toNat < chunkSize i := hit
      change (x - next m).toNat < 24 + chunkSize i
      bv_omega
    refine leads_served ((congrFun get _).trans eq) grows.frozen (grows.returned rfl rfl
      ⟨rfl, ⟨next m, next m + 24#64, chunkSize i⟩, ⟨⟨few, rfl, ?_, ?_, ?_, ?_, ?_⟩,
        fresh.part front, fresh.part back, ?_⟩, rfl⟩)
    · have fits : (next m).toNat + 24 ≤ 2 ^ 64 := by omega
      exact ⟨⟨own.aligned, span_inside own.read front fits⟩, span_inside own.write front fits⟩
    · have fits : (next m + 24#64).toNat + chunkSize i ≤ 2 ^ 64 := by bv_omega
      exact ⟨⟨Nat.mod_one _, span_inside own.read back fits⟩, span_inside own.write back fits⟩
    · simpa using first
    · simpa using second
    · simpa using third
    · exact halves (k := 24) (show 24 + chunkSize i < 2 ^ 63 by omega)
  getArena S r m ready at_ := by
    have room := room_for (n := 72) ready (show 72 + 7 ≤ 0x10000 by decide)
    have eq : fetch ⟨0x8aae0#64, r, m⟩ = ⟨r 1, fun k => if k = 10 then arenaType else
        if k = 11 then next m else r k, record m 72 []⟩ := by
      simp only [fetch, ite_eq_left at_]
    have grows : Grows (r 2) [(r 2 + 8#64, 8)] (program serve).fee m (record m 72 []) :=
      (take_grows room).le (show 8 * ((72 + 7) / 8) ≤ 0x10000 by decide)
    have zero {i : Nat} (lt : 8 * i + 8 ≤ 72) :
        readLE (record m 72 []) (next m + BitVec.ofNat 64 (8 * i)) 8 = 0#64 := by
      simpa using record_word (words := []) room lt
    refine leads_served ((congrFun get _).trans eq) grows.frozen (grows.returned rfl rfl
      ⟨rfl, 0#64, 0, ⟨take_owned 8 rfl room, ?_, by decide,
        by simpa using zero (i := 0) (by decide),
        zero (i := 1) (by decide), zero (i := 2) (by decide), zero (i := 4) (by decide),
        zero (i := 5) (by decide), zero (i := 6) (by decide)⟩, take_fresh room,
        fun _ hit => absurd hit (Nat.not_lt_zero _), fun _ _ hit => absurd hit (Nat.not_lt_zero _)⟩)
    exact ⟨⟨rfl, by decide, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, by decide,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  putArena S r m a d cap _ _ _ _ _ _ _ := leads_forget put
  receiveBuffer S r m _ _ _ _ :=
    leads_decline receive fun q heap (zero : q 10 = 0#64) some => absurd (by rw [zero]; rfl) some
  sendBuffer S r m d _ _ _ _ _ _ _ _ :=
    (leads_decline send fun q heap (zero : q 10 = 0#64) => by rw [zero]; rfl).mono fun _ => .inl

/-- The simple library meets the contracts of the other functions. -/
theorem decodeLibrary (string : serve 0x7a3e8#64 = boxString) (text : serve 0xcccf0#64 = print) :
    DecodeLibrary (program serve) where
  convTstring S r m ready _ := by
    have room := room_for (n := 16) ready (show 16 + 7 ≤ 0x10000 by decide)
    have first := record_word (words := [r 10, r 11]) room (i := 0) (by decide)
    have second := record_word (words := [r 10, r 11]) room (i := 1) (by decide)
    have grows : Grows (r 2) [(r 2 + 8#64, 16)] (program serve).fee m
        (record m 16 [r 10, r 11]) :=
      (take_grows room).le (show 8 * ((16 + 7) / 8) ≤ 0x10000 by decide)
    exact leads_serve string grows.frozen (grows.returned rfl rfl
      ⟨take_fresh room, take_owned 8 rfl room, by simpa using first, by simpa using second⟩)
  sprintfFlag S r m p _ _ _ _ _ _ _ _ :=
    leads_serve text .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      ⟨Nat.zero_le _, fun _ hit => absurd hit (Nat.not_lt_zero _),
        take_owned (m := m) (n := 0) 1 rfl (Nat.zero_le _)⟩)

end BtcLean.Impl.ISA.RV64.Decode.Model
