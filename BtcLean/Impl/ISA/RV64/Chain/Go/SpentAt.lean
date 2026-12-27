import BtcLean.Chainstate.Coin
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The spent coins of a block in btcd

  btcd keeps the coins that a block spends in a slice of SpentTxOut. Each element has 40 bytes:
  the amount, the slice of the script, the height and the coinbase flag. A function that
  connects transactions gets a pointer to the slice header and appends to it. The pointer is
  nil if the caller does not need the coins.

  Checked claims:
  * `SpentAt.same`: the coins stay while their memory does.
  * `SpentAt.push`: the slice has one more coin.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The structure at `a` has this coin. -/
structure SpentOutAt (G : Program) (S : Given) (m : Memory) (a : Word) (c : Coin) : Prop where
  /-- The amount. -/
  amount : readLE m a 8 = BitVec.ofNat 64 c.output.value.toNat
  /-- The script. -/
  script : Text G S (readLE m (a + 8#64) 8) c.output.scriptPubKey.code.val
  /-- Its length. -/
  len : readLE m (a + 16#64) 8 = BitVec.ofNat 64 c.output.scriptPubKey.code.val.length
  /-- The capacity of its slice. -/
  room : ∃ n, readLE m (a + 24#64) 8 = BitVec.ofNat 64 n ∧
    c.output.scriptPubKey.code.val.length ≤ n ∧ n < 2 ^ 63
  /-- The height of the block. -/
  height : readLE m (a + 32#64) 4 = BitVec.ofNat 64 c.provenance.height
  /-- It is a positive number of 32 bits or zero. -/
  low : c.provenance.height < 2 ^ 31
  /-- The transaction is a coinbase. -/
  first : readLE m (a + 36#64) 1 = if c.provenance.coinbase then 1#64 else 0#64

/-- The slice header at `h` has these coins, and it has room for `n` more. The array is at `d`
and has room for `N` coins. -/
structure SpentSlice (G : Program) (S : Given) (m : Memory) (h d : Word) (l : List Coin)
    (n N : Nat) : Prop where
  /-- The header is not nil. -/
  some : h ≠ 0#64
  /-- The header can be written. -/
  head : Owned G.p.readable G.p.writable 8 (h, 24)
  /-- The array can be written. -/
  cells : Owned G.p.readable G.p.writable 8 (d, 40 * N)
  /-- They do not overlap. -/
  apart : Apart (h, 24) (d, 40 * N)
  /-- The size of the array is far below the size of the memory. -/
  small : N < 2 ^ 32
  /-- There is enough room. -/
  room : l.length + n ≤ N
  /-- The address of the array. -/
  data : readLE m h 8 = d
  /-- The length. -/
  len : readLE m (h + 8#64) 8 = BitVec.ofNat 64 l.length
  /-- The capacity. -/
  cap : readLE m (h + 16#64) 8 = BitVec.ofNat 64 N
  /-- The coins. -/
  coins : ∀ (i : Nat) (lt : i < l.length), SpentOutAt G S m (d + BitVec.ofNat 64 (40 * i)) l[i]

/-- The pointer `h` is nil, or it points to a slice with these coins and with room for `n` more.
The slice lies in the ranges `zs`. -/
def SpentAt (G : Program) (S : Given) (m : Memory) (h : Word) (zs : List (Word × Nat))
    (l : List Coin) (n : Nat) : Prop :=
  (h = 0#64 ∧ zs = []) ∨
    ∃ d N, zs = [(h, 24), (d, 40 * N)] ∧ SpentSlice G S m h d l n N

variable {G : Program} {S : Given} {m heap : Memory} {a h d : Word} {c : Coin} {l : List Coin}
  {zs : List (Word × Nat)} {n N : Nat}

/-- A coin stays while its memory does. -/
theorem SpentOutAt.same (one : SpentOutAt G S m a c) (same : Same (a, 40) m heap) :
    SpentOutAt G S heap a c where
  amount := (same.read (by region)).trans one.amount
  script := by rw [same.read (by region)]; exact one.script
  len := (same.read (by region)).trans one.len
  room := by rw [same.read (by region)]; exact one.room
  height := (same.read (by region)).trans one.height
  low := one.low
  first := (same.read (by region)).trans one.first

/-- A copy is the same coin. -/
theorem SpentOutAt.copy {b : Word} (one : SpentOutAt G S m a c) (copy : Copy m heap b a 40) :
    SpentOutAt G S heap b c :=
  have eq (off w : Nat) (le : off + w ≤ 40) : readLE heap (b + BitVec.ofNat 64 off) w =
      readLE m (a + BitVec.ofNat 64 off) w := read_copied fun i lt => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copy _ (by omega)
  { amount := (read_copied fun i lt => copy i (by omega)).trans one.amount
    script := by rw [eq 8 8 (by decide)]; exact one.script
    len := (eq 16 8 (by decide)).trans one.len
    room := by rw [eq 24 8 (by decide)]; exact one.room
    height := (eq 32 4 (by decide)).trans one.height
    low := one.low
    first := (eq 36 1 (by decide)).trans one.first }

/-- An element is a part of the array. -/
theorem spent_part {i : Nat} (lt : i < N) (small : N < 2 ^ 32) :
    Part (d + BitVec.ofNat 64 (40 * i), 40) (d, 40 * N) :=
  part_of .add .base (by
    have off : (BitVec.ofNat 64 (40 * i) - 0).toNat = 40 * i := by
      simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
      omega
    omega)

/-- An element can be written if the array can. -/
theorem spent_owned {i : Nat} {read write : Word → Prop} (lt : i < N) (small : N < 2 ^ 32)
    (own : Owned read write 8 (d, 40 * N)) :
    Owned read write 8 (d + BitVec.ofNat 64 (40 * i), 40) := by
  have off : (BitVec.ofNat 64 (40 * i) - 0).toNat = 40 * i := by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
    omega
  have near : (BitVec.ofNat 64 (40 * i) - 0).toNat + 40 ≤ 40 * N := by omega
  exact ⟨⟨aligned_of .add .base own.aligned rfl rfl (by omega), span_of .add .base near own.read⟩,
    span_of .add .base near own.write⟩

/-- Two elements do not overlap. -/
theorem spent_apart {i j : Nat} (ne : i ≠ j) (lt : i < N) (lt' : j < N) (small : N < 2 ^ 32) :
    Apart (d + BitVec.ofNat 64 (40 * i), 40) (d + BitVec.ofNat 64 (40 * j), 40) := by
  have near {k : Nat} {x : Word} (lt : k < N) (hit : Hits (d + BitVec.ofNat 64 (40 * k), 40) x) :
      40 * k ≤ (x - d).toNat ∧ (x - d).toNat < 40 * k + 40 := by
    have hit : (x - (d + BitVec.ofNat 64 (40 * k))).toNat < 40 := hit
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 40 * k)
      (by omega)] at hit
    have := (x - d).isLt
    omega
  intro x one two
  have one := near lt one
  have two := near lt' two
  omega

/-- The coins stay while their memory does. -/
theorem SpentSlice.same (one : SpentSlice G S m h d l n N)
    (same : ∀ s ∈ [(h, 24), (d, 40 * N)], Same s m heap) : SpentSlice G S heap h d l n N :=
  have head : Same (h, 24) m heap := same _ (.head _)
  have cells := same _ (.tail _ (.head _))
  { one with
    data := (head.read (by region)).trans one.data
    len := (head.read (by region)).trans one.len
    cap := (head.read (by region)).trans one.cap
    coins := fun i lt => (one.coins i lt).same fun x hit => cells x
      (spent_part (by have := one.room; omega) one.small x hit) }

/-- The coins stay while their memory does. -/
theorem SpentAt.same (one : SpentAt G S m h zs l n) (same : ∀ s ∈ zs, Same s m heap) :
    SpentAt G S heap h zs l n := by
  rcases one with ⟨rfl, rfl⟩ | ⟨d, N, rfl, one⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨d, N, rfl, one.same same⟩

/-- The slice has room for fewer coins. -/
theorem SpentAt.fewer {k : Nat} (one : SpentAt G S m h zs l n) (le : k ≤ n) :
    SpentAt G S m h zs l k := by
  rcases one with ⟨rfl, rfl⟩ | ⟨d, N, rfl, one⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨d, N, rfl, { one with room := by have := one.room; omega }⟩

/-- The slice has one more coin. -/
theorem SpentSlice.push (one : SpentSlice G S m h d l (n + 1) N)
    (data : readLE heap h 8 = d) (len : readLE heap (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1))
    (cap : readLE heap (h + 16#64) 8 = BitVec.ofNat 64 N)
    (same : ∀ s, Part s (d, 40 * N) → Apart s (d + BitVec.ofNat 64 (40 * l.length), 40) →
      Same s m heap)
    (new : SpentOutAt G S heap (d + BitVec.ofNat 64 (40 * l.length)) c) :
    SpentSlice G S heap h d (l ++ [c]) n N :=
  have room := one.room
  { one with
    room := by rw [List.length_append]; simp only [List.length_singleton]; omega
    data
    len := by rw [len, List.length_append]; rfl
    cap
    coins := fun i lt => by
      rw [List.length_append] at lt
      simp only [List.length_singleton] at lt
      by_cases last : i = l.length
      · subst last
        rw [List.getElem_concat_length rfl]
        exact new
      · rw [List.getElem_append_left (by omega)]
        exact (one.coins i (by omega)).same
          (same _ (spent_part (by omega) one.small) (spent_apart last (by omega) (by omega)
            one.small)) }

end BtcLean.Impl.ISA.RV64.Go
