import BtcLean.Impl.ISA.RV64.Chain.BtcdFirstSanity
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockContext
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockSanity

/-!
  # The assumptions about btcd's checkBlockSanity for a new block can hold

  Checked claims:
  * `Holds.newBlock`: a memory has a block from the network. It has stored bytes and no list
    of transactions.
  * `runs_firstSanity`: checkBlockSanity returns its verdict in a program that meets all
    assumptions at once, for each such block of moderate size, each limit below 2^256, each
    time and all flags.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide
open BtcLean.Serialize (Codec)

/-- A block without transactions. -/
def bare (b : BtcLean.Block) : BtcLean.Block := ⟨b.header, ⟨[], by decide⟩⟩

/-- The address of the stored bytes. -/
def storedAt (e : Nat) (b : BtcLean.Block) : Nat := e + (blockBytes e b).length

/-- The address of the structure btcutil.Block. -/
def newAt (e : Nat) (b : BtcLean.Block) : Nat :=
  storedAt e b + (padded (Codec.encode b)).length

/-- The block, its stored bytes and the first fields of the structure btcutil.Block. The
fields for the list lie behind these bytes. -/
def newBytes (e : Nat) (b : BtcLean.Block) : List (BitVec 8) :=
  blockBytes e b ++ (padded (Codec.encode b) ++ (le 8 e ++
    (sliceBytes (storedAt e b) (Codec.encode b).length ++ le 40 0)))

/-- The size of these bytes. -/
theorem newBytes_length (e : Nat) (b : BtcLean.Block) :
    e + (newBytes e b).length = newAt e b + 72 := by
  simp only [newBytes, newAt, storedAt, List.length_append, le_length, sliceBytes_length]
  omega

/-- The structure lies at a multiple of eight. -/
theorem newAt_even (e : Nat) (b : BtcLean.Block) (even : e % 8 = 0) : newAt e b % 8 = 0 := by
  have one : (b.header.prevBlockHash.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.prevBlockHash.2
  have two : (b.header.merkleRoot.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.merkleRoot.2
  have txs := pointers_even txBytes_even b.txs.val (e + 128)
  have stored := padded_even (Codec.encode b)
  have body : (blockBytes e b).length = 128 + (pointers txBytes (e + 128) b.txs.val).length := by
    simp only [blockBytes, List.length_append, le_length, sliceBytes_length, one, two]
    omega
  rw [newAt, storedAt]
  omega

/-- A number of zero bytes. -/
theorem read_zero {m : Memory} {a : Word} {n : Nat} (le_ : n ≤ 8)
    (zero : ∀ x, Hits (a, n) x → m x = 0) : readLE m a n = 0#64 := by
  rw [read_agree (heap := m) (m := fun _ => 0) zero]
  clear zero
  interval_cases n <;> simp [readLE]

/-- The bytes are a block from the network. -/
theorem Holds.newBlock {S : Given} {e : Nat} {b : BtcLean.Block}
    (h : Holds S e (newBytes e b)) (even : e % 8 = 0) (pos : 0 < e)
    (low : newAt e b + 104 ≤ 0x10000000)
    (cells : Owned simple.p.readable simple.p.writable 8 (BitVec.ofNat 64 (newAt e b + 72), 32))
    (zero : ∀ x, Hits (BitVec.ofNat 64 (newAt e b + 72), 32) x → S.start x = 0) :
    NewBlockAt simple S S.start (BitVec.ofNat 64 (newAt e b)) b ∧
      readLE S.start (BitVec.ofNat 64 (newAt e b) + 16#64) 8 ≠ 0#64 := by
  have h1 : Holds S (storedAt e b) _ := h.right
  have h2 : Holds S (newAt e b) _ := h1.right
  have h3 := h2.right.left
  have big : storedAt e b + (Codec.encode b).length ≤ newAt e b := by
    simp only [newAt, padded, List.length_append, List.length_map]
    omega
  have near : e ≤ storedAt e b := Nat.le_add_right _ _
  have ptr : S.data (BitVec.ofNat 64 (newAt e b)) = BitVec.ofNat 64 e :=
    h2.left.number (by decide) (by omega)
  have ptr' := h3.left.number (by decide) (by omega)
  have len := h3.right.left.number (by decide) (by omega)
  have cap := h3.right.right.number (by decide) (by omega)
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at ptr' len cap
  have at_ : (BitVec.ofNat 64 (newAt e b)).toNat = newAt e b := by
    rw [BitVec.toNat_ofNat]
    omega
  have place (o : Nat) : BitVec.ofNat 64 (newAt e b) + BitVec.ofNat 64 o =
      BitVec.ofNat 64 (newAt e b + o) := (BitVec.ofNat_add ..).symm
  have inner {o n : Nat} (le_ : 72 ≤ o) (fit : o + n ≤ 104) (x : Word)
      (hit : Hits (BitVec.ofNat 64 (newAt e b + o), n) x) : S.start x = 0 := zero x (by
    have := hits_nat hit (by omega)
    change (x - BitVec.ofNat 64 (newAt e b + 72)).toNat < 32
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega)
  have eighty : 80 ≤ (Codec.encode b).length := by
    change 80 ≤ (Codec.encode b.header ++ BtcLean.Serialize.encodeCountedList b.txs).length
    rw [List.length_append, b.header.encode_length]
    omega
  have stored : readLE S.start (BitVec.ofNat 64 (newAt e b) + 16#64) 8 =
      BitVec.ofNat 64 (Codec.encode b).length := by
    rw [place]
    exact len
  refine ⟨⟨⟨?_, ?_, fun _ _ => trivial⟩, ?_, fun x hit => .inl ?_, h2.within ?_, ?_,
    .inr ⟨_, ?_, ?_, ?_, ?_, le_rfl, by omega⟩, ?_, ?_⟩, fun none => ?_⟩
  · dsimp only
    rw [at_]
    exact newAt_even e b even
  · dsimp only
    omega
  · rw [place]
    exact cells
  · rw [place] at hit
    have := hits_nat hit (by omega)
    change x.toNat < 0x20000000
    omega
  · simp only [List.length_append, le_length, sliceBytes_length]
    omega
  · rw [ptr]
    exact h.left.block b even
  · rw [place, ptr']
    exact h1.left.left.map
  · rw [place, ptr']
    intro none
    have := congrArg BitVec.toNat none
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [place, ← BitVec.ofNat_add]
    exact len
  · rw [place, ← BitVec.ofNat_add]
    exact cap
  · rw [place]
    exact read_zero (by decide) (inner (by decide) (by decide))
  · rw [place]
    exact read_zero (by decide) (inner (by decide) (by decide))
  · have := congrArg BitVec.toNat (stored.symm.trans none)
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- The cost of the check in the simple program. -/
theorem firstCost_le {txs : List Tx} (few : txs.length ≤ 50) (scripts : scriptCount txs ≤ 300)
    (size : (txs.map Tx.strippedSize).sum ≤ 0x100000) :
    firstCost simple sets txs ≤ 0x8000000 := by
  have fee : simple.fee = 0x10000 := rfl
  have := sanityCost_le few scripts size
  rw [sanityCost, fee] at this
  rw [firstCost, fee]
  omega

/-- The end of the inputs. -/
theorem restAt_end (limit : Nat) (b : BtcLean.Block) (more : List (BitVec 8)) :
    restAt limit b + more.length = 0x0f001000 + (boxedInput limit b more).length := by
  simp only [restAt, rawsAt, msgAt, linksAt, boxedInput, blockBox, List.length_append,
    boxLinks_length, le_length, sliceBytes_length]
  omega

/-- checkBlockSanity returns in this program for a block from the network. So its theorem
says something. -/
theorem runs_firstSanity (b : BtcLean.Block) (limit : Nat) (less : limit < 2 ^ 256) (flags : Word)
    (now : Nat) (soon : now < 2 ^ 40) (few : b.txs.val.length ≤ 50)
    (scripts : scriptCount b.txs.val ≤ 300) (size : b.size ≤ 0x100000)
    (small : (boxedInput limit (bare b) (newBytes (restAt limit (bare b)) b)).length ≤ 0xff000) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      NewBlockAt G S m (r 10) b ∧ readLE S.start (r 10 + 16#64) 8 ≠ 0#64 ∧ r 14 = flags ∧
      Leads G.p G.lib ⟨btcdRV64BlockSanityBase, r, m⟩ (Returned G ⟨btcdRV64BlockSanityBase, r, m⟩
        [(r 2 + 8#64, 40), (r 10 + 72#64, 32)] (firstCost G sets b.txs.val)
        (FirstVerdict G S m (r 10) b limit (r 14 &&& 2#64 == 0#64) (· = now))) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  generalize start : restAt limit (bare b) = e at small
  have even : e % 8 = 0 := start ▸ restAt_even limit (bare b)
  have stop : e + (newBytes e b).length = 0x0f001000 +
      (boxedInput limit (bare b) (newBytes e b)).length := start ▸ restAt_end ..
  have pos : 0 < e := by
    rw [← start, restAt, rawsAt, msgAt, linksAt]
    omega
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed (bare b) limit less (newBytes e b)
    (show 0 ≤ 0x1000 by decide) (small.trans (by decide))
    (fun k => if k = 10 then BitVec.ofNat 64 (newAt e b) else if k = 11 then 0x0f001068#64 else
      if k = 12 then 0x5d9970#64 else if k = 13 then BitVec.ofNat 64 now else flags)
    (spill := 40) (depth := 584 + 576) (by decide) (by decide) (firstCost_le few scripts sum)
  have one : r 10 = BitVec.ofNat 64 (newAt e b) := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = 0x0f001068#64 := args 11 (by decide) (by decide) (by decide)
  have three : r 12 = 0x5d9970#64 := args 12 (by decide) (by decide) (by decide)
  have four : r 13 = BitVec.ofNat 64 now := args 13 (by decide) (by decide) (by decide)
  have five : r 14 = flags := args 14 (by decide) (by decide) (by decide)
  have libs := call.libs (r 13)
  have clock : (r 13).toNat % 2 ^ 40 = now := by
    rw [four, BitVec.toNat_ofNat]
    omega
  rw [clock] at libs
  obtain ⟨d, len, cap, max⟩ := call.max
  obtain rfl : bs = [] := List.length_eq_zero_iff.mp call.caches.length_eq
  have ready := call.behind 32 (by decide)
  have cells := call.words
  have zero := call.zero
  have rest := call.rest
  rw [start, newBytes_length] at ready cells zero
  rw [start] at rest
  rw [newBytes_length] at stop
  have aligned := newAt_even e b even
  have ⟨box, filled⟩ := rest.newBlock even pos (by omega)
    (cells (by omega) 32 (by decide)) fun x hit =>
    zero x (Nat.lt_of_lt_of_le (m := 32) hit (show 32 ≤ 4096 by decide))
  rw [← one] at box filled
  rw [← two] at max
  rw [show BitVec.ofNat 64 (newAt e b + 72) = r 10 + 72#64 by rw [one, BitVec.ofNat_add]] at ready
  refine ⟨simple, S, r, S.start, box, filled, five, leads_firstSanity libs call.code ready call.args
    box max three rfl (by omega)⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
