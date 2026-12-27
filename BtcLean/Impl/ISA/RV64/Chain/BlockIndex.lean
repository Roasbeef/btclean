import BtcLean.Block.BlockHash
import BtcLean.Consensus.Ancestor
import BtcLean.Consensus.Pow.Work
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The block index in the memory of Core on RV64

  Core keeps one `CBlockIndex` for each header. An entry points to the entry
  of the previous block. A second pointer, `pskip`, leads further back and
  makes the search for an ancestor fast. The predicates describe one branch as
  a list of entries that starts at the tip. The entry with `n` entries below it
  has the height `n`.

  The program changes the status and the file positions of an entry while it
  validates. The predicates leave these fields open.

  Checked claims:
  * The predicates survive every change of writable bytes.
  * `headers_below`: the branch below an ancestor has the headers that the
    specification reads for this ancestor.
  * `skipHeight_lt`: the second pointer leads to a lower height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ancestorHeaders)
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

/-- The addresses and the headers of a branch, the tip first. -/
abbrev Branch := List (Word × BlockHeader)

/-- The address of the tip. The null pointer stands for no entry. -/
def Branch.tip : Branch → Word
  | [] => 0#64
  | e :: _ => e.1

/-- The headers of a branch, the tip first. -/
abbrev Branch.headers (es : Branch) : List BlockHeader := es.map Prod.snd

/-- The part of a branch from the entry at height `h` to the genesis block. -/
def Branch.below (es : Branch) (h : Nat) : Branch := es.drop (es.length - 1 - h)

/-- Clear the lowest bit that is set. -/
def lowClear (n : Nat) : Nat := n &&& (n - 1)

/-- The height to which the second pointer of an entry leads, as in
`GetSkipHeight` of `src/chain.cpp`. -/
def skipHeight (h : Nat) : Nat :=
  if h < 2 then 0 else if h % 2 = 1 then lowClear (lowClear (h - 1)) + 1 else lowClear h

/-- An index entry of 152 bytes for the header `x` on top of the branch
`rest`. -/
structure EntryAt (p : Permissions) (a : Word) (x : BlockHeader) (rest : Branch) (m : Memory) :
    Prop where
  /-- The pointers and the height. -/
  links : Given p 8 (a, 28)
  /-- The sum of the work. -/
  total : Given p 4 (a + 40#64, 32)
  /-- The fields of the header. -/
  fields : Given p 4 (a + 92#64, 48)
  /-- The height fits a signed number of 32 bits. -/
  small : rest.length < 2 ^ 31
  /-- The hash of the block. -/
  hash : ∃ b, readLE m a 8 = b ∧ BytesAt p b x.hash.bytes m
  /-- The entry of the previous block. -/
  previous : readLE m (a + 8#64) 8 = rest.tip
  /-- The entry further back, if there is one. -/
  skip : readLE m (a + 16#64) 8 = 0#64 ∨
    readLE m (a + 16#64) 8 = (rest.below (skipHeight rest.length)).tip
  /-- The height. -/
  height : readLE m (a + 24#64) 4 = BitVec.ofNat 64 rest.length
  /-- The work of the branch up to this entry. -/
  work : number m (a + 40#64) 32 = coreChainWork (x :: rest.headers)
  /-- The version. -/
  version : readLE m (a + 92#64) 4 = x.version.toBitVec.setWidth 64
  /-- The merkle root. -/
  root : Spells (a + 96#64) x.merkleRoot.bytes m
  /-- The time. -/
  time : readLE m (a + 128#64) 4 = x.time.toBitVec.setWidth 64
  /-- The compact target. -/
  bits : readLE m (a + 132#64) 4 = x.bits.toBitVec.setWidth 64
  /-- The nonce. -/
  nonce : readLE m (a + 136#64) 4 = x.nonce.toBitVec.setWidth 64

/-- Every entry of the branch is in memory. -/
def BranchAt (p : Permissions) : Branch → Memory → Prop
  | [], _ => True
  | e :: rest, m => EntryAt p e.1 e.2 rest m ∧ BranchAt p rest m

variable {p : Permissions} {m heap : Memory} {a : Word} {x : BlockHeader} {rest es : Branch}
  {g h n : Nat}

/-- A comparison with an earlier memory survives changes of writable bytes. This
name lets the call tactic move the fact. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Wide.Frozen.frozen {later : Memory} (h : Frozen p m heap)
    (keep : Frozen p heap later) : Frozen p m later := h.trans keep

/-- An entry survives changes of writable bytes. -/
theorem EntryAt.frozen (e : EntryAt p a x rest m) (keep : Frozen p m heap) :
    EntryAt p a x rest heap := by
  obtain ⟨b, ptr, hash⟩ := e.hash
  have link (o k : Nat) (fit : o + k ≤ 28) := e.links.field keep o k fit
  have field (o k : Nat) (fit : o + k ≤ 48) :
      readLE heap (a + word (92 + o)) k = readLE m (a + word (92 + o)) k := by
    have := e.fields.field keep o k fit
    rwa [BitVec.add_assoc, show 92#64 + word o = word (92 + o) from (BitVec.ofNat_add ..).symm]
      at this
  refine { e with
    hash := ⟨b, (e.links.first keep 8 (by decide)).trans ptr, hash.frozen keep⟩
    previous := (link 8 8 (by decide)).trans e.previous
    skip := by rw [show readLE heap (a + 16#64) 8 = _ from link 16 8 (by decide)]; exact e.skip
    height := (link 24 4 (by decide)).trans e.height
    work := ?_
    version := (field 0 4 (by decide)).trans e.version
    root := fun i lt => ?_
    time := (field 36 4 (by decide)).trans e.time
    bits := (field 40 4 (by decide)).trans e.bits
    nonce := (field 44 4 (by decide)).trans e.nonce }
  · rw [← e.work]
    have same (n : Nat) (le : n ≤ 32) : number heap (a + 40#64) n = number m (a + 40#64) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [number, number, ih (by omega), e.total.byte keep (by omega)]
    exact same 32 (le_refl _)
  · rw [Hash256.bytes, Hash256.length_val] at lt
    have := e.fields.byte keep (i := 4 + i) (by omega)
    rw [BitVec.add_assoc, show 92#64 + word (4 + i) = 96#64 + word i by
      rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, ← BitVec.add_assoc] at this
    exact this.trans (e.root i (by rwa [Hash256.bytes, Hash256.length_val]))

/-- A branch survives changes of writable bytes. -/
theorem BranchAt.frozen (b : BranchAt p es m) (keep : Frozen p m heap) : BranchAt p es heap := by
  induction es with
  | nil => trivial
  | cons e rest ih => exact ⟨b.1.frozen keep, ih b.2⟩

/-- Every lower part of a branch is a branch. -/
theorem BranchAt.drop (b : BranchAt p es m) (n : Nat) : BranchAt p (es.drop n) m := by
  induction es generalizing n with
  | nil => simp [BranchAt]
  | cons e rest ih =>
    cases n with
    | zero => exact b
    | succ n => exact ih b.2 n

/-- The branch below an ancestor is in memory. -/
theorem BranchAt.below (b : BranchAt p es m) (h : Nat) : BranchAt p (es.below h) m := b.drop _

/-- The tip of a branch is not null. -/
theorem BranchAt.live {lib : Library} {cell : Word} (b : BranchAt p es m)
    (host : Host p lib cell m) (some : es ≠ []) : es.tip ≠ 0#64 := by
  cases es with
  | nil => exact absurd rfl some
  | cons e rest =>
    have shown := b.1.links.shown
    exact host.live (a := e.1) (by region)

/-- The headers below an ancestor are those of the specification. -/
theorem headers_below : (es.below h).headers = ancestorHeaders es.length es.headers h :=
  List.map_drop

/-- The number of entries below and including an ancestor. -/
theorem length_below (lt : h < es.length) : (es.below h).length = h + 1 := by
  rw [Branch.below, List.length_drop]
  omega

/-- The ancestor at the height of the tip is the tip. -/
theorem below_top : (es.below (es.length - 1)) = es := by
  rw [Branch.below, Nat.sub_self, List.drop_zero]

/-- A lower ancestor of an ancestor. -/
theorem below_below (le : g ≤ h) (lt : h < es.length) : (es.below h).below g = es.below g := by
  rw [Branch.below, length_below lt, Branch.below, List.drop_drop, Branch.below]
  congr 1
  omega

/-- Entries above the ancestor do not matter. -/
theorem below_cons {e : Word × BlockHeader} (lt : h < rest.length) :
    Branch.below (e :: rest) h = rest.below h := by
  rw [Branch.below, Branch.below, List.length_cons,
    show rest.length + 1 - 1 - h = (rest.length - 1 - h) + 1 by omega, List.drop_succ_cons]

private theorem lowClear_lt (pos : 0 < n) : lowClear n < n :=
  lt_of_le_of_lt Nat.and_le_right (by omega)

/-- The second pointer leads to a lower height. -/
theorem skipHeight_lt (pos : 0 < h) : skipHeight h < h := by
  rw [skipHeight]
  split_ifs with low odd
  · exact pos
  · have one := lowClear_lt (n := h - 1) (by omega)
    by_cases zero : lowClear (h - 1) = 0
    · rw [zero]
      simp only [lowClear, Nat.zero_and]
      omega
    · have := lowClear_lt (Nat.pos_of_ne_zero zero)
      omega
  · exact lowClear_lt pos

end BtcLean.Impl.ISA.RV64.Chain
