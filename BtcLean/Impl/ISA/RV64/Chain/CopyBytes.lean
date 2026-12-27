import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # Copying a string byte by byte

  The compiler puts the same small loop into every function that copies bytes
  with iterators. Each round moves one byte.

  Checked claims:
  * `Written.next`: a round adds one byte to the copy.
  * `leads_moveBytes`: the loop copies the whole string, whatever its registers are.
  * `leads_copyBytes`: the same for a loop at A4 and A5 with the end in A2.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {d src head done : Word}
  {data : List UInt8} {start m mid heap : Memory}

/-- The first `i` of the bytes `data` are at `d`. -/
def Written (d : Word) (data : List UInt8) (i : Nat) (m : Memory) : Prop :=
  ∀ j, j < i → ∀ lt : j < data.length, m (d + word j) = data[j].toBitVec

/-- Nothing is written yet. -/
theorem written_zero : Written d data 0 m := fun _ no => absurd no (Nat.not_lt_zero _)

/-- One more byte is written. -/
theorem Written.next {src : Word} {i : Nat} (h : Written d data i heap) (lt : i < data.length)
    (small : data.length ≤ 2 ^ 64) (source : Spells src data heap)
    (stores : Changes [(d + BitVec.ofNat 64 i, 1)] heap mid)
    (read : readLE mid (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1) :
    Written d data (i + 1) mid := by
  intro j le inside
  rcases Nat.lt_succ_iff_lt_or_eq.mp le with before | rfl
  · rw [← h j before inside]
    refine stores _ fun q mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    refine Nat.not_lt.mp fun hit => ?_
    have := slice_apart (a := d) (o := j) (k := 1) (q := i) (j := 1) (by omega) (by omega)
    refine this _ hit ?_
    rw [Hits]
    change (d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 j)).toNat < 1
    rw [BitVec.sub_self]
    decide
  · rw [← source j inside]
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at read
    have low (x : BitVec 8) : (x.zeroExtend 64).setWidth 8 = x := by simp
    rw [word, ← low (mid _), read, low]

/-- The end of one round. The register `x` leads to the source, `y` to the copy. -/
def MoveRound (x y : Nat) (regs : List Nat) (d src head done : Word) (n i : Nat)
    (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = (if d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 n then done else head) ∧
    Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
    readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1 ∧
    t.regs x = src + BitVec.ofNat 64 (i + 1) ∧ t.regs y = d + BitVec.ofNat 64 (i + 1) ∧
    Keeps regs t.regs u

/-- What a round needs besides the code. The register `z` holds the end of the copy. -/
def MoveReady (x y z : Nat) (p : Permissions) (d src : Word) (n i : Nat) (u : Nat → Word) :
    Prop :=
  Shown p.readable 1 (src + BitVec.ofNat 64 i, 1) ∧
    Owned p.readable p.writable 1 (d + BitVec.ofNat 64 i, 1) ∧
    u x = src + BitVec.ofNat 64 i ∧ u y = d + BitVec.ofNat 64 i ∧
    u z = d + BitVec.ofNat 64 n

/-- The rounds from the byte `i` on. -/
private theorem moveRounds {x y z i j : Nat} {regs : List Nat} (more : i + (j + 1) = data.length)
    (stay : z ∈ regs)
    (round : ∀ i u heap, i < data.length → Frozen p start heap →
      MoveReady x y z p d src data.length i u →
      Leads p lib ⟨head, u, heap⟩ (MoveRound x y regs d src head done data.length i u heap))
    (old : Frozen p start heap) (source : Shown p.readable 1 (src, data.length))
    (same : Spells src data heap) (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (written : Written d data i heap) (ux : u x = src + BitVec.ofNat 64 i)
    (uy : u y = d + BitVec.ofNat 64 i) (uz : u z = d + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨head, u, heap⟩ (Reached done fun q out => Changes [(d, data.length)] heap out ∧
      Spells d data out ∧ Keeps regs q u) := by
  induction j using Nat.strong_induction_on generalizing i u heap with
  | _ j ih =>
  have to_ := owned_slice dst (o := i) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 i, 1) (d, data.length) := part_slice (by omega)
  refine (round i u heap (by omega) old
    ⟨shown_slice source (by omega), to_, ux, uy, uz⟩).bind ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, read, qx, qy, kept⟩
  dsimp only at at_ stores read qx qy kept
  subst at_
  have next := written.next (by omega) (by omega) same stores read
  have changes : Changes [(d, data.length)] heap out := changes_parts stores (by simpa using part)
  have still := changes_frozen (p := p) stores (by simpa using to_.write)
  by_cases last : i + 1 = data.length
  · rw [ite_eq_left (by rw [last])]
    rw [last] at next
    exact reached ⟨changes, fun k lt => next k lt lt, kept⟩
  · rw [ite_eq_right (offsets_ne (by omega) (by omega))]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine (ih j (Nat.lt_succ_self j) (i := i + 1) (by omega) (old.trans still)
      (same.copied (changes_copy changes (by simpa using gap))) next qx qy
      ((kept z stay).trans uz)).mono ?_
    rintro t ⟨at_, rest, all, fixed⟩
    exact ⟨at_, changes.trans rest, all, fun k mem => (fixed k mem).trans (kept k mem)⟩

/-- The whole loop. The premise `round` is one round of the code at `head`. The round
keeps the registers `regs`, and the end of the copy is in one of them. -/
theorem leads_moveBytes {x y z : Nat} {regs : List Nat} (some : 0 < data.length) (stay : z ∈ regs)
    (round : ∀ i u heap, i < data.length → Frozen p start heap →
      MoveReady x y z p d src data.length i u →
      Leads p lib ⟨head, u, heap⟩ (MoveRound x y regs d src head done data.length i u heap))
    (source : Shown p.readable 1 (src, data.length)) (same : Spells src data start)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (ux : u x = src) (uy : u y = d) (uz : u z = d + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨head, u, start⟩ (Reached done fun q out =>
      Changes [(d, data.length)] start out ∧ Spells d data out ∧ Keeps regs q u) := by
  obtain ⟨j, more⟩ : ∃ j, 0 + (j + 1) = data.length := ⟨data.length - 1, by omega⟩
  exact moveRounds more stay round .refl source same gap dst wrap written_zero
    (by rw [ux]; exact (BitVec.add_zero _).symm) (by rw [uy]; exact (BitVec.add_zero _).symm) uz

/-- The registers that the loop at A4 and A5 keeps. -/
def copyKept : List Nat :=
  [1, 2, 3, 4, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The end of one round at A4 and A5. -/
abbrev CopyRound := MoveRound 14 15 copyKept

/-- What such a round needs besides the code. The end of the copy is in A2. -/
abbrev CopyReady := MoveReady 14 15 12

/-- The whole loop at A4 and A5. -/
theorem leads_copyBytes (some : 0 < data.length)
    (round : ∀ i u heap, i < data.length → Frozen p start heap →
      CopyReady p d src data.length i u →
      Leads p lib ⟨head, u, heap⟩ (CopyRound d src head done data.length i u heap))
    (source : Shown p.readable 1 (src, data.length)) (same : Spells src data start)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (u14 : u 14 = src) (u15 : u 15 = d) (u12 : u 12 = d + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨head, u, start⟩ (Reached done fun q out =>
      Changes [(d, data.length)] start out ∧ Spells d data out ∧ Keeps copyKept q u) :=
  leads_moveBytes some (by decide) round source same gap dst wrap u14 u15 u12

end BtcLean.Impl.ISA.RV64.Chain
