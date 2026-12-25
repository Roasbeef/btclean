import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.RV64.WitnessItems
import BtcLean.Impl.ISA.TapData

/-!
  # The Taproot data of btcd before a tapscript runs

  The signature opcodes of a tapscript read the annex, the leaf hash and the budget
  from the Taproot data of the engine.

  Checked claims:
  * `TapReady.of`: the slice in the object that verifyWitnessProgram fills is the annex
    of the witness, if there is one.
  * `TapReady.kept`: the facts hold in every memory with the same inputs and the same
    object.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (annex? stripAnnex stripAnnex_of_annex?_eq_none
  stripAnnex_of_annex?_eq_some)

/-- The Taproot data at `o` for a tapscript with the leaf hash `leaf` and the initial budget
`budget`. The bytes `I` do not change. -/
structure TapReady (p : Permissions) (I : Word → Prop) (m : Memory) (o budget : Word)
    (witness : List (List UInt8)) (leaf : List UInt8) : Prop where
  /-- Without an annex the slice is nil. -/
  plain : annex? witness = none → readLE m o 8 = 0
  /-- The annex. -/
  slice : ∀ a, annex? witness = some a → readLE m o 8 ≠ 0 ∧
    SliceAt (fun x => p.readable x ∧ I x) m o a
  /-- There was no OP_CODESEPARATOR yet. -/
  position : readLE m (o + 24) 4 = 0xffffffff
  /-- The leaf hash. -/
  leaf : ShaReply.argument m (o + 28) 32 = leaf
  /-- The budget for signatures. -/
  budget : readLE m (o + 60) 4 = budget
  /-- The spend has not succeeded yet. -/
  mark : readLE m (o + 64) 1 = 0

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory}
  {vm wit o budget data len cap a b c : Word} {witness : List (List UInt8)}
  {bytes leaf : List UInt8} {k : Nat}

/-- The object that verifyWitnessProgram fills. -/
theorem TapReady.of (two : 2 ≤ witness.length) (last : witness.getLast? = some bytes)
    (item : SliceAt (fun x => p.readable x ∧ I x) m (lastRow wit witness.length) bytes)
    (left : RV64.WitnessKeyPath.Kept p I m vm wit witness.length k data len cap)
    (all : k = (stripAnnex witness).length)
    (which : k = witness.length ∧ (a = 0 ∧ b = 0 ∧ c = 0) ∨
      k + 1 = witness.length ∧ (a = data ∧ b = len ∧ c = cap))
    (h : TapData heap o budget a b c) (same : ∀ x, I x → heap x = m x) (zero : ¬p.readable 0)
    (hash : ShaReply.argument heap (o + 28) 32 = leaf) :
    TapReady p I heap o budget witness leaf := by
  refine ⟨fun none_ => ?_, fun x some_ => ?_, h.position, hash, h.budget, h.mark⟩
  · rw [stripAnnex_of_annex?_eq_none none_] at all
    rcases which with ⟨-, a0, -⟩ | ⟨bad, -⟩
    · exact h.annex.1.trans a0
    omega
  rw [stripAnnex_of_annex?_eq_some some_, List.length_dropLast] at all
  obtain ⟨-, a0, b0, c0⟩ := which.resolve_left fun bad => by omega
  have full : 0 < bytes.length := by
    refine List.length_pos_iff.mpr fun empty => ?_
    rw [annex_empty (empty ▸ last)] at some_
    cases some_
  obtain rfl : bytes = x := by
    have rule := annex_item two last full
    rw [some_] at rule
    split at rule
    · exact (Option.some.inj rule).symm
    · cases rule
  obtain ⟨⟨r0, r1, r2⟩, -⟩ : RV64.WitnessKeyPath.Annexed p I m vm
      (lastRow wit witness.length) data len cap := by
    rcases left with ⟨one, -⟩ | ⟨-, ⟨bad, -⟩ | ⟨-, annexed⟩⟩
    · omega
    · omega
    · exact annexed
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by have := item.room; have := cap.isLt; rw [r2] at *; omega)
  have span := item.span
  have held := item.bytes
  rw [r0] at span held
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [h.annex.1, a0]
    intro nil
    have first := (span.2 0 full).1
    rw [nil] at first
    exact zero (by simpa using first)
  · rw [h.annex.2.1, b0, ← r1]
    exact item.size
  · rw [h.annex.2.2, c0, ← r2]
    exact item.room
  · rw [h.annex.1, a0]
    exact span
  · rw [h.annex.1, a0]
    refine Eq.trans ?_ held
    unfold ShaReply.argument
    congr 1
    funext j
    exact congrArg UInt8.ofBitVec (same _ (span.2 j (j.isLt.trans_eq small)).2)

/-- The facts in another memory. -/
theorem TapReady.kept (h : TapReady p I m o budget witness leaf)
    (inputs : ∀ x, I x → J x ∧ heap x = m x)
    (same : ∀ i n, i + n ≤ 72 → readLE heap (o + word i) n = readLE m (o + word i) n) :
    TapReady p J heap o budget witness leaf := by
  have first := same 0 8 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero o] at first
  have second : readLE heap (o + 8) 8 = readLE m (o + 8) 8 := same 8 8 (by decide)
  have third : readLE heap (o + 16) 8 = readLE m (o + 16) 8 := same 16 8 (by decide)
  refine ⟨fun none_ => first.trans (h.plain none_), fun a some_ => ?_,
    (same 24 4 (by decide)).trans h.position, Eq.trans ?_ h.leaf,
    (same 60 4 (by decide)).trans h.budget, (same 64 1 (by decide)).trans h.mark⟩
  · have ⟨full, slice⟩ := h.slice a some_
    have small : (word a.length).toNat = a.length :=
      Nat.mod_eq_of_lt (by have := slice.room; have := (readLE m (o + 16) 8).isLt; omega)
    refine ⟨first.trans_ne full, second.trans slice.size, by rw [third]; exact slice.room, ?_, ?_⟩
    · rw [first]
      exact slice.span.mono fun x mem => ⟨mem.1, (inputs x mem.2).1⟩
    rw [first]
    refine Eq.trans ?_ slice.bytes
    unfold ShaReply.argument
    congr 1
    funext j
    exact congrArg UInt8.ofBitVec (inputs _ (slice.span.2 j (j.isLt.trans_eq small)).2).2
  unfold ShaReply.argument
  congr 1
  funext i
  have lt : (i : Nat) < 32 := i.isLt
  have byte := same (28 + i) 1 (by omega)
  have at_ : o + 28 + BitVec.ofNat 64 i = o + word (28 + i) := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [at_]
  have one (m : Memory) (x : Word) : (readLE m x 1).truncate 8 = m x := by simp [readLE]
  rw [← one heap, ← one m, byte]

end BtcLean.Impl.ISA.Taproot
