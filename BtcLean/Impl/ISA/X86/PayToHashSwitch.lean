import BtcLean.Impl.ISA.X86.PayToHashGrow
import BtcLean.Impl.ISA.X86.PayToHashTail

/-!
  # The switch to the redeem script in Step on x86-64

  Checked claims:
  * After the second script Step takes the top item of the saved stack and asks
    for its parse.
  * It then asks for a longer list of scripts.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {L : Layout} {l : Fields}
  {sp g vm main data len room old : Word}
  {rs : List (Word × Nat)}
  {depth cost n : Nat} {I : Word → Prop} {start first m : Memory} {s : State} {v : View}

/-- The frame words while Step reads the redeem script. -/
abbrev redeemed (data len room : Word) (l : Fields) : Fields :=
  (96, 8, room) :: (80, 8, len) :: (200, 8, data) :: l

/-- The other known words of the frame. -/
theorem without (k : Kept p H L sp g depth I start first (redeemed data len room l) cost m) :
    Kept p H L sp g depth I start first l cost m :=
  k.forget fun _ mem => .tail _ (.tail _ (.tail _ mem))

/-- They leave the first 80 bytes free. -/
theorem _root_.BtcLean.Impl.ISA.X86.PayToHash.Tail.Held.busy (F : Held L vm l) (fits : n ≤ 80) :
    Avoid (redeemed data len room l) [(0, n)] L.top :=
  F.more (by omega) (F.more (by omega) (F.more (by omega) (F.away (by omega))
    (.inl (by dsimp only; omega)) (by dsimp only; decide)) (.inl (by dsimp only; omega))
    (by dsimp only; decide)) (.inl (by dsimp only; omega)) (by dsimp only; decide)

/-- A list with an item has a last index. -/
theorem below_last (small : n + 1 < 2 ^ 31) :
    ¬(decide (BitVec.toNat (word (n + 1)) < (word (n + 1) + -1).toNat) ||
      word (n + 1) == word (n + 1) + -1) = true := by
  have last : word (n + 1) + -1 = word n := by simp only [word]; bv_omega
  rw [last]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, word, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat]
  omega

/-- Step takes the top item of the saved stack. -/
theorem fetch (F : Held L vm l) (b : Stage p H L rs sp g depth I start first
      l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 655) sp g s) (r0 : s.regs 0 = 0)
    (saved : v.saved.1 = old ∧ v.saved.2.1 = word (n + 1)) (small : n + 1 < 2 ^ 31)
    (slot : Source p H ⟨sp, depth, L.top⟩ s.mem (old + word (24 * n)) 24)
    (header : SliceAt s.mem (old + word (24 * n)) data len room) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first
        (redeemed data len room l) cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main (v.fields main) ∧
      Enters btcdAMD64CheckScriptParsesBase (here + 745) sp g m u ∧ u.regs 0 = 0 ∧
        u.regs 3 = data ∧ u.regs 1 = len ∧ u.regs 7 = room := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [F.engine k, (field% e 272 8 (v.saved.2.1)).trans saved.2,
    (field% e 264 8 (v.saved.1)).trans saved.1]
  refine ⟨k.get user 256 8 F.top, e.get user 272 8 (by decide), ?_⟩
  rw [ite_eq_right (below_last small)]
  have at0 : old + ((word (n + 1) + word (n + 1) <<< 1) <<< 3 + -24) = old + word (24 * n) :=
    congrArg _ (by simp only [word]; bv_omega)
  have at1 : old + ((word (n + 1) + word (n + 1) <<< 1) <<< 3 + -16) =
      old + word (24 * n) + 8 := by simp only [word]; bv_omega
  have at2 : old + ((word (n + 1) + word (n + 1) <<< 1) <<< 3 + -8) =
      old + word (24 * n) + 16 := by simp only [word]; bv_omega
  have part (off : Nat) (le : off + 8 ≤ 24) : Source p H ⟨sp, depth, L.top⟩ s.mem
      (old + word (24 * n) + BitVec.ofNat 64 off) 8 :=
    ⟨slot.1.field off 8 le, slot.2.1.field off 8 le, slot.2.2.field off 8 le⟩
  have one : Source p H ⟨sp, depth, L.top⟩ s.mem (old + word (24 * n) + 8) 8 :=
    part 8 (by decide)
  have two : Source p H ⟨sp, depth, L.top⟩ s.mem (old + word (24 * n) + 16) 8 :=
    part 16 (by decide)
  have zero : readLE s.mem (old + word (24 * n)) 8 = data := by simpa using header.1
  go_step text run [(field% e 264 8 (v.saved.1)).trans saved.1, at0, zero]
  refine ⟨e.get user 264 8 (by decide), by simpa using user.read (part 0 (by decide)).1, ?_⟩
  refine k.put user code 200 8 (x := data) (F.away (by decide)) (F.fits (by decide))
    (fun q => read_word _ _ q) fun _ k text => ?_
  go_step text run [at1, (k.word one).trans header.2.1]
  refine ⟨user.read one.1, ?_⟩
  refine k.put user code 80 8 (x := len) (F.more (by decide) (F.away (by decide))
    (.inl (by dsimp only; decide)) (by dsimp only; decide)) (F.fits (by decide))
    (fun q => read_word _ _ q) fun _ k text => ?_
  go_step text run [at2, (k.word two).trans header.2.2]
  refine ⟨user.read two.1, ?_⟩
  refine k.put user code 96 8 (x := room) (F.more (by decide) (F.more (by decide)
    (F.away (by decide)) (.inl (by dsimp only; decide)) (by dsimp only; decide))
    (.inr (by dsimp only; decide)) (by dsimp only; decide)) (F.fits (by decide))
    (fun q => read_word _ _ q) fun _ k text => ?_
  have e := e.kept k
  go_step text run [field% e 80 2 (0)]
  exact ⟨e.get user 80 2 (by decide), k.below user deep, by dsimp only; decide, _, .refl, _,
    b.turn k, e, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl,
    rfl, rfl⟩

/-- The list of scripts is full, so Step asks for a longer one. -/
theorem extend (F : Held L vm l) (b : Stage p H L rs sp g depth I start first
      (redeemed data len room l) cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 745) sp g s) (r0 : s.regs 0 = 0)
    (list : v.count = word 2 ∧ v.limit = word 2) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first
        (redeemed data len room l) cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main (v.fields main) ∧
      Enters btcdAMD64GrowSliceBase (here + 811) sp g m u ∧ u.regs 0 = v.list ∧
        (u.regs 3 = word 3 ∧ u.regs 1 = word 2 ∧ u.regs 7 = 1) ∧
        u.regs 6 = GoElement.bytes.base := by
  have ex := code.1
  have k := without b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [F.engine k, field% e 128 8 (v.list),
    (field% e 136 8 (v.count)).trans list.1, (field% e 144 8 (v.limit)).trans list.2]
  refine ⟨k.get user 256 8 F.top, e.get user 144 8 (by decide), e.get user 136 8 (by decide),
    e.get user 128 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, b, e,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    show here + 2314432#64 = GoElement.bytes.base by decide⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
