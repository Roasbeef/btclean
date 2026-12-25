import BtcLean.Impl.ISA.X86.StackCall

/-!
  # The methods of a btcd script stack on x86-64

  Methods such as DropN and RotN change the stack and return an error. This
  module states their result, and it connects the frame of a method with the
  state that its caller sees.

  Checked claims:
  * A method that ends inside its frame meets the contract for its caller.
  * The caller of a method keeps its frame, and it goes on with the new items or
    with a script error.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A small number as a signed 32-bit number. -/
theorem count_int {k : Nat} (small : k < 2 ^ 31) : (BitVec.ofNat 32 k).toInt = k := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- A 4-byte store keeps the low half of a word. -/
theorem read_low (v a : Word) (q : Memory) :
    readLE (storeLE 4 q a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have off (i : Nat) (hi : i < 4) : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [readLE, storeLE, off 0 (by decide), off 1 (by decide), off 2 (by decide),
    off 3 (by decide), Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  bv_decide

/-- The counter of a loop goes down by one. -/
theorem count_down (k : Nat) :
    ((BitVec.ofNat 32 (k + 1)).zeroExtend 64 - 1).truncate 32 = BitVec.ofNat 32 k := by
  simp only [BitVec.ofNat_add]
  bv_decide

/-- The last of `n` indexes. -/
theorem last_low {v : Word} {n : Nat} (count : v.truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) :
    (v + -1).truncate 32 = BitVec.ofNat 32 (n - 1) := by
  have eq : BitVec.ofNat 32 (n - 1) = BitVec.ofNat 32 n - 1 := by bv_omega
  rw [eq, ← count]
  bv_decide

/-- A counter in a register goes down by one. -/
theorem less_low {v : Word} {k : Nat} (count : v.truncate 32 = BitVec.ofNat 32 (k + 1)) :
    (v - 1).truncate 32 = BitVec.ofNat 32 k := by
  have eq : BitVec.ofNat 32 k = BitVec.ofNat 32 (k + 1) - 1 := by bv_omega
  rw [eq, ← count]
  bv_decide

/-- The length after a push. -/
theorem next_count (n : Nat) : word n + 1 = word (n + 1) := (BitVec.ofNat_add n 1).symm

/-- The array has a free slot, so a push does not ask for a larger array. -/
theorem fits_array {n slots : Nat} (free : n < slots) (small : slots < 2 ^ 31) :
    (!decide ((word slots).toNat < (word (n + 1)).toNat)) = true := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not, word, word, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- A method at its return. It has `n` bytes of argument slots. -/
def MethodOutcome (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots n : Nat) (m : Memory)
    (t : State) : Option (List Item) → Prop
  | some ys => t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ Holds t.mem stk main slots ys ∧
      GoEffect p writerAssert H sp (ranges stk main slots ++ [(sp + 8, n)]) 0 m t.mem
  | none => StackFault p H (t.regs 0) (t.regs 3) m t.mem ∧
      GoEffect p writerAssert H sp (ranges stk main slots ++ [(sp + 8, n)]) (H.charge 24) m t.mem

/-- The same in terms of the frame of the method. -/
def MethodEnd (p : Permissions) (H : GoHeap) (L : Layout) (sp g link : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (stk main : Word) (slots : Nat) (t : State)
    (r : Option (List Item)) : Prop :=
  Runs link (sp + word (L.frame + 8)) g t ∧ match r with
    | some ys => t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
        StackStage p H L (ranges stk main slots) sp g depth I start first stk main slots [] 0 ys
          t.mem
    | none => StackFault p H (t.regs 0) (t.regs 3) first t.mem ∧
        Stage p H L (ranges stk main slots) sp g depth I start first [] (H.charge 24) t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main base ret link : Word} {depth d slots cost n : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {xs : List Item} {code : Array (BitVec 8)}
  {r : Option (List Item)} {s u : State} {post : State → Prop}

/-- The routine can load the header of the stack object. -/
theorem StackStage.loads
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (user : Canonical p) : UserSpan p.readable (stk + 16) 8 ∧ UserSpan p.readable (stk + 8) 8 ∧
      UserSpan p.readable stk 8 :=
  ⟨user.read b.owned.fixed.2.1, user.read b.owned.count.read, user.read b.owned.fixed.1.1⟩

/-- The numbers that the code computes for the item with `hi` above it and `lo`
below it, and its record. -/
theorem StackStage.above {hi lo : List Item} {x : Item}
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost (hi ++ x :: lo) m) :
    word (hi ++ x :: lo).length - word hi.length = word (lo.length + 1) ∧
    word (lo.length + 1) + -1 = word lo.length ∧
    (decide ((word (hi ++ x :: lo).length).toNat < (word lo.length).toNat) ||
      word (hi ++ x :: lo).length == word lo.length) = false ∧
    ScriptStack.Record m (slot main lo.length) x := by
  have room := b.holds.room
  have small := b.owned.small
  have many : (hi ++ x :: lo).length = hi.length + (lo.length + 1) := by simp
  rw [many] at room
  refine ⟨by rw [many, Nip.count_sub], by rw [word, word]; bv_omega, ?_, by
    simpa using (ScriptStack.rows_append.mp b.holds.rows).2.1⟩
  rw [many, beq_eq_decide, ← Bool.decide_or]
  refine decide_eq_false ?_
  rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A proof about the frame of a method gives the contract of the method. -/
theorem method_run (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0)
    (owned : Owned p H ⟨s.regs 4, depth, 8 + L.args⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs)
    (run : ∀ sp, Runs base (sp + word L.frame) (s.regs 14) s →
      StackStage p H L (ranges stk main slots) sp (s.regs 14) d I start s.mem stk main slots
        [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 xs s.mem →
      Served p lib (fun t => MethodEnd p H L sp (s.regs 14) (readLE s.mem (s.regs 4) 8) d I start
        s.mem stk main slots t r) s) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 4) stk main slots L.args s.mem t r) s := by
  obtain ⟨sp, rfl, at_, b, close⟩ := StackStage.place e deep even owned holds
  refine (run _ at_ b).mono fun t ⟨back, out⟩ => ?_
  cases r with
  | none =>
    have ⟨fault, b⟩ := out
    have ⟨back, e⟩ := close b back
    exact ⟨back, fault, e⟩
  | some ys =>
    have ⟨r0, r3, b⟩ := out
    have ⟨back, e⟩ := close b.stage back
    exact ⟨back, r0, r3, b.holds, e⟩

/-- A routine calls a method and continues in both cases. -/
theorem StackStage.method
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth) (avoid : Avoid l [(0, n)] L.top)
    (fits : n ≤ L.frame)
    (run : Served p lib (fun t => Back u t ∧
      MethodOutcome p H (u.regs 4) stk main slots n u.mem t r) u)
    (good : ∀ t ys, r = some ys → Runs ret sp g t → t.regs 0 = 0 → t.regs 3 = 0 →
      StackStage p H L rs sp g depth I start first stk main slots l cost ys t.mem →
      Served p lib post t)
    (bad : ∀ t, r = none → Runs ret sp g t →
      StackFault p H (t.regs 0) (t.regs 3) first t.mem →
      Stage p H L rs sp g depth I start first l (cost + H.charge 24) t.mem → Served p lib post t) :
    Served p lib post u := by
  have hidden := at_.hidden b.stage.kept.frame deep
  refine run.bind fun t ⟨back, out⟩ => ?_
  cases r with
  | none =>
    have ⟨fault, e⟩ := out
    exact bad t rfl (at_.back back) (fault.before (b.stage.effect.grown.trans hidden.grown))
      (b.visit (ys := []) at_ deep e avoid fits).1
  | some ys =>
    have ⟨r0, r3, holds, e⟩ := out
    exact good t ys rfl (at_.back back) r0 r3 ((b.visit at_ deep e avoid fits).2 holds)

end BtcLean.Impl.ISA.X86
