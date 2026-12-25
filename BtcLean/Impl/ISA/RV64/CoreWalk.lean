import BtcLean.Impl.ISA.RV64.CoreRoom
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # Running RV64 code that stores to its own stack

  A block ends at each store, because the code must still be mapped in
  the new memory. The permission for the store already shows that it
  misses the code. The walk tactic uses this to carry the mapping along
  and settles every access whose offset from the stack pointer is known.

  Checked claims:
  * A permitted store cannot overwrite executable code.
  * A return jumps to the address that the caller saved.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

variable {p : Permissions} {base a : Word} {img : Array (BitVec 8)} {m : Memory} {k n : Nat}
  {v pc : Word} {r : Nat → Word} {post : State → Prop}

/-- A writable range contains no executable byte. -/
theorem writeApart {b : Word} (write : Span p.writable a n) (text : Span p.executable b k) :
    DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi) bad

/-- A permitted store leads on with the code still mapped. -/
theorem store_next (code : Mapped base img m) (ex : TextAccess p base img.size)
    (write : DataAccess p.writable a k)
    (next : Mapped base img (storeLE k m a v) → CheckedArrives p ⟨pc, r, storeLE k m a v⟩ post) :
    DataAccess p.writable a k ∧ CheckedArrives p ⟨pc, r, storeLE k m a v⟩ post :=
  ⟨write, next (code.afterStore k v (writeApart write.2 ex.2))⟩

/-- A jump through a register clears the lowest bit. An instruction address
does not have it. -/
theorem even_link (even : a.toNat % 2 = 0) : a &&& ~~~1 = a := by
  have low : a &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simpa [Nat.and_one_is_mod] using even
  bv_decide

/-- Settle one stack access by comparing offsets. -/
macro "room_access " room:ident : tactic => `(tactic| first
  | exact Room.store $room _ _ (by decide) (by decide)
  | exact Room.load $room _ _ (by decide) (by decide)
  | exact Room.storeTop $room _ (by decide) (by decide)
  | exact Room.loadTop $room _ (by decide) (by decide)
  | assumption)

/-- Rewrite addresses to one offset from a base, use the given facts and
let each read of the stack skip the stores already made. -/
macro "rv_norm " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := decide) only [$facts,*, Btcd.RiscV.store64, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.reduceToNat, decide_true, decide_false, ↓reduceIte,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.reduceOfNat, BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.zero_add,
    BitVec.add_zero, BitVec.xor_self, bne_self_eq_false, X86.StackReads.skip,
    X86.StackReads.skipTop, X86.StackReads.topSkips, X86.StackReads.eight,
    X86.StackReads.four, X86.StackReads.one])

/-- Run checked blocks up to the next branch, call or listed offset. The
rewrite rules name the registers that hold stack addresses. Each read of
the stack skips the stores already made. -/
macro "rv_walk " code:ident ex:ident room:ident "[" facts:Lean.Parser.Tactic.simpLemma,* "]"
    joins:num* : tactic => `(tactic| repeat
  rv_block $code $joins*
  try rv_norm [$facts,*]
  repeat first
    | with_reducible refine store_next $code $ex (by room_access $room) fun $code => ?_
    | with_reducible refine And.intro (by room_access $room) ?_)

/-- Run a fixed number of checked blocks. This stops at the head of a loop. -/
macro "rv_steps " count:num code:ident ex:ident room:ident
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" joins:num* : tactic => `(tactic| iterate $count
  rv_block $code $joins*
  try rv_norm [$facts,*]
  repeat first
    | with_reducible refine store_next $code $ex (by room_access $room) fun $code => ?_
    | with_reducible refine And.intro (by room_access $room) ?_)

/-- Show that a chain of stack stores changes only the listed slots. -/
macro (name := rvSpots) "rv_spots" : tactic => `(tactic| (
  dsimp only
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    | with_reducible refine X86.StackReads.spotTop ?_ (by decide)))

end BtcLean.Impl.ISA.RV64.CoreSpend
