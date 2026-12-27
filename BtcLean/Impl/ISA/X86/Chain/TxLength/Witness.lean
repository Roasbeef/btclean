import BtcLean.Impl.ISA.RV64.Chain.LengthWitness
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SizePrefix
import BtcLean.Impl.ISA.X86.Chain.TxLength.Measuring
import BtcLean.Impl.ISA.X86.Chain.TxLength.Site

/-!
  # The sizes of the witness stacks in Core on x86-64

  After the outputs come the witness stacks, one for each input. A stack is a
  number of items, and each item is a list of bytes with its prefix.

  Checked claims:
  * `stackLoop`: the counter grows by the sizes of all stacks.
-/

namespace BtcLean.Impl.ISA.X86.Chain.TxLength

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ItemAt StackAt Rows itemsSize packedSize prefixSize stackSize
  stacksSize add_sub_cancel_word count_rows self_add ofNat_zero more_rows next_room next_rows
  some_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {counter fs b w : Word} {m heap : Memory}
  {r u : Nat → Word} {g : Flags} {i n : Nat} {a : Word}

/-- The number `i` of the stack, its address `a` and the number `n` of stacks are on the machine
stack. -/
def Rounds (r : Nat → Word) (i n : Nat) (a : Word) (heap : Memory) : Prop :=
  readLE heap (r 4 - 96#64) 8 = BitVec.ofNat 64 i ∧ readLE heap (r 4 - 88#64) 8 = a ∧
    readLE heap (r 4 - 80#64) 8 = BitVec.ofNat 64 n

/-- One round of the loop over the items of a stack. -/
def ItemDone (p : Permissions) (counter fs : Word) (r : Nat → Word) (m : Memory) (w b last : Word)
    (i n : Nat) (a : Word) (x : List UInt8) (t : State) : Prop :=
  t.pc = (if last = b + 24#64 then coreAMD64TransactionLengthBase + 498#64
    else coreAMD64TransactionLengthBase + 456#64) ∧ t.fsBase = fs ∧
  Measuring p counter fs r m (w + BitVec.ofNat 64 (packedSize x.length)) t.regs t.mem ∧
  Rounds r i n a t.mem ∧ t.regs 5 = last ∧ t.regs 15 = b + 24#64

set_option hygiene false in
/-- Read the result of a round off the registers and the counter. -/
local macro "item_done" : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only
   · constructor
     case total =>
       x_fact
       try simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
       exact congrArg (fun n => w + BitVec.ofNat 64 n) (by unfold packedSize; omega)
     all_goals x_fact
   all_goals x_fact))

set_option maxRecDepth 65536 in
/-- One item. -/
theorem itemStep (host : Host p lib fs) (site : Site p counter r m) {x : List UInt8} {last : Word}
    (frame : Measuring p counter fs r m w u heap) (rounds : Rounds r i n a heap)
    (row : ItemAt (user p) b x heap) (u15 : u 15 = b) (u5 : u 5 = last) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 456#64, u, g, heap, fs⟩
      (ItemDone p counter fs r m w b last i n a x) := by
  obtain ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  obtain ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  obtain ⟨slot, place, number⟩ := rounds
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, text⟩ := row
  change Shown (reads p) 8 (b, 24) at shown
  have small : x.length < 2 ^ 64 := by have := text.room; omega
  clear text
  have code' := code .transactionLength
  x_run code' 498
  simp only [add_sub_cancel_word]
  have stream' : readLE heap (r 6 + 8#64) 8 = counter := by x_fact
  x_call leads_prefixSize host code with q heap changes added
  rw [toNat_small small] at added
  x_run code' 489
  refine leads_branch (fun zero => ?_) fun more => ?_
  · have none : x.length = 0 := by
      refine ofNat_zero small ?_
      first | exact self_add zero | exact self_add zero.symm
    x_run code' 456 498
    item_done
  · x_run code' 456 498
    item_done

/-- The items of a stack. -/
theorem itemLoop (host : Host p lib fs) (site : Site p counter r m) {x : List UInt8}
    {xs : List (List UInt8)} {last : Word} (frame : Measuring p counter fs r m w u heap)
    (rounds : Rounds r i n a heap) (rows : Rows (user p) (ItemAt (user p)) 24 b (x :: xs) heap)
    (room : b.toNat + 24 * (x :: xs).length < 2 ^ 63) (u15 : u 15 = b) (u5 : u 5 = last)
    (end_ : last = b + BitVec.ofNat 64 (24 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 456#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 498#64) fs fun u heap =>
        Measuring p counter fs r m (w + BitVec.ofNat 64 (itemsSize (x :: xs))) u heap ∧
          Rounds r i n a heap) := by
  induction xs generalizing x b w u g heap with
  | nil =>
    refine (itemStep host site frame rounds rows.1 u15 u5).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, tls, frame, rounds, _⟩
    dsimp only at pc tls frame rounds
    subst tls
    rw [ite_eq_left (show last = b + 24#64 from end_)] at pc
    subst pc
    rw [show itemsSize [x] = packedSize x.length from rfl]
    exact reached ⟨frame, rounds⟩
  | cons y xs ih =>
    refine ((itemStep host site frame rounds rows.1 u15 u5).frozen host.keep).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨⟨pc, tls, frame, rounds, q5, q15⟩, frozen⟩
    dsimp only at pc tls frame rounds q5 q15 frozen
    subst tls
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (itemsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (packedSize x.length) + BitVec.ofNat 64 (itemsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih frame rounds (rows.2.frozen frozen) (next_room room) q15 q5 (end_.trans ?_)
    rw [BitVec.add_assoc]
    exact next_rows

/-- One round of the loop over the stacks. The number of the stack is `i`. -/
def StackDone (p : Permissions) (counter fs : Word) (r : Nat → Word) (m : Memory) (w : Word)
    (i n : Nat) (a : Word) (x : List (List UInt8)) (t : State) : Prop :=
  t.pc = (if i + 1 < n then coreAMD64TransactionLengthBase + 400#64
    else coreAMD64TransactionLengthBase + 525#64) ∧ t.fsBase = fs ∧
  Measuring p counter fs r m (w + BitVec.ofNat 64 (stackSize x)) t.regs t.mem ∧
  Rounds r (i + 1) n (a + 104#64) t.mem

set_option maxRecDepth 65536 in
/-- The end of a round. -/
theorem stackEnd (site : Site p counter r m) (lt : i < n) (small : n < 2 ^ 64)
    {x : List (List UInt8)}
    (frame : Measuring p counter fs r m (w + BitVec.ofNat 64 (stackSize x)) u heap)
    (rounds : Rounds r i n a heap) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 498#64, u, g, heap, fs⟩
      (StackDone p counter fs r m w i n a x) := by
  obtain ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  obtain ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  obtain ⟨slot, place, number⟩ := rounds
  have code' := code .transactionLength
  x_run code' 400 525
  refine .done ?_
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [← BitVec.ofNat_add, toNat_small (by omega), toNat_small small]
    rfl
  · constructor <;> x_fact
  · x_fact
    exact (BitVec.ofNat_add ..).symm
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- One stack. -/
theorem stackStep (host : Host p lib fs) (site : Site p counter r m) (lt : i < n)
    (small : n < 2 ^ 64) {x : List (List UInt8)} (frame : Measuring p counter fs r m w u heap)
    (rounds : Rounds r i n a heap) (row : StackAt (user p) a x heap) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 400#64, u, g, heap, fs⟩
      (StackDone p counter fs r m w i n a x) := by
  have ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  have ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
  have ⟨slot, place, number⟩ := rounds
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, room, rows⟩ := row
  change Shown (reads p) 8 (a, 24) at shown
  have code' := code .transactionLength
  x_run code' 456 498
  simp only [add_sub_cancel_word, count_rows (k := 3) (i := 12297829382473034411)
    (n := x.length) (by decide) (by omega)]
  have stream' : readLE heap (r 6 + 8#64) 8 = counter := by x_fact
  x_call leads_prefixSize host code with q heap changes added
  rw [toNat_small (by omega)] at added
  x_run code' 456 498
  cases x with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    refine stackEnd site lt small ?_ ?_
    · rw [show stackSize [] = prefixSize ([] : List (List UInt8)).length from rfl]
      constructor <;> x_fact
    · refine ⟨?_, ?_, ?_⟩ <;> x_fact
  | cons y ys =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    have total' : w + BitVec.ofNat 64 (stackSize (y :: ys)) =
          w + BitVec.ofNat 64 (prefixSize (y :: ys).length) +
            BitVec.ofNat 64 (itemsSize (y :: ys)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    x_run code' 456
    refine from_there (itemLoop (i := i) (n := n) (a := a) (b := start)
      (w := w + BitVec.ofNat 64 (prefixSize (y :: ys).length)) host site ?_ ?_ rows room ?_ ?_
      rfl) (fun v g out done => ?_)
    · constructor <;> x_fact
    · refine ⟨?_, ?_, ?_⟩ <;> x_fact
    · x_fact
    · x_fact
    · exact stackEnd site lt small (total' ▸ done.1) done.2

/-- The stacks of the inputs. -/
theorem stackLoop (host : Host p lib fs) (site : Site p counter r m) {x : List (List UInt8)}
    {xs : List (List (List UInt8))} (small : n < 2 ^ 63) (count : i + (x :: xs).length = n)
    (frame : Measuring p counter fs r m w u heap) (rounds : Rounds r i n a heap)
    (rows : Rows (user p) (StackAt (user p)) 104 a (x :: xs) heap) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 400#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 525#64) fs fun u heap =>
        Measuring p counter fs r m (w + BitVec.ofNat 64 (stacksSize (x :: xs))) u heap) := by
  simp only [List.length_cons] at count
  induction xs generalizing x a i w u g heap with
  | nil =>
    refine (stackStep host site (by omega) (by omega) frame rounds rows.1).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, tls, frame, _⟩
    dsimp only at pc tls frame
    subst tls
    rw [ite_eq_right (by simp only [List.length_nil] at count; omega)] at pc
    subst pc
    rw [show stacksSize [x] = stackSize x from rfl]
    exact reached frame
  | cons y xs ih =>
    refine ((stackStep host site (by omega) (by omega) frame rounds rows.1).frozen
      host.keep).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨⟨pc, tls, frame, rounds⟩, frozen⟩
    dsimp only at pc tls frame rounds frozen
    subst tls
    rw [ite_eq_left (by simp only [List.length_cons] at count; omega)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (stacksSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (stackSize x) + BitVec.ofNat 64 (stacksSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih ?_ frame rounds (rows.2.frozen frozen)
    simp only [List.length_cons] at count
    omega

end BtcLean.Impl.ISA.X86.Chain.TxLength
