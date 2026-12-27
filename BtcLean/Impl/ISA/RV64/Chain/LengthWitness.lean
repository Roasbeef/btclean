import BtcLean.Impl.ISA.RV64.Chain.LengthFrame

/-!
  # The sizes of the witness stacks in Core on RV64

  After the outputs come the witness stacks, one for each input. A stack is a
  number of items, and each item is a list of bytes with its prefix.

  Checked claims:
  * `stackLoop`: the counter grows by the sizes of all stacks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell counter a b w w' : Word} {m heap : Memory}
  {r u : Nat → Word} {bytes : List UInt8}

/-- The sizes of the items of a stack. -/
def itemsSize (xs : List (List UInt8)) : Nat := (xs.map fun x => packedSize x.length).sum

/-- The size of a stack. -/
def stackSize (xs : List (List UInt8)) : Nat := prefixSize xs.length + itemsSize xs

/-- The sizes of all stacks. -/
def stacksSize (xs : List (List (List UInt8))) : Nat := (xs.map stackSize).sum

/-- One round of the loop over the items of a stack. -/
def ItemDone (p : Permissions) (lib : Library) (cell counter : Word) (r : Nat → Word)
    (m : Memory) (w b last : Word) (x : List UInt8) (u : Nat → Word) (t : State) : Prop :=
  t.pc = (if last = b + 24#64 then coreRV64TransactionLengthBase + 420#64
    else coreRV64TransactionLengthBase + 378#64) ∧
  Measuring p lib cell counter r m (w + BitVec.ofNat 64 (packedSize x.length)) t.regs t.mem ∧
  Keeps [19, 21, 22, 23, 24] t.regs u ∧ t.regs 8 = b + 24#64

/-- The distance to an address behind the start. -/
theorem add_sub_cancel_word (a b : Word) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- An empty range starts at its end. -/
theorem self_add (eq : a = a + b) : b = 0#64 := by bv_omega

set_option hygiene false in
/-- Read the result of a round off the registers and the counter. -/
local macro "item_done" : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp only
   · constructor
     case total =>
       rv_fact
       try simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
       exact congrArg (fun n => w + BitVec.ofNat 64 n) (by unfold packedSize; omega)
     all_goals rv_fact
   · rv_keeps
   · rv_fact))

set_option maxRecDepth 65536 in
/-- One item. -/
theorem itemStep (site : Site p counter r m) {x : List UInt8} {last : Word}
    (frame : Measuring p lib cell counter r m w u heap) (row : ItemAt p b x heap)
    (u8 : u 8 = b) (u19 : u 19 = last) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 378#64, u, heap⟩
      (ItemDone p lib cell counter r m w b last x u) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, text⟩ := row
  simp only [readMemory] at begins ends
  have code' := code .transactionLength
  rv_run code' 378 420
  simp only [add_sub_cancel_word]
  have stream' : readLE heap (r 11 + 8#64) 8 = counter := by rv_fact
  rv_call leads_prefixSize with q heap changes _
  rename_i added
  have small : x.length < 2 ^ 64 := by have := text.room; omega
  rw [toNat_small small, total] at added
  rv_run code' 378 420
  refine leads_branch (fun zero => ?_) fun more => ?_
  · have none : x.length = 0 := ofNat_zero small (self_add zero)
    rv_run code' 378 420
    item_done
  · rv_run code' 378 420
    item_done

/-- The items of a stack. -/
theorem itemLoop (site : Site p counter r m) {x : List UInt8} {xs : List (List UInt8)}
    {last : Word} {v : Nat → Word} (frame : Measuring p lib cell counter r m w u heap)
    (rows : Rows p (ItemAt p) 24 b (x :: xs) heap)
    (room : b.toNat + 24 * (x :: xs).length < 2 ^ 63) (u8 : u 8 = b) (u19 : u 19 = last)
    (end_ : last = b + BitVec.ofNat 64 (24 * (x :: xs).length))
    (keeps : Keeps [21, 22, 23, 24] u v) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 378#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 420#64) fun u heap =>
        Measuring p lib cell counter r m (w + BitVec.ofNat 64 (itemsSize (x :: xs))) u heap ∧
          Keeps [21, 22, 23, 24] u v) := by
  induction xs generalizing x b w u heap with
  | nil =>
    refine (itemStep site frame rows.1 u8 u19).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, frame, same, _⟩
    dsimp only at pc frame same
    rw [ite_eq_left (show last = b + 24#64 from end_)] at pc
    subst pc
    rw [show itemsSize [x] = packedSize x.length from rfl]
    exact reached ⟨frame, by rv_keeps⟩
  | cons y xs ih =>
    refine ((itemStep site frame rows.1 u8 u19).frozen frame.host.keep).bind ?_
    rintro ⟨_, q, _⟩ ⟨⟨pc, frame, same, q8⟩, frozen⟩
    dsimp only at pc frame same q8 frozen
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (itemsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (packedSize x.length) + BitVec.ofNat 64 (itemsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih frame (rows.2.frozen frozen) (next_room room) q8 ?_ (end_.trans ?_) ?_
    · rv_fact
    · rw [BitVec.add_assoc]
      exact next_rows
    · rv_keeps

/-- One round of the loop over the stacks. The number of the stack is `i`. -/
def StackDone (p : Permissions) (lib : Library) (cell counter : Word) (r : Nat → Word)
    (m : Memory) (w b : Word) (i n : Nat) (x : List (List UInt8)) (t : State) : Prop :=
  t.pc = (if i + 1 < n then coreRV64TransactionLengthBase + 344#64
    else coreRV64TransactionLengthBase + 430#64) ∧
  Measuring p lib cell counter r m (w + BitVec.ofNat 64 (stackSize x)) t.regs t.mem ∧
  t.regs 21 = b + 104#64 ∧ t.regs 22 = BitVec.ofNat 64 (i + 1) ∧
  t.regs 23 = BitVec.ofNat 64 n ∧ t.regs 24 = 12297829382473034411#64

set_option maxRecDepth 65536 in
/-- The end of a round. -/
theorem stackEnd {i n : Nat} (lt : i < n) (small : n < 2 ^ 64) {x : List (List UInt8)}
    (frame : Measuring p lib cell counter r m (w + BitVec.ofNat 64 (stackSize x)) u heap)
    (u21 : u 21 = b) (u22 : u 22 = BitVec.ofNat 64 i) (u23 : u 23 = BitVec.ofNat 64 n)
    (u24 : u 24 = 12297829382473034411#64) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 420#64, u, heap⟩
      (StackDone p lib cell counter r m w b i n x) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  have code' := code .transactionLength
  rv_run code' 344 430
  refine .done ?_
  rw [← BitVec.ofNat_add, toNat_small (by omega), toNat_small small]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · constructor <;> rv_fact
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- One stack. -/
theorem stackStep (site : Site p counter r m) {i n : Nat} (lt : i < n) (small : n < 2 ^ 64)
    {x : List (List UInt8)} (frame : Measuring p lib cell counter r m w u heap)
    (row : StackAt p b x heap) (u21 : u 21 = b) (u22 : u 22 = BitVec.ofNat 64 i)
    (u23 : u 23 = BitVec.ofNat 64 n) (u24 : u 24 = 12297829382473034411#64) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 344#64, u, heap⟩
      (StackDone p lib cell counter r m w b i n x) := by
  have site' := site
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨⟨shown, fixed⟩, start, begins, ends, room, rows⟩ := row
  simp only [readMemory] at begins ends
  have code' := code .transactionLength
  rv_run code' 378 420
  simp only [add_sub_cancel_word, count_rows (k := 3) (i := 12297829382473034411)
    (n := x.length) (by decide) (by omega)]
  have stream' : readLE heap (r 11 + 8#64) 8 = counter := by rv_fact
  rv_call leads_prefixSize with q heap changes _
  rename_i added
  rw [toNat_small (by omega), total] at added
  rv_run code' 378 420
  cases x with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    refine stackEnd lt small ?_ ?_ ?_ ?_ ?_
    · rw [show stackSize [] = prefixSize ([] : List (List UInt8)).length from rfl]
      constructor <;> rv_fact
    all_goals rv_fact
  | cons y ys =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    have total' : w + BitVec.ofNat 64 (stackSize (y :: ys)) =
          w + BitVec.ofNat 64 (prefixSize (y :: ys).length) +
            BitVec.ofNat 64 (itemsSize (y :: ys)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    refine (itemLoop (cell := cell) (w := w + BitVec.ofNat 64 (prefixSize (y :: ys).length)) (v := u)
      (b := start) site' ?_ rows room ?_ ?_ rfl ?_).bind ?_
    case refine_5 =>
      rintro ⟨_, q, _⟩ ⟨pc, frame, same⟩
      dsimp only at pc frame same
      subst pc
      rw [← total'] at frame
      refine stackEnd lt small frame ?_ ?_ ?_ ?_ <;> rv_fact
    · constructor <;> rv_fact
    all_goals rv_fact

/-- The witness stacks of all inputs. -/
theorem stackLoop (site : Site p counter r m) {i n : Nat} (small : n < 2 ^ 64)
    {x : List (List UInt8)} {xs : List (List (List UInt8))} (count : i + (x :: xs).length = n)
    (frame : Measuring p lib cell counter r m w u heap)
    (rows : Rows p (StackAt p) 104 b (x :: xs) heap) (u21 : u 21 = b)
    (u22 : u 22 = BitVec.ofNat 64 i) (u23 : u 23 = BitVec.ofNat 64 n)
    (u24 : u 24 = 12297829382473034411#64) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 344#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 430#64) fun u heap =>
        Measuring p lib cell counter r m (w + BitVec.ofNat 64 (stacksSize (x :: xs))) u heap) := by
  induction xs generalizing x b w u heap i with
  | nil =>
    have last : i + 1 = n := count
    refine (stackStep site (by omega) small frame rows.1 u21 u22 u23 u24).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, frame, _⟩
    dsimp only at pc frame
    rw [ite_eq_right (by omega)] at pc
    subst pc
    exact reached frame
  | cons y xs ih =>
    have more : i + 1 + (y :: xs).length = n := by
      simp only [List.length_cons] at count ⊢; omega
    have lt : i + 1 < n := by simp only [List.length_cons] at more; omega
    refine ((stackStep site (by omega) small frame rows.1 u21 u22 u23 u24).frozen
      frame.host.keep).bind ?_
    rintro ⟨_, q, _⟩ ⟨⟨pc, frame, q21, q22, q23, q24⟩, frozen⟩
    dsimp only at pc frame q21 q22 q23 q24 frozen
    rw [ite_eq_left lt] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (stacksSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (stackSize x) + BitVec.ofNat 64 (stacksSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    exact ih more frame (rows.2.frozen frozen) q21 q22 q23 q24

end BtcLean.Impl.ISA.RV64.Chain
