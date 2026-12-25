import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.LoopIf
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.RV64.LoopElse
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The code of btcd's opcodeIf and opcodeNotIf on RV64

  The two functions differ in one instruction, which turns the argument into the
  new word. All blocks have the same offsets.

  Checked claims, for each of the two functions:
  * In a branch that runs, the entry reaches popIfBool. Otherwise the new word
    is 2.
  * An error of popIfBool goes to the caller.
  * The new word goes to the end of the array. When the array is full, the
    function first asks the runtime for a longer one.
-/

namespace BtcLean.Impl.ISA.RV64.OpIf

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop (appended lastCond)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The code of one of the two functions and a run of it. -/
abbrev Block (base : Word) (code : Array (BitVec 8)) (off : Nat)
    (ready : Permissions → (Nat → Word) → Memory → Prop)
    (done : (Nat → Word) → Memory → State → Prop) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory), Mapped base code m →
    TextAccess p base code.size → ready p r m →
    CheckedArrives p ⟨base + BitVec.ofNat 64 off, r, m⟩ (done r m)

/-- The function opens its frame and keeps the engine in an argument slot. -/
def Opens (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ sp : Word, Block base code 0 (fun p r m => r 2 = sp + 88 ∧
      DataAccess p.readable (r 27 + 16) 8 ∧
      (readLE m (r 27 + 16) 8).toNat < (sp + 88).toNat ∧ Span p.writable sp 136 ∧
      sp.toNat % 8 = 0)
    fun r m t => t.pc = base + BitVec.ofNat 64 48 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 14 = r 14 ∧ t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (128, 8, r 14)]

/-- In a branch that runs, the function calls popIfBool. -/
def Asks (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (vm conds : Word) (outer : List Bool), Block base code 48 (fun p r m => r 14 = vm ∧
      Span p.readable vm 440 ∧ vm.toNat % 8 = 0 ∧ outer.length < 2 ^ 59 ∧
      (readLE m (vm + 360) 8 = 0 ∨ readLE m (vm + 360) 8 = word (outer.length + 1) ∧
        readLE m (vm + 352) 8 = conds ∧ DataAccess p.readable (lastCond conds outer) 8 ∧
        readLE m (lastCond conds outer) 8 = 1))
    fun r m t => t.pc = btcdRV64PopIfBoolBase ∧ t.regs 1 = base + BitVec.ofNat 64 82 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = m

/-- In a branch that does not run, the new word is 2. -/
def Skips (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (vm conds w : Word) (outer : List Bool), Block base code 48 (fun p r m => r 14 = vm ∧
      Span p.readable vm 440 ∧ vm.toNat % 8 = 0 ∧ outer.length < 2 ^ 59 ∧
      readLE m (vm + 360) 8 = word (outer.length + 1) ∧
        readLE m (vm + 352) 8 = conds ∧ DataAccess p.readable (lastCond conds outer) 8 ∧
        readLE m (lastCond conds outer) 8 = w ∧ w ≠ 1)
    fun r m t => t.pc = base + BitVec.ofNat 64 112 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 14 = vm ∧ t.regs 5 = 2 ∧ t.mem = m

/-- An error of popIfBool goes to the caller. -/
def Refuses (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ sp ra : Word, Block base code 82 (fun p r m => r 2 = sp ∧ r 11 ≠ 0 ∧
      DataAccess p.readable sp 8 ∧ readLE m sp 8 = ra)
    fun r m t => t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.mem = m

/-- The function turns the argument into the new word. -/
def Takes (base : Word) (code : Array (BitVec 8)) (neg : Bool) : Prop :=
  ∀ (sp vm : Word) (value : Bool), Block base code 82 (fun p r m => r 2 = sp ∧ r 11 = 0 ∧
      r 10 = (if value then 1 else 0) ∧ Span p.readable sp 136 ∧ sp.toNat % 8 = 0 ∧
      readLE m (sp + 128) 8 = vm)
    fun r m t => t.pc = base + BitVec.ofNat 64 112 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 14 = vm ∧ t.regs 5 = (if (if neg then !value else value) then 1 else 0) ∧ t.mem = m

/-- With room in the array the function stores the new word and returns. -/
def Stores (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (sp ra vm conds w : Word) (outer : List Bool) (cap : Nat),
    Block base code 112 (fun p r m => r 2 = sp ∧ r 14 = vm ∧ r 5 = w ∧
      Span p.readable vm 440 ∧ Span p.writable vm 440 ∧ vm.toNat % 8 = 0 ∧
      outer.length + 1 ≤ cap ∧ cap < 2 ^ 60 ∧ readLE m (vm + 360) 8 = word outer.length ∧
      readLE m (vm + 352) 8 = conds ∧ readLE m (vm + 368) 8 = word cap ∧
      DataAccess p.writable (lastCond conds outer) 8 ∧ DataAccess p.readable sp 8 ∧
      readLE (storeLE 8 (storeLE 8 m (vm + 360) (word (outer.length + 1)))
        (lastCond conds outer) w) sp 8 = ra)
    fun r m t => t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = storeLE 8 (storeLE 8 m (vm + 360) (word (outer.length + 1)))
        (lastCond conds outer) w

/-- Without room the function keeps the new word and asks for a longer array. -/
def Grows (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (sp vm conds w : Word) (n : Nat), Block base code 112 (fun p r m => r 2 = sp ∧ r 14 = vm ∧
      r 5 = w ∧ Span p.readable vm 440 ∧ vm.toNat % 8 = 0 ∧ n < 2 ^ 60 ∧
      readLE m (vm + 360) 8 = word n ∧ readLE m (vm + 352) 8 = conds ∧
      readLE m (vm + 368) 8 = word n ∧ Span p.writable sp 136 ∧ sp.toNat % 8 = 0)
    fun r m t => t.pc = btcdRV64GrowSliceTrampolineBase ∧
      t.regs 1 = base + BitVec.ofNat 64 148 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = conds ∧ t.regs 11 = word (n + 1) ∧ t.regs 12 = word n ∧ t.regs 13 = 1 ∧
      t.regs 14 = btcdRV64IntTypeBase ∧ t.mem = puts m sp [(80, 8, w)]

/-- The memory with the slice of the new array. -/
def renewed (m : Memory) (vm array cap : Word) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 368) cap) (vm + 352) array

/-- The function stores the longer array and the new word and returns. -/
def Renews (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (sp ra vm array cap w : Word) (outer : List Bool),
    Block base code 148 (fun p r m => r 2 = sp ∧ r 10 = array ∧ r 11 = word (outer.length + 1) ∧
      r 12 = cap ∧ Span p.readable sp 136 ∧ sp.toNat % 8 = 0 ∧ readLE m (sp + 128) 8 = vm ∧
      Span p.writable vm 440 ∧ vm.toNat % 8 = 0 ∧
      DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE (storeLE 8 m (vm + 368) cap) btcdRV64Barrier 4 = 0 ∧
      readLE (renewed m vm array cap) (sp + 80) 8 = w ∧
      DataAccess p.writable (lastCond array outer) 8 ∧
      readLE (storeLE 8 (storeLE 8 (renewed m vm array cap) (vm + 360)
        (word (outer.length + 1))) (lastCond array outer) w) sp 8 = ra)
    fun r m t => t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = storeLE 8 (storeLE 8 (renewed m vm array cap) (vm + 360)
        (word (outer.length + 1))) (lastCond array outer) w

/-- What the blocks of one of the two functions do. -/
structure Code (base : Word) (code : Array (BitVec 8)) (neg : Bool) : Prop where
  /-- The prologue. -/
  opens : Opens base code
  /-- The call of popIfBool. -/
  asks : Asks base code
  /-- The branch that does not run. -/
  skips : Skips base code
  /-- The error of popIfBool. -/
  refuses : Refuses base code
  /-- The new word. -/
  takes : Takes base code neg
  /-- The stores in the old array. -/
  stores : Stores base code
  /-- The call of growslice. -/
  grows : Grows base code
  /-- The stores in a new array. -/
  renews : Renews base code

set_option hygiene false in
/-- Decode a stretch of one of the two functions. -/
macro "cond_piece " code:ident start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region $code $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

set_option hygiene false in
/-- Decode the prologue. -/
macro "cond_opens " code:ident : tactic => `(tactic| (
  intro sp p r m image run ⟨stack, guard, room, write, align⟩
  cond_piece $code 0 48
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- Decode the way to popIfBool. -/
macro "cond_asks " code:ident : tactic => `(tactic| (
  intro vm conds outer p r m image run ⟨self, read, lined, small, which⟩
  have count : DataAccess p.readable (vm + 360) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have base : DataAccess p.readable (vm + 352) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  cond_piece $code 48 34
  rw [self]
  refine ⟨count, ?_⟩
  rcases which with none | ⟨some, at_, access, one⟩
  · rw [none, ite_eq_left (by decide)]
    rv_block mapped
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, self, rfl⟩
  · rw [some, ite_eq_right (Loop.some_open _ (by omega))]
    rv_block mapped
    rw [self, at_, Loop.last_slot, one, ite_eq_right (by decide)]
    refine ⟨base, access, ?_⟩
    rv_block mapped
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, self, rfl⟩))

set_option hygiene false in
/-- Decode the branch that does not run. -/
macro "cond_skips " code:ident : tactic => `(tactic| (
  intro vm conds w outer p r m image run ⟨self, read, lined, small, held, at_, access, one, other⟩
  have count : DataAccess p.readable (vm + 360) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have base : DataAccess p.readable (vm + 352) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  cond_piece $code 48 64
  rw [self]
  refine ⟨count, ?_⟩
  rw [held, ite_eq_right (Loop.some_open _ (by omega))]
  rv_block mapped
  rw [self, at_, Loop.last_slot, one, ite_eq_left (by
    rw [bne_iff_ne]
    intro zero
    exact other (by bv_decide))]
  refine ⟨base, access, ?_⟩
  rv_block mapped 64
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, self, rfl, rfl⟩))

set_option hygiene false in
/-- Decode the way out after an error. -/
macro "cond_refuses " code:ident : tactic => `(tactic| (
  intro sp ra p r m image run ⟨stack, bad, read, link⟩
  cond_piece $code 82 28
  rw [ite_eq_left (by simpa using bad)]
  rv_block mapped
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩))

set_option hygiene false in
/-- Decode the conversion of the argument. -/
macro "cond_takes " code:ident : tactic => `(tactic| (
  intro sp vm value p r m image run ⟨stack, fine, ten, read, align, self⟩
  cond_piece $code 82 30
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  frame_run mapped ex read run align [stack, self]
  subst eq
  refine ⟨_, .refl, rfl, stack, rfl, rfl, ?_, rfl⟩
  simp only [ten]
  cases value <;> rfl))

set_option hygiene false in
/-- Decode the stores in the old array. -/
macro "cond_stores " code:ident : tactic => `(tactic| (
  intro sp ra vm conds w outer cap p r m image run
    ⟨stack, self, new, read, write, lined, few, small, len, at_, size, room, back, link⟩
  have count : DataAccess p.readable (vm + 360) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have base : DataAccess p.readable (vm + 352) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have limit : DataAccess p.readable (vm + 368) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have update : DataAccess p.writable (vm + 360) 8 :=
    Spend.rvSlot write lined (by decide) (by decide) (by decide)
  have more : word outer.length + 1 = word (outer.length + 1) := (BitVec.ofNat_add _ _).symm
  cond_piece $code 112 108
  rw [self, len, at_, size, more, ite_eq_left (decide_eq_true (by
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega))]
  refine ⟨count, base, limit, ?_⟩
  rv_block mapped
  rw [self]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  rw [Loop.last_slot, new]
  refine putCode mapped ex room fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  rw [stack, link]
  exact ⟨back, rfl, rfl, trivial⟩))

set_option hygiene false in
/-- Decode the call of growslice. -/
macro "cond_grows " code:ident : tactic => `(tactic| (
  intro sp vm conds w n p r m image run
    ⟨stack, self, new, read, lined, small, len, at_, size, write, align⟩
  have count : DataAccess p.readable (vm + 360) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have base : DataAccess p.readable (vm + 352) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have limit : DataAccess p.readable (vm + 368) 8 :=
    Spend.rvSlot read lined (by decide) (by decide) (by decide)
  have more : word n + 1 = word (n + 1) := (BitVec.ofNat_add _ _).symm
  cond_piece $code 112 36
  rw [self, len, at_, size, more, ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  refine ⟨count, base, limit, ?_⟩
  rv_block mapped
  frame_run mapped ex run write align [stack, new]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- Decode the stores of a new array. The barrier has the given offset from the
start of the block. -/
macro "cond_renews " code:ident far:term:max : tactic => `(tactic| (
  intro sp ra vm array cap w outer p r m image run ⟨stack, new, len, size, read, align, self,
    write, lined, flag, off, kept, room, link⟩
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.writable (vm + o) 8 := Spend.rvSlot write lined fits (by decide) even
  cond_piece $code 148 72
  rw [stack, self, size]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  refine putCode mapped ex (slot _ (by decide) (by decide)) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  rw [show site + $far = btcdRV64Barrier by subst eq; rfl, off, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  rv_block mapped
  rw [new]
  refine putCode mapped ex (slot _ (by decide) (by decide)) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  rw [stack, show readLE (storeLE 8 (storeLE 8 m (vm + 368) cap) (vm + 352) array) (sp + 80) 8 = w
    from kept, len]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  refine putCode mapped ex (slot _ (by decide) (by decide)) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  rw [len, new, Loop.last_slot]
  refine putCode mapped ex room fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  have link' : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 368) cap) (vm + 352)
      array) (vm + 360) (word (outer.length + 1))) (lastCond array outer) w) sp 8 = ra := link
  rw [stack, link']
  exact ⟨slot_first 8 read align (by decide) (by decide), rfl, rfl, trivial, trivial, rfl⟩))

private theorem opIf_opens : Opens btcdRV64OpIfBase btcdRV64OpIf := by cond_opens btcdRV64OpIf

private theorem opIf_asks : Asks btcdRV64OpIfBase btcdRV64OpIf := by cond_asks btcdRV64OpIf

private theorem opIf_skips : Skips btcdRV64OpIfBase btcdRV64OpIf := by cond_skips btcdRV64OpIf

private theorem opIf_refuses : Refuses btcdRV64OpIfBase btcdRV64OpIf := by cond_refuses btcdRV64OpIf

private theorem opIf_takes : Takes btcdRV64OpIfBase btcdRV64OpIf false := by cond_takes btcdRV64OpIf

private theorem opIf_stores : Stores btcdRV64OpIfBase btcdRV64OpIf := by cond_stores btcdRV64OpIf

private theorem opIf_grows : Grows btcdRV64OpIfBase btcdRV64OpIf := by cond_grows btcdRV64OpIf

private theorem opIf_renews : Renews btcdRV64OpIfBase btcdRV64OpIf := by
  cond_renews btcdRV64OpIf (6#64 + (8196096 + -2010))

/-- The code of opcodeIf. -/
theorem opIf_code : Code btcdRV64OpIfBase btcdRV64OpIf false :=
  ⟨opIf_opens, opIf_asks, opIf_skips, opIf_refuses, opIf_takes, opIf_stores, opIf_grows,
    opIf_renews⟩

private theorem opNotIf_opens : Opens btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_opens btcdRV64OpNotIf

private theorem opNotIf_asks : Asks btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_asks btcdRV64OpNotIf

private theorem opNotIf_skips : Skips btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_skips btcdRV64OpNotIf

private theorem opNotIf_refuses : Refuses btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_refuses btcdRV64OpNotIf

private theorem opNotIf_takes : Takes btcdRV64OpNotIfBase btcdRV64OpNotIf true := by
  cond_takes btcdRV64OpNotIf

private theorem opNotIf_stores : Stores btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_stores btcdRV64OpNotIf

private theorem opNotIf_grows : Grows btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_grows btcdRV64OpNotIf

private theorem opNotIf_renews : Renews btcdRV64OpNotIfBase btcdRV64OpNotIf := by
  cond_renews btcdRV64OpNotIf (6#64 + (8192000 + 1862))

/-- The code of opcodeNotIf. -/
theorem opNotIf_code : Code btcdRV64OpNotIfBase btcdRV64OpNotIf true :=
  ⟨opNotIf_opens, opNotIf_asks, opNotIf_skips, opNotIf_refuses, opNotIf_takes, opNotIf_stores,
    opNotIf_grows, opNotIf_renews⟩

end BtcLean.Impl.ISA.RV64.OpIf
