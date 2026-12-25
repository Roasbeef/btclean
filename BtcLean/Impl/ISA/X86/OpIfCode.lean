import BtcLean.Impl.ISA.LoopIfMode
import BtcLean.Impl.ISA.X86.IfPop
import BtcLean.Impl.ISA.X86.GrowWords
import BtcLean.Impl.ISA.X86.LoopElse

/-!
  # The blocks of btcd's opcodeIf and opcodeNotIf on x86-64

  Both functions ask popIfBool for a value if the current branch runs. Then they
  append a word to the array of the open conditionals, and growslice makes a
  longer array when the old one is full.

  Checked claims:
  * Every block of the two functions runs to its next call or to its return and
    makes only the stores of its contract.
  * opcodeNotIf differs from opcodeIf only in the use of the value.
-/

namespace BtcLean.Impl.ISA.X86.OpIf

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (some_open last_slot)

set_option maxRecDepth 32768

/-- The frame of both functions and the argument slots of their caller. -/
abbrev layout : Layout := ⟨80, 40⟩

/-- The function opens its frame and saves the engine. If the current branch
runs, it asks popIfBool for the value. Otherwise it goes on at `join` with a word
for a branch that does not run. -/
def Opens (base : Word) (code : Array (BitVec 8)) (join : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm conds : Word} {depth : Nat} {I : Word → Prop}
    {start first : Memory} {s : State} {cs : List Bool},
    Linked p I start (base, code) → Canonical p → 8 ≤ depth →
    Kept p H layout sp g depth I start first [(80, 8, link)] 0 s.mem →
    Runs base (sp + word 80) g s → s.regs 6 = vm → Span p.readable vm 440 →
    Source p H ⟨sp, depth, layout.top⟩ s.mem (vm + 352) 24 →
    Source p H ⟨sp, depth, layout.top⟩ s.mem conds (8 * cs.length) → cs.length < 2 ^ 59 →
    readLE s.mem (vm + 352) 8 = conds → readLE s.mem (vm + 360) 8 = word cs.length →
    Conds s.mem conds cs →
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(120, 8, vm), (80, 8, link)] 0 m ∧
      if cs.all id then Enters btcdAMD64PopIfBoolBase (base + word 63) sp g m u ∧ u.regs 0 = vm
      else Runs (base + word join) sp g u ∧ u.mem = m ∧ u.regs 6 = vm ∧ u.regs 2 = 2

/-- Decode the first blocks. -/
macro "if_open " base:ident join:num : tactic => `(tactic| (
    intro p H sp g link vm conds depth I start first s cs code user deep h run at_ read record
      array small base_ len words
    have ex := code.1
    have k := h.rebase
    have text := code.now k.frame
    dsimp only at text ex
    refine from_pc run.pc ?_
    go_open user code k text run 80 72 [(80, 8, link)]
    go_put user code k text 120 8 (vm) at_
    go_step text run [at_]
    rename_i m
    have engine (off k : Nat) (fits : off + k ≤ 440) :
        UserSpan p.readable (vm + BitVec.ofNat 64 off) k := user.read (read.field off k fits)
    have b' : readLE m (vm + 352) 8 = conds := by
      refine Eq.trans ?_ base_
      simpa [word] using k.load record 0 8 (by decide)
    have n' : readLE m (vm + 360) 8 = word cs.length := by
      refine Eq.trans ?_ len
      simpa [word, BitVec.add_assoc] using k.load record 8 8 (by decide)
    have write := k.below user deep
    have asks (r : Nat → Word) (f : Flags) (r4 : r 4 = sp) (r14 : r 14 = g) (r46 : r 46 = 0)
        (r47 : r 47 = 0) (r6 : r 6 = vm) :
        CheckedArrives p ⟨$base + 55#64, r, f, m, s.fsBase⟩ fun u =>
          Enters btcdAMD64PopIfBoolBase ($base + word 63) sp g m u ∧ u.regs 0 = vm := by
      x86_block text
      simp only [r4]
      exact ⟨write, by dsimp only; decide, _, .refl,
        ⟨⟨by dsimp only; decide, rfl, r14, r46, r47⟩, rfl⟩, r6⟩
    rw [n']
    refine ⟨engine 360 8 (by decide), ?_⟩
    cases cs with
    | nil =>
      rw [ite_eq_left (by decide)]
      refine arrives_mono (asks _ _ rfl run.thread run.low run.high at_) fun u h => ⟨m, k, h⟩
    | cons c outer =>
      simp only [List.length_cons] at small array
      rw [List.length_cons, ite_eq_right (show ¬(word (outer.length + 1) == 0) = true
        from some_open _ (by omega))]
      go_step text 55 run [at_, b', n']
      rw [show word (outer.length + 1) <<< 3 + -8 = word (8 * outer.length) from last_slot _]
      have value : readLE m (conds + word (8 * outer.length)) 8 = condWord c outer :=
        (k.load array (8 * outer.length) 8 (by omega)).trans words.1
      refine ⟨engine 352 8 (by decide), user.read (array.1.field (8 * outer.length) 8 (by omega)),
        ?_⟩
      rw [value]
      by_cases runs : (c :: outer).all id = true
      · rw [condWord_one.mpr runs, ite_eq_right (by decide)]
        refine arrives_mono (asks _ _ rfl run.thread run.low run.high at_) fun u h => ⟨m, k, ?_⟩
        rw [ite_eq_left runs]
        exact h
      have ne : condWord c outer ≠ 1 := fun one => runs (condWord_one.mp one)
      rw [ite_eq_left (by simpa using ne)]
      go_step text $join run [at_]
      refine ⟨by dsimp only; decide, _, .refl, m, k, ?_⟩
      rw [ite_eq_right runs]
      exact ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl, at_, rfl⟩))

private theorem if_opens : Opens btcdAMD64OpIfBase btcdAMD64OpIf 96 := by
  if_open btcdAMD64OpIfBase 96

private theorem not_opens : Opens btcdAMD64OpNotIfBase btcdAMD64OpNotIf 99 := by
  if_open btcdAMD64OpNotIfBase 99

/-- After popIfBool the function returns the error. -/
def Refuses (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (base, code) → Canonical p → link.toNat < 2 ^ 47 →
    Kept p H layout sp g depth I start first [(120, 8, vm), (80, 8, link)] cost s.mem →
    Runs (base + word 63) sp g s → s.regs 3 ≠ 0 →
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 3

/-- Decode the return of an error. -/
macro (name := ifRefuse) "if_refuse" : tactic => `(tactic| (
    intro p H sp g link vm depth cost I start first s code user canonical k run bad
    have ex := code.1
    have text := code.now k.frame
    dsimp only at text ex
    have ret := known% k 80 8 link
    refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret, BitVec.add_assoc]
    exact ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide),
      by rwa [show readLE s.mem (sp + 80#64) 8 = link from ret],
      ⟨ret, rfl, run.thread, run.low, run.high⟩⟩))

private theorem if_refuses : Refuses btcdAMD64OpIfBase btcdAMD64OpIf := by
  if_refuse

private theorem not_refuses : Refuses btcdAMD64OpNotIfBase btcdAMD64OpNotIf := by
  if_refuse

/-- Otherwise it goes on with the word of the new conditional. -/
def Takes (base : Word) (code : Array (BitVec 8)) (neg : Bool) (join : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State} {b : Bool},
    Linked p I start (base, code) → Canonical p →
    Kept p H layout sp g depth I start first [(120, 8, vm), (80, 8, link)] cost s.mem →
    Runs (base + word 63) sp g s → s.regs 3 = 0 → s.regs 0 = mark b →
    CheckedArrives p s fun u => Runs (base + word join) sp g u ∧ u.mem = s.mem ∧
      u.regs 6 = vm ∧ u.regs 2 = mark (if neg then !b else b)

/-- Decode the use of the value. -/
macro "if_take " join:num : tactic => `(tactic| (
    intro p H sp g link vm depth cost I start first s b code user k run fine value
    have ex := code.1
    have text := code.now k.frame
    dsimp only at text ex
    have engine := known% k 120 8 vm
    refine from_pc run.pc ?_
    go_step text run [fine]
    rw [ite_eq_right (by decide)]
    go_step text $join run [engine, value]
    refine ⟨k.get user 120 8 (by decide), by dsimp only; decide, _, .refl,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, ?_⟩
    cases b <;> rfl))

private theorem if_takes : Takes btcdAMD64OpIfBase btcdAMD64OpIf false 96 := by
  if_take 96

private theorem not_takes : Takes btcdAMD64OpNotIfBase btcdAMD64OpNotIf true 99 := by
  if_take 99

/-- The slice has room for one more word. -/
theorem enough {n room : Nat} (few : n + 1 ≤ room) (small : room < 2 ^ 63) :
    (!decide ((word room).toNat < (word (n + 1)).toNat)) = true := by
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  simpa using few

/-- With room in the array the function stores the new word and the new length
and returns nil. -/
def Stores (base : Word) (code : Array (BitVec 8)) (join : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm array value : Word} {depth cost n room : Nat}
    {I : Word → Prop} {start first : Memory} {s : State},
    Linked p I start (base, code) → Canonical p → link.toNat < 2 ^ 47 →
    Kept p H layout sp g depth I start first [(120, 8, vm), (80, 8, link)] cost s.mem →
    Runs (base + word join) sp g s → s.regs 6 = vm → s.regs 2 = value →
    Span p.readable vm 440 → Span p.writable vm 440 →
    readLE s.mem (vm + 352) 8 = array → readLE s.mem (vm + 360) 8 = word n →
    readLE s.mem (vm + 368) 8 = word room → n + 1 ≤ room → room < 2 ^ 60 →
    Span p.writable (array + word (8 * n)) 8 →
    readLE (storeLE 8 (storeLE 8 s.mem (vm + 360) (word (n + 1))) (array + word (8 * n)) value)
      (sp + word 80) 8 = link →
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.regs 0 = 0 ∧
      u.mem = storeLE 8 (storeLE 8 s.mem (vm + 360) (word (n + 1))) (array + word (8 * n)) value

/-- Decode the stores to the old array. -/
macro (name := ifStore) "if_store" : tactic => `(tactic| (
    intro p H sp g link vm array value depth cost n room I start first s code user canonical k run
      at_ new read write base_ len size few small slot back
    have ex := code.1
    have text := code.now k.frame
    dsimp only at text ex
    have engine (off k : Nat) (fits : off + k ≤ 440) :
        UserSpan p.readable (vm + BitVec.ofNat 64 off) k := user.read (read.field off k fits)
    refine from_pc run.pc ?_
    go_step text run [at_, base_, len, size, show word n + 1 = word (n + 1) from
      (BitVec.ofNat_add n 1).symm]
    refine ⟨engine 368 8 (by decide), engine 360 8 (by decide), engine 352 8 (by decide), ?_⟩
    rw [ite_eq_left (enough few (by omega))]
    go_step text run [at_]
    refine store_next text ex (user.write (write.field 360 8 (by decide))) fun text => ?_
    go_step text run [new]
    rw [show word (n + 1) <<< 3 + -8 = word (8 * n) from last_slot _]
    refine store_next text ex (user.write slot) fun text => ?_
    go_step text run [BitVec.add_assoc]
    change readLE _ (sp + 80#64) 8 = link at back
    exact ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide), by rwa [back],
      ⟨back, rfl, run.thread, run.low, run.high⟩⟩))

private theorem if_stores : Stores btcdAMD64OpIfBase btcdAMD64OpIf 96 := by
  if_store

private theorem not_stores : Stores btcdAMD64OpNotIfBase btcdAMD64OpNotIf 99 := by
  if_store

/-- With a full array the function saves the new word and asks for a longer
array. The call returns to `next`. -/
def Grows (base : Word) (code : Array (BitVec 8)) (join next : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm array value : Word} {depth cost n : Nat}
    {I : Word → Prop} {start first : Memory} {s : State},
    Linked p I start (base, code) → Canonical p → 8 ≤ depth →
    Kept p H layout sp g depth I start first [(120, 8, vm), (80, 8, link)] cost s.mem →
    Runs (base + word join) sp g s → s.regs 6 = vm → s.regs 2 = value →
    Span p.readable vm 440 →
    readLE s.mem (vm + 352) 8 = array → readLE s.mem (vm + 360) 8 = word n →
    readLE s.mem (vm + 368) 8 = word n → n < 2 ^ 60 →
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(64, 8, value), (120, 8, vm), (80, 8, link)] cost
        m ∧
      Enters btcdAMD64GrowSliceBase (base + word next) sp g m u ∧ u.regs 0 = array ∧
      u.regs 3 = word (n + 1) ∧ u.regs 1 = word n ∧ u.regs 7 = 1 ∧
      u.regs 6 = btcdAMD64IntTypeBase

/-- The slice has no room for one more word. -/
theorem full {n : Nat} (small : n < 2 ^ 60) :
    ¬(!decide ((word n).toNat < (word (n + 1)).toNat)) = true := below_words (by omega) (by omega)

/-- Decode the call of growslice. -/
macro "if_grow " base:ident type:num : tactic => `(tactic| (
    intro p H sp g link vm array value depth cost n I start first s code user deep k run
      at_ new read base_ len size small
    have ex := code.1
    have text := code.now k.frame
    dsimp only at text ex
    have engine (off k : Nat) (fits : off + k ≤ 440) :
        UserSpan p.readable (vm + BitVec.ofNat 64 off) k := user.read (read.field off k fits)
    refine from_pc run.pc ?_
    go_step text run [at_, base_, len, size, show word n + 1 = word (n + 1) from
      (BitVec.ofNat_add n 1).symm]
    refine ⟨engine 368 8 (by decide), engine 360 8 (by decide), engine 352 8 (by decide), ?_⟩
    rw [ite_eq_right (full small)]
    go_step text run [new]
    go_put user code k text 64 8 (value) rfl
    go_step text run []
    exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl,
      show $base + BitVec.ofNat 64 $type = btcdAMD64IntTypeBase by decide⟩))

private theorem if_grows : Grows btcdAMD64OpIfBase btcdAMD64OpIf 96 147 := by
  if_grow btcdAMD64OpIfBase 2332832

private theorem not_grows : Grows btcdAMD64OpNotIfBase btcdAMD64OpNotIf 99 155 := by
  if_grow btcdAMD64OpNotIfBase 2332544

/-- After growslice the function stores the new array with its capacity. Then it
stores the new word and the new length and returns nil. -/
def Renews (base : Word) (code : Array (BitVec 8)) (next : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm array value cap : Word} {depth cost n : Nat}
    {I : Word → Prop} {start first : Memory} {s : State},
    Linked p I start (base, code) → Canonical p → link.toNat < 2 ^ 47 →
    Kept p H layout sp g depth I start first [(64, 8, value), (120, 8, vm), (80, 8, link)] cost
      s.mem →
    Runs (base + word next) sp g s → s.regs 0 = array → s.regs 3 = word (n + 1) →
    s.regs 1 = cap → Span p.writable vm 440 → Span p.writable (array + word (8 * n)) 8 →
    UserSpan p.readable btcdAMD64Barrier 4 →
    readLE (storeLE 8 s.mem (vm + 368) cap) btcdAMD64Barrier 4 = 0 →
    readLE (storeLE 8 (storeLE 8 s.mem (vm + 368) cap) (vm + 352) array) (sp + word 64) 8 =
      value →
    readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 s.mem (vm + 368) cap) (vm + 352) array)
      (vm + 360) (word (n + 1))) (array + word (8 * n)) value) (sp + word 80) 8 = link →
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.regs 0 = 0 ∧
      u.mem = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 s.mem (vm + 368) cap) (vm + 352) array)
        (vm + 360) (word (n + 1))) (array + word (8 * n)) value

/-- Decode the stores after growslice. -/
macro "if_renew " base:ident join:num flag:num : tactic => `(tactic| (
    intro p H sp g link vm array value cap depth cost n I start first s code user canonical k run
      r0 r3 r1 write slot flag off new back
    have ex := code.1
    have text := code.now k.frame
    dsimp only at text ex
    have engine (off k : Nat) (fits : off + k ≤ 440) :
        UserSpan p.writable (vm + BitVec.ofNat 64 off) k := user.write (write.field off k fits)
    have self := known% k 120 8 vm
    refine from_pc run.pc ?_
    go_step text run [self, r1]
    refine ⟨k.get user 120 8 (by decide), ?_⟩
    refine store_next text ex (engine 368 8 (by decide)) fun text => ?_
    go_step text run []
    rw [show $base + BitVec.ofNat 64 $flag = btcdAMD64Barrier by decide, off]
    refine ⟨flag, ?_⟩
    rw [ite_eq_left (by decide)]
    go_step text run [r0]
    refine store_next text ex (engine 352 8 (by decide)) fun text => ?_
    go_step text $join run []
    change readLE _ (sp + 64) 8 = value at new
    rw [new]
    refine ⟨k.get user 64 8 (by decide), ?_⟩
    go_step text run [r3]
    refine store_next text ex (engine 360 8 (by decide)) fun text => ?_
    go_step text run [r0, r3]
    rw [show word (n + 1) <<< 3 + -8 = word (8 * n) from last_slot _]
    refine store_next text ex (user.write slot) fun text => ?_
    go_step text run [BitVec.add_assoc]
    change readLE _ (sp + 80#64) 8 = link at back
    exact ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide), by rwa [back],
      ⟨back, rfl, run.thread, run.low, run.high⟩⟩))

private theorem if_renews : Renews btcdAMD64OpIfBase btcdAMD64OpIf 147 := by
  if_renew btcdAMD64OpIfBase 202 8677584

private theorem not_renews : Renews btcdAMD64OpNotIfBase btcdAMD64OpNotIf 155 := by
  if_renew btcdAMD64OpNotIfBase 210 8677296

/-- The code of one of the two functions. The number `join` is the place where all
cases meet, and `next` is the return address of growslice. -/
structure Blocks (base : Word) (code : Array (BitVec 8)) (neg : Bool) (join next : Nat) : Prop where
  /-- The start. -/
  opens : Opens base code join
  /-- The return of an error. -/
  refuses : Refuses base code
  /-- The use of the value. -/
  takes : Takes base code neg join
  /-- The stores to the old array. -/
  stores : Stores base code join
  /-- The call of growslice. -/
  grows : Grows base code join next
  /-- The stores after growslice. -/
  renews : Renews base code next
  /-- The return addresses are canonical. -/
  canonical : (base + word 63).toNat < 2 ^ 47 ∧ (base + word next).toNat < 2 ^ 47

/-- The code of opcodeIf. -/
theorem if_code : Blocks btcdAMD64OpIfBase btcdAMD64OpIf false 96 147 :=
  ⟨if_opens, if_refuses, if_takes, if_stores, if_grows, if_renews, by decide⟩

/-- The code of opcodeNotIf. -/
theorem not_code : Blocks btcdAMD64OpNotIfBase btcdAMD64OpNotIf true 99 155 :=
  ⟨not_opens, not_refuses, not_takes, not_stores, not_grows, not_renews, by decide⟩

end BtcLean.Impl.ISA.X86.OpIf
