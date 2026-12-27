import BtcLean.Impl.ISA.HandlerStage
import BtcLean.Impl.ISA.LoopCond
import BtcLean.Impl.ISA.LoopGrown

/-!
  # The rule and the stores of OP_IF and OP_NOTIF

  In a branch that runs, both opcodes take a Boolean value off the main stack.
  In a tapscript the value must be empty or the byte 1. In a branch that does
  not run, they open a conditional that does not run either. btcd appends the
  new word to the array of the open conditionals.

  Checked claims:
  * The four cases of the Script rule.
  * After the stores in the old array the memory holds the new state.
  * The same is true for a new array with a copy of the old words.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState Opcode ScriptError castToBool)

variable {p : Permissions} {H : GoHeap} {j : Job} {v : Visit} {m mid heap : Memory} {c neg : Bool}
  {top : List UInt8} {rest : List (List UInt8)} {array : Word} {n size cost : Nat}

/-- In a branch that does not run the new conditional does not run. -/
theorem if_skipped (op : Opcode.ofByte v.op = .opIf neg) (closed : v.st.conditions.all id = false) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st =
      .ok { v.st with stack := v.st.stack, conditions := false :: v.st.conditions } := by
  simp only [opcodeRule, op, closed, Script.Interpreter.conditional]
  rfl

/-- Without a value the opcode fails. -/
theorem if_empty (op : Opcode.ofByte v.op = .opIf neg) (runs : v.st.conditions.all id = true)
    (none : v.st.stack = []) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error .unbalancedConditional := by
  simp only [opcodeRule, op, runs, Script.Interpreter.execute, Script.Interpreter.conditional,
    none, ite_true]

/-- In a tapscript other values than the empty one and the byte 1 fail. -/
theorem if_wide (op : Opcode.ofByte v.op = .opIf neg) (runs : v.st.conditions.all id = true)
    (some : v.st.stack = top :: rest)
    (bad : j.ctx.sigVersion = .tapscript ∧ top ≠ [] ∧ top ≠ [1]) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error .tapscriptMinimalIf := by
  simp only [opcodeRule, op, runs, Script.Interpreter.execute, Script.Interpreter.conditional,
    some, ite_true]
  rw [ite_eq_left bad]

/-- Otherwise the value decides about the new conditional. -/
theorem if_taken (op : Opcode.ofByte v.op = .opIf neg) (runs : v.st.conditions.all id = true)
    (some : v.st.stack = top :: rest)
    (fine : ¬(j.ctx.sigVersion = .tapscript ∧ top ≠ [] ∧ top ≠ [1])) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st =
      .ok { v.st with
        stack := rest
        conditions := (if neg then !castToBool top else castToBool top) :: v.st.conditions } := by
  simp only [opcodeRule, op, runs, Script.Interpreter.execute, Script.Interpreter.conditional,
    some, ite_true]
  rw [ite_eq_right fine]

/-- The runtime moved the first `n` words of an array to a new one. -/
structure Regrown (p : Permissions) (H : GoHeap) (old new : Word) (n cap : Nat)
    (m heap : Memory) : Prop where
  /-- The new array has room for one more word, and its size is bounded. -/
  size : n + 1 ≤ cap ∧ cap ≤ 2 * n + 1024
  /-- A full array grows by a quarter or more. This is the rule of Go's `nextslicecap`. -/
  wide : 5 * n ≤ 4 * cap
  /-- It is aligned. -/
  lined : new.toNat % 8 = 0
  /-- It can be read. -/
  read : Span p.readable new (8 * cap)
  /-- It can be written. -/
  write : Span p.writable new (8 * cap)
  /-- It was free. -/
  free : ∀ i < 8 * cap, ¬H.live m (new + word i)
  /-- It is now in use. -/
  live : ∀ i < 8 * cap, H.live heap (new + word i)
  /-- It starts with the old words. -/
  copied : ∀ i < 8 * n, heap (new + word i) = m (old + word i)
  /-- The room shrinks by the charge. -/
  grown : H.Grown (H.charge (8 * cap)) m heap

/-- After the removal of an item the memory still holds the state, with the
other items on the main stack. -/
theorem Given.popped (h : Given j v m)
    (spent : GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] cost
      m heap) (cheap : cost ≤ j.fee)
    (stack : ∃ items, rest = items.map Item.bytes ∧
      Stacked j.p v.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items) :
    Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room { v.st with stack := rest } heap := by
  have listed : ∀ r ∈ [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)],
      ∃ k ∈ [1, 5], (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨5, by simp, rfl⟩
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      j.fee m heap := spent.wider (fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · obtain ⟨k, _, eq⟩ := listed r mem
      exact .tail _ (List.mem_of_getElem? eq)) cheap
  have top : 48 ≤ v.a.top := h.area.2.ge
  exact h.holds.rebuild [1, 5]
    ⟨fun x mem => ⟨mem, (h.holds.inputs (J := v.I) h.frame top wide x mem).2⟩, fun r mem =>
      ⟨(h.holds.still r mem).after spent.grown, h.holds.quiet h.frame top wide r mem⟩⟩
    (fun i q at_ ne => (h.holds.others h.frame top spent [1, 5] listed at_ ne).1)
    (fun r mem => (h.holds.owned r mem).after spent.grown)
    (.inr stack) (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩)
    (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl, rfl⟩)

/-- The two stores in an array with room for one more word. -/
def appended (m : Memory) (vm array : Word) (c : Bool) (outer : List Bool) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 360) (word (outer.length + 1))) (lastCond array outer)
    (condWord c outer)

/-- Cells of a list whose members are apart. -/
theorem apart_at {l : List (Word × Nat)} (all : l.Pairwise Apart) {i k : Nat} {q r : Word × Nat}
    (one : l[i]? = some q) (two : l[k]? = some r) (ne : i ≠ k) : Apart q r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp two
  have pairs := List.pairwise_iff_getElem.mp all
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact pairs i k hi hk lt
  · exact (pairs k i hk hi gt).symm

/-- An offset in the record of the slice. -/
theorem in_record (vm : Word) (k i : Nat) :
    vm + word (352 + k) + BitVec.ofNat 64 i - (vm + 352) = word (k + i) := by
  rw [word, word, BitVec.ofNat_add, BitVec.ofNat_add, show (352 : Word) = BitVec.ofNat 64 352 from
    rfl]
  rw [← BitVec.add_assoc, BitVec.add_assoc (vm + _), BitVec.add_comm (vm + _),
    BitVec.add_sub_cancel]

/-- The new word goes to the end of the array, which is the old one or a new
one. -/
theorem Given.append (h : Given j v m)
    (spent : GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.vm + 352, 24),
      (j.pl.main, 24 * j.pl.rows)] cost m mid)
    (cheap : cost + j.hoard v.st.validationWeight size ≤
      j.fee + j.hoard v.st.validationWeight v.room)
    (stack : ∃ items, rest = items.map Item.bytes ∧
      Stacked j.p v.I mid (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (place : (array = v.conds ∧ size = v.room) ∨
      (∀ i < 8 * size, ¬j.H.live m (array + word i)) ∧
        GoOwned j.p j.H v.a v.I array (8 * size) mid)
    (base : readLE mid (j.pl.vm + 352) 8 = array) (cap : readLE mid (j.pl.vm + 368) 8 = word size)
    (line : array.toNat % 8 = 0) (few : v.st.conditions.length + 1 ≤ size)
    (small : size < 2 ^ 60) (words : Conds mid array v.st.conditions) :
    After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions }) 0
      (appended mid j.pl.vm array c v.st.conditions) := by
  have apart : (cells j.pl array size j.ctx.sigVersion).Pairwise Apart := by
    rcases place with ⟨rfl, rfl⟩ | ⟨free, _⟩
    · exact h.holds.apart
    · exact h.holds.cells_moved free
  have own3 : GoOwned j.p j.H v.a v.I (j.pl.vm + 352) 24 mid :=
    (h.holds.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])).after spent.grown
  have own7 : GoOwned j.p j.H v.a v.I array (8 * size) mid := by
    rcases place with ⟨rfl, rfl⟩ | ⟨_, own⟩
    · exact (h.holds.owned (v.conds, 8 * v.room) (by simp [cells])).after spent.grown
    · exact own
  have fits := own7.read.1
  let next := storeLE 8 mid (j.pl.vm + 360) (word (v.st.conditions.length + 1))
  have writes1 : Changes [(j.pl.vm + 352, 24)] mid next :=
    .store (width := 8) (off := 8) (.head _) (by decide) (BitVec.add_assoc _ _ _).symm _ _
  have writes2 : Changes [(array, 8 * size)] next
      (appended mid j.pl.vm array c v.st.conditions) :=
    .store (width := 8) (off := 8 * v.st.conditions.length) (.head _) (by omega) rfl _ _
  have grown1 : j.H.Grown 0 mid next :=
    (GoSpent.store (rs := [(j.pl.vm + 352, 24)]) own3 (.head _) writes1).grown
  have away {x : Word} (one : 24 ≤ (x - (j.pl.vm + 352)).toNat)
      (two : 8 * size ≤ (x - array).toNat) :
      appended mid j.pl.vm array c v.st.conditions x = mid x :=
    (writes2 x fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact two).trans
      (writes1 x fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact one)
  have keep {i : Nat} {q : Word × Nat} (at_ : (cells j.pl array size j.ctx.sigVersion)[i]? = some q)
      (ne3 : i ≠ 3) (ne7 : i ≠ 7) : ∀ x, Hits q x →
        appended mid j.pl.vm array c v.st.conditions x = mid x := fun x hit =>
    away (Nat.le_of_not_lt fun bad => apart_at apart at_ (k := 3) rfl ne3 x hit bad)
      (Nat.le_of_not_lt fun bad => apart_at apart at_ (k := 7) rfl ne7 x hit bad)
  have total : GoSpent j.H v.a.sp (slots v.a.sp :: [(j.pl.vm + 296, 8), (j.pl.vm + 352, 24),
      (j.pl.main, 24 * j.pl.rows), (v.conds, 8 * v.room)]) cost m
        (appended mid j.pl.vm array c v.st.conditions) := by
    have one := (spent.trans (.store own3 (by simp) writes1)).wider
      (qs := [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.vm + 352, 24), (j.pl.main, 24 * j.pl.rows),
        (v.conds, 8 * v.room)])
      (by simp) (more := cost) (by omega)
    rcases place with ⟨rfl, rfl⟩ | ⟨free, _⟩
    · exact (one.trans (.store (own7.after grown1) (by simp) writes2)).wider (fun _ h => h) le_rfl
    · exact one.fill free writes2
  obtain ⟨items, eq, count, le, rows, bytes⟩ := stack
  have same : ∀ x, v.I x → v.I x ∧ appended mid j.pl.vm array c v.st.conditions x = mid x :=
    fun x mem => ⟨mem, away (own3.apart x mem) (own7.apart x mem)⟩
  have cell {i : Nat} {q : Word × Nat} (at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? =
      some q) : q.1.toNat + q.2 ≤ 2 ^ 64 :=
    (h.holds.owned q (List.mem_of_getElem? at_)).read.1
  have inside (off : Nat) (gap : off + 8 ≤ 360 ∨ 368 ≤ off) (low : 352 ≤ off)
      (high : off + 8 ≤ 376) :
      readLE (appended mid j.pl.vm array c v.st.conditions) (j.pl.vm + word off) 8 =
        readLE mid (j.pl.vm + word off) 8 := by
    refine Eq.trans (writes2.read (.single fun i lt => ?_))
      ((Segwit.gap_disjoint (b := 360) (c := off) (n := 8) (k := 8) (by omega) (by omega)
        (by omega)).read_store _ _)
    refine Nat.le_of_not_lt fun bad => ?_
    refine apart_at apart (i := 7) (k := 3) rfl rfl (by decide) _ bad ?_
    change (j.pl.vm + word off + BitVec.ofNat 64 i - (j.pl.vm + 352)).toNat < 24
    have : j.pl.vm + word off + BitVec.ofNat 64 i - (j.pl.vm + 352) = word (off - 352 + i) := by
      have := in_record j.pl.vm (off - 352) i
      rwa [show 352 + (off - 352) = off by omega] at this
    rw [this, word, BitVec.toNat_ofNat]
    omega
  have length : readLE (appended mid j.pl.vm array c v.st.conditions) (j.pl.vm + 360) 8 =
      word (v.st.conditions.length + 1) := by
    refine Eq.trans (writes2.read (.single fun i lt => ?_)) (Scan.read_eight _ _ _)
    refine Nat.le_of_not_lt fun bad => ?_
    refine apart_at apart (i := 7) (k := 3) rfl rfl (by decide) _ bad ?_
    change (j.pl.vm + 360 + BitVec.ofNat 64 i - (j.pl.vm + 352)).toNat < 24
    have : j.pl.vm + 360 + BitVec.ofNat 64 i - (j.pl.vm + 352) = word (8 + i) :=
      in_record j.pl.vm 8 i
    rw [this, word, BitVec.toNat_ofNat]
    omega
  have place' : (array = v.conds ∧ size = v.room) ∨
      (∀ i < 8 * size, ¬j.H.live m (array + word i)) ∧ GoOwned j.p j.H v.a v.I array (8 * size)
        (appended mid j.pl.vm array c v.st.conditions) :=
    place.imp id fun ⟨free, own⟩ => ⟨free, (own.after grown1).after
      (GoSpent.store (rs := [(array, 8 * size)]) (own.after grown1) (.head _) writes2).grown⟩
  have old : ∀ x, Hits (array, 8 * v.st.conditions.length) x →
      appended mid j.pl.vm array c v.st.conditions x = mid x := by
    intro x hit
    obtain ⟨o, lt, rfl⟩ := hit.offset
    have bound := array.isLt
    dsimp only at lt
    have at_ : (array + word o - array).toNat = o := by
      rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine Eq.trans (Changes.store (rs := [(lastCond array v.st.conditions, 8)]) (width := 8)
      (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm next _ _ fun r mem => ?_)
        (writes1 _ fun r mem => ?_)
    · obtain rfl := List.mem_singleton.mp mem
      dsimp only
      rw [lastCond, word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · obtain rfl := List.mem_singleton.mp mem
      refine Nat.le_of_not_lt fun bad => ?_
      refine apart_at apart (i := 7) (k := 3) rfl rfl (by decide) _ ?_ bad
      change (array + word o - array).toNat < 8 * size
      omega
  exact h.opened total cheap ⟨items, eq, stacked_kept ⟨count, le, rows, bytes⟩ same
    (read_first (keep (i := 1) rfl (by decide) (by decide)) (cell (i := 1) rfl) le_rfl)
    (keep (i := 5) rfl (by decide) (by decide)) (cell (i := 5) rfl)⟩ place'
    ⟨(inside 352 (by decide) (by decide) (by decide)).trans base, length,
      (inside 368 (by decide) (by decide) (by decide)).trans cap⟩ line few small
    ⟨Scan.read_eight _ _ _, conds_kept words old le_rfl (by omega)⟩

/-- The new word goes to the old array. -/
theorem Given.extend (h : Given j v m)
    (spent : GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] cost
      m mid) (cheap : cost ≤ j.fee)
    (stack : ∃ items, rest = items.map Item.bytes ∧
      Stacked j.p v.I mid (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (few : v.st.conditions.length + 1 ≤ v.room) :
    After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions }) 0
      (appended mid j.pl.vm v.conds c v.st.conditions) := by
  have at_ := h.popped spent cheap stack
  obtain ⟨line, _, small, words⟩ := at_.conditions
  exact h.append (spent.wider (by simp) le_rfl) (Nat.add_le_add_right cheap _) stack
    (.inl ⟨rfl, rfl⟩) at_.record.1 at_.record.2.2 line few small words

/-- A field with the same bytes at another place. -/
theorem read_moved {b d : Word} (same : ∀ i < n, heap (b + word i) = m (d + word i)) :
    readLE heap b n = readLE m d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i lt => same i (by omega)]
    exact congrArg (fun x : BitVec 8 => readLE m d n ||| (x.zeroExtend 64 <<< (8 * n)))
      (same n (Nat.lt_succ_self n))

/-- An array of words that moved. -/
theorem Conds.moved {conds : Word} {cs : List Bool} (h : Conds m conds cs)
    (same : ∀ i < 8 * n, heap (array + word i) = m (conds + word i)) (few : cs.length ≤ n) :
    Conds heap array cs := by
  induction cs with
  | nil => trivial
  | cons c outer ih =>
    simp only [List.length_cons] at few
    refine ⟨(read_moved fun i lt => ?_).trans h.1, ih h.2 (by omega)⟩
    have := same (8 * outer.length + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this

/-- The new word goes to a new array with a copy of the old words. -/
theorem Given.regrow (h : Given j v m)
    (spent : GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] cost
      m mid) (cheap : cost ≤ j.fee + j.growth * (size - v.room))
    (bound : v.room ≤ size ∧ size ≤ 2 * j.ctx.script.length + 1024)
    (stack : ∃ items, rest = items.map Item.bytes ∧
      Stacked j.p v.I mid (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (own : GoOwned j.p j.H v.a v.I array (8 * size) mid)
    (free : ∀ i < 8 * size, ¬j.H.live m (array + word i))
    (copied : ∀ i < 8 * v.st.conditions.length, mid (array + word i) = m (v.conds + word i))
    (line : array.toNat % 8 = 0) (few : v.st.conditions.length + 1 ≤ size)
    (small : size < 2 ^ 60) :
    After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions }) 0
      (appended (storeLE 8 (storeLE 8 mid (j.pl.vm + 368) (word size)) (j.pl.vm + 352) array)
        j.pl.vm array c v.st.conditions) := by
  have apart := h.holds.cells_moved free
  have own3 : GoOwned j.p j.H v.a v.I (j.pl.vm + 352) 24 mid :=
    (h.holds.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])).after spent.grown
  let next := storeLE 8 (storeLE 8 mid (j.pl.vm + 368) (word size)) (j.pl.vm + 352) array
  have writes : Changes [(j.pl.vm + 352, 24)] mid next :=
    (Changes.store (width := 8) (off := 16) (.head _) (by decide)
      (BitVec.add_assoc _ _ _).symm _ _).trans
        (.store (width := 8) (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
  have grown : j.H.Grown 0 mid next :=
    (GoSpent.store (rs := [(j.pl.vm + 352, 24)]) own3 (.head _) writes).grown
  have keep {i : Nat} {q : Word × Nat} (at_ : (cells j.pl array size j.ctx.sigVersion)[i]? = some q)
      (ne : i ≠ 3) : ∀ x, Hits q x → next x = mid x := fun x hit =>
    writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact Nat.le_of_not_lt fun bad => apart_at apart at_ (k := 3) rfl ne x hit bad
  have cell {i : Nat} {q : Word × Nat} (at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? =
      some q) : q.1.toNat + q.2 ≤ 2 ^ 64 :=
    (h.holds.owned q (List.mem_of_getElem? at_)).read.1
  obtain ⟨items, eq, old⟩ := stack
  have same : ∀ x, v.I x → v.I x ∧ next x = mid x := fun x mem => ⟨mem, writes x fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact own3.apart x mem⟩
  have total : GoSpent j.H v.a.sp
      [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.vm + 352, 24), (j.pl.main, 24 * j.pl.rows)] cost m
        next :=
    ((spent.wider (by simp) le_rfl).trans (.store own3 (by simp) writes)).wider (fun _ h => h)
      le_rfl
  have cap : readLE next (j.pl.vm + 368) 8 = word size :=
    ((Segwit.gap_disjoint (b := 352) (c := 368) (by decide) (by decide)
      (by decide)).read_store _ _).trans (Scan.read_eight _ _ _)
  refine h.append total (by
    have := j.hoard_grow (weight := v.st.validationWeight) bound.1 bound.2
    omega) ⟨items, eq, stacked_kept old same
    (read_first (keep (i := 1) rfl (by decide)) (cell (i := 1) rfl) le_rfl)
    (keep (i := 5) rfl (by decide)) (cell (i := 5) rfl)⟩
    (.inr ⟨free, own.after grown⟩) (Scan.read_eight _ _ _) cap line few small
    (h.holds.conditions.2.2.2.moved (n := v.st.conditions.length) (fun i lt => ?_) le_rfl)
  exact (keep (i := 7) rfl (by decide) _ ((hits_span own.read.1).2 i (by omega))).trans
    (copied i lt)

end BtcLean.Impl.ISA.Loop
