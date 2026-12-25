import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.RV64.LoopOpcode
import BtcLean.Impl.ISA.RV64.NumberCode

/-!
  # The numeric opcodes on RV64 from entry to return

  A numeric opcode pops its numbers one after the other. The proof follows the
  pops by induction, so it is the same for one, two and three numbers and for
  every function of them.

  Checked claims:
  * If the code between the calls is right, then the function returns nil and
    the stack of the Script rule, or an error exactly when the rule fails.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job Visit)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop (StackRuns opcodeArgs)
open BtcLean.Impl.ISA.Segwit (covers)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script BtcLean.Script.Interpreter

variable {G : Ground} {lib : Library} {out : State → Prop} {first' m heap : Memory}
  {base f link : Word} {img : Array (BitVec 8)} {n first d cost : Nat} {value : List Int → Int}
  {exits : List Nat} {got : List Int} {l : List (Nat × Word)} {items : List Item}

/-- The known words of the frame after some pops: the return link, the stack
and the numbers. -/
structure Kept (G : Ground) (n : Nat) (link : Word) (got : List Int) (l : List (Nat × Word)) :
    Prop where
  /-- The return link. -/
  link : l.lookup 0 = some link
  /-- The stack. -/
  self : l.lookup (16 + 8 * n) = some (G.vm + 288)
  /-- The numbers. -/
  numbers : ∀ i < got.length, l.lookup (numberSlot n i) = some (BitVec.ofInt 64 got[i]!)
  /-- There is nothing below the last number. -/
  free : ∀ r ∈ l, r.1 + 8 ≤ 24 + 8 * n ∧ (r.1 = 0 ∨ numberSlot n got.length + 8 ≤ r.1)

/-- One more number in the frame. -/
theorem Kept.next {v : Int} (h : Kept G n link got l) (more : got.length + 1 < n) :
    Kept G n link (got ++ [v]) ((numberSlot n got.length, BitVec.ofInt 64 v) :: l) := by
  have skip {o : Nat} (ne : o ≠ numberSlot n got.length) :
      ((numberSlot n got.length, BitVec.ofInt 64 v) :: l).lookup o = l.lookup o := by
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  refine ⟨(skip ?_).trans h.link, (skip ?_).trans h.self, fun i lt => ?_, fun r mem => ?_⟩
  · unfold numberSlot; omega
  · unfold numberSlot; omega
  · rw [List.length_append, List.length_singleton] at lt
    by_cases old : i < got.length
    · rw [skip (by unfold numberSlot; omega), h.numbers i old]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left old]
    obtain rfl : i = got.length := by omega
    simp
  rw [List.length_append, List.length_singleton]
  rcases List.mem_cons.mp mem with rfl | mem
  · dsimp only [numberSlot]
    omega
  have := h.free r mem
  unfold numberSlot at this ⊢
  omega

/-- The frame during the pops. A callee uses at most two argument slots. -/
theorem Kept.avoid {w : Nat} (h : Kept G n link got l) (more : got.length < n) (le : w ≤ 16) :
    Avoids l 8 w (24 + 8 * n + 48) = true := by
  rw [Avoids, List.all_eq_true]
  intro r mem
  have := h.free r mem
  unfold numberSlot at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  omega

/-- What a numeric opcode needs besides its own code. -/
structure NumberNeeds (G : Ground) (lib : Library) : Prop where
  /-- The pops. -/
  pop : PopCode G lib
  /-- The push. -/
  push : PushCode G lib

/-- The rest of a numeric opcode from the call of a pop, when `rem` more pops
follow this one. -/
theorem pops_run (code : NumberCode G.p base img n first value exits)
    (text : Linked G.p G.I G.start (base, img)) (needs : NumberNeeds G lib) (few : n ≤ 3)
    (deep : 184 ≤ d) (even : link &&& ~~~1 = link) (rem : Nat) {got : List Int}
    {l : List (Nat × Word)} {items : List Item} {cost : Nat} {s : State}
    (count : got.length + rem + 1 = n)
    (entry : s.pc = btcdRV64StackPopIntBase ∧ s.regs 1 = base + word (first + 12 * got.length) ∧
      s.regs 2 = f ∧ s.regs 27 = G.g ∧ s.regs 10 = G.vm + 288)
    (b : Body G f d (24 + 8 * n) 0 (home G) m cost l s.mem) (kept : Kept G n link got l)
    (st : Items G items s.mem) (bound : got.length + items.length ≤ 1000)
    (small : ∀ i ∈ got, i.natAbs < 2 ^ 31)
    (room : (rem + 1) * G.H.charge 24 + G.H.charge 9 ≤ G.H.room s.mem)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word (24 + 8 * n) → t.regs 27 = G.g →
      GoSpent G.H (f + word (24 + 8 * n)) ((f + word (24 + 8 * n + 8), 0) :: home G)
        (cost + ((rem + 1) * G.H.charge 24 + G.H.charge 9)) m t.mem →
      Answer G m (numbers value (rem + 1) got (items.map Item.bytes)) (t.regs 10) t.mem →
      Served G.p lib out t) : Served G.p lib out s := by
  obtain ⟨_, r, m0⟩ := s
  obtain ⟨pc, back, sp, g, self⟩ := entry
  dsimp only at pc back sp g self b st room
  subst pc
  have split : (rem + 1) * G.H.charge 24 = rem * G.H.charge 24 + G.H.charge 24 := Nat.succ_mul ..
  rw [split] at room k
  have at_ : got.length < n := by omega
  refine popInt needs.pop ⟨rfl, by dsimp only; rw [back]; exact code.even.1 _ at_, g, by
      dsimp only
      rw [sp]
      exact b.stage.enter le_rfl (by dsimp only; omega)⟩ deep st (by omega) self
    (by dsimp only; omega) fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1⟩ spent popped => ?_
  dsimp only at pc1 sp1 g1 spent popped
  rw [back] at pc1
  subst pc1
  rw [sp] at spent sp1
  rw [g] at g1
  have b1 := b.step (o := 8) (n := 8) (spent.wider (by simp [home]) le_rfl)
    (kept.avoid at_ (by decide)) (by omega) (by omega)
  have fr1 := b1.stage.frame
  have image := text.now fr1
  obtain ⟨read, write, align⟩ := b1.low
  have read' : Span G.p.readable f (24 + 8 * n) := by
    simpa using read.field 0 (24 + 8 * n) (by omega)
  have write' : Span G.p.writable f (24 + 8 * n) := by
    simpa using write.field 0 (24 + 8 * n) (by omega)
  have back1 : readLE m1 f 8 = link := by
    have := b1.words.get kept.link
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using fr1.load (off := 0) (by dsimp only; omega) rfl
  have fail (bad : r1 11 ≠ 0)
      (none : ∀ s, numbers value (rem + 1) got (items.map Item.bytes) ≠ .ok s) :
      Served G.p lib out ⟨base + word (first + 12 * got.length), r1, m1⟩ := by
    refine .block (code.fail at_ image sp1 bad back1 even load) fun t ⟨pc, sp, g, err, mem⟩ =>
      k t pc sp (g.trans g1) ?_ ?_
    · rw [mem]
      exact b1.spent.wider (fun _ h => h) (by omega)
    cases eq : numbers value (rem + 1) got (items.map Item.bytes) with
    | ok s => exact absurd eq (none s)
    | error e =>
      rw [err]
      exact bad
  cases items with
  | nil => exact fail popped fun s => by simp [numbers]
  | cons x rest =>
  unfold Popped at popped
  dsimp only at popped
  cases eq : readNumber x.bytes with
  | error e =>
    rw [eq] at popped
    exact fail popped fun s => by simp [numbers, eq]
  | ok v =>
  rw [eq] at popped
  dsimp only at popped
  obtain ⟨top, fine, st1⟩ := popped
  have rule : numbers value (rem + 1) got ((x :: rest).map Item.bytes) =
      numbers value rem (got ++ [v]) (rest.map Item.bytes) := by
    simp [numbers, eq]
  rw [rule] at k
  have small1 : ∀ i ∈ got ++ [v], i.natAbs < 2 ^ 31 := by
    intro i mem
    rcases List.mem_append.mp mem with mem | mem
    · exact small i mem
    · rw [List.mem_singleton.mp mem]
      exact read_small eq
  rw [List.length_cons] at bound
  have self1 := b1.words.get kept.self
  have spare := b1.spent.grown.room
  have before := b.spent.grown.room
  have step := spent.grown.room
  cases rem with
  | succ rem =>
    refine .block (code.more (by omega) image sp1 fine self1 read' write' align)
      fun ⟨_, r2, m2⟩ ⟨pc2, back2, sp2, g2, self2, mem2⟩ => ?_
    dsimp only at pc2 back2 sp2 g2 self2 mem2
    rw [top] at mem2
    have cover : covers [(0, 24 + 8 * n), (24 + 8 * n + 8, 0)]
        [(numberSlot n got.length, 8, BitVec.ofInt 64 v)] = true := by
      simp only [Segwit.covers, List.all_cons, List.all_nil, List.any_cons, Bool.and_true,
        Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, numberSlot]
      omega
    have b2 := b1.keep (o := numberSlot n got.length) (w := BitVec.ofInt 64 v) (by decide)
      (by unfold numberSlot; omega) (by omega) fun r mem => by
        have := kept.free r mem
        unfold numberSlot at this ⊢
        omega
    have st2 := b1.puts_items (by decide) cover st1
    rw [← mem2] at b2 st2
    have room2 : (rem + 1) * G.H.charge 24 + G.H.charge 9 ≤ G.H.room m2 := by
      have := (b1.puts_inside (by decide) cover).1.grown.room
      rw [← mem2] at this
      omega
    refine pops_run code text needs few deep even rem (got := got ++ [v])
      (by rw [List.length_append, List.length_singleton]; omega)
      ⟨pc2, by rw [List.length_append, List.length_singleton]; exact back2, sp2, g2.trans g1,
        self2⟩ b2 (kept.next (by omega)) st2
      (by rw [List.length_append, List.length_singleton]; omega) small1 room2
      fun t pc sp g spent answer => k t pc sp g (spent.wider (fun _ h => h) (by omega)) answer
  | zero =>
    refine .block (code.push (by omega) image sp1 fine self1 read' align rfl small1
      (fun i lt => b1.words.get (kept.numbers i lt)) top)
      fun ⟨_, r2, m2⟩ ⟨pc2, ⟨e, exit, back2⟩, sp2, g2, self2, arg2, mem2⟩ => ?_
    dsimp only at pc2 back2 sp2 g2 self2 arg2 mem2
    subst pc2 mem2
    have total : (got ++ [v]).length = n := by
      rw [List.length_append, List.length_singleton]
      omega
    refine pushInt needs.push (d := d) ⟨rfl, by dsimp only; rw [back2]; exact code.even.2 e exit,
      g2.trans g1, by
        dsimp only
        rw [sp2]
        exact b1.stage.enter le_rfl (by dsimp only; omega)⟩ (by omega) st1 (by omega) self2 arg2
      (code.small _ total small1) (by dsimp only; omega)
      fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent3 pushed => ?_
    dsimp only at pc3 sp3 g3 spent3 pushed
    rw [back2] at pc3
    subst pc3
    rw [sp2] at spent3 sp3
    have b3 := b1.step (o := 8) (n := 16) spent3 (kept.avoid at_ le_rfl) (by omega) (by omega)
    have fr3 := b3.stage.frame
    have back3 : readLE m3 f 8 = link := by
      have := b3.words.get kept.link
      rwa [show f + word 0 = f from BitVec.add_zero _] at this
    refine .block (code.done exit (text.now fr3) sp3 back3 even load)
      fun t ⟨pc, sp, g, err, mem⟩ => k t pc sp (g.trans (g3.trans (g2.trans g1))) ?_ ?_
    · rw [mem]
      exact b3.spent.wider (fun _ h => h) (by omega)
    rw [err, mem]
    exact (pushed.before b1.spent.grown).answer
termination_by rem

/-- A numeric opcode does what its rule on the main stack says. -/
theorem numbers_run {j : Job} {op : UInt8} {rule : List (List UInt8) →
      Except ScriptError (List (List UInt8))}
    (code : TextAccess j.p base img.size → NumberCode j.p base img n first value exits)
    (known : ∀ v m, Given j v m →
      Linked j.p v.I m (base, img) ∧ NumberNeeds (ground j v m) lib)
    (some : 1 ≤ n) (few : n ≤ 3) (same : ∀ stack, Same (numbers value n [] stack) (rule stack))
    (fee : n * j.H.charge 24 + j.H.charge 9 ≤ j.fee) (deep : 232 ≤ j.need) :
    StackRuns j lib base opcodeArgs op fun _ => rule := by
  intro v ⟨_, r, m⟩ _ ⟨pc, even, stack, thread, args, given⟩
  obtain ⟨-, -, -, -, engine⟩ := args
  dsimp only at pc even stack thread engine given
  subst pc
  obtain ⟨text, needs⟩ := known v m given
  have ready := code text.1
  obtain ⟨items, eq, st, bound⟩ := given.items
  have e := given.stage
  have area := given.area
  have enough := given.enough
  obtain ⟨f, base'⟩ : ∃ f, v.a.sp = f + word (24 + 8 * n) :=
    ⟨v.a.sp - word (24 + 8 * n), (BitVec.sub_add_cancel _ _).symm⟩
  replace e : Stage (ground j v m) ⟨f + word (24 + 8 * n), v.a.depth, 48⟩ m := by
    rw [← base', ← area.2]
    exact e
  obtain ⟨read, write, align⟩ := e.under (by omega) (by omega)
  obtain ⟨guard, limit⟩ := e.guard (by dsimp only; omega)
  have read' : Span j.p.readable f (24 + 8 * n) := by
    have := read.field 0 (24 + 8 * n) (by omega)
    rwa [BitVec.add_zero] at this
  have write' : Span j.p.writable f (24 + 8 * n) := by
    have := write.field 0 (24 + 8 * n) (by omega)
    rwa [BitVec.add_zero] at this
  have nil : DataAccess j.p.readable j.pl.vm 1 := by
    have := e.read.field 0 1 (by decide)
    exact ⟨Nat.mod_one _, by rwa [BitVec.add_zero] at this⟩
  refine .block (ready.start text.2.2 (stack.trans base') engine nil
    (by rw [thread]; exact guard) (by rw [thread]; exact limit) read' write' align)
    fun ⟨_, r0, m0⟩ ⟨pc0, back0, sp0, g0, self0, mem0⟩ => ?_
  dsimp only at pc0 back0 sp0 g0 self0 mem0
  have cover : covers [(0, 24 + 8 * n), (24 + 8 * n + 8, 0)] [(0, 8, r 1), (0, 8, r 1),
      (16 + 8 * n, 8, j.pl.vm + 288)] = true := by
    simp only [covers, List.all_cons, List.all_nil, List.any_cons, Bool.and_true,
      Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
    omega
  have b0 : Body (ground j v m) f 184 (24 + 8 * n) 0 (home (ground j v m)) m 0
      [(0, r 1), (16 + 8 * n, j.pl.vm + 288)] m0 := by
    rw [mem0]
    refine Body.enter e (by decide) (by omega) (by omega) (fun _ h => h) cover ?_
    interval_cases n <;> rfl
  have st0 : Items (ground j v m) items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 0) e (by decide) (by omega) (by omega) cover st
  have split : (n - 1 + 1) * j.H.charge 24 = n * j.H.charge 24 := by
    rw [Nat.sub_add_cancel some]
  have kept : Kept (ground j v m) n (r 1) [] [(0, r 1), (16 + 8 * n, j.pl.vm + 288)] := by
    refine ⟨rfl, ?_, fun i lt => absurd lt (Nat.not_lt_zero _), fun r mem => ?_⟩
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (by omega)]
      simp [ground]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only [numberSlot, List.length_nil] <;> omega
  have count : ([] : List Int).length + (n - 1) + 1 = n := by
    rw [List.length_nil]
    omega
  refine pops_run (G := ground j v m) (n := n) (got := []) (m := m) ready
    (by exact text) needs few le_rfl even (n - 1) count
    ⟨pc0, back0, sp0, g0.trans thread, self0⟩ b0 kept st0 (by simpa using bound)
    (List.forall_mem_nil _) ?_ fun t pc sp g spent answer => .done ⟨⟨pc, ?_, ?_⟩, ?_⟩
  · have := b0.spent.grown.room
    change (n - 1 + 1) * j.H.charge 24 + j.H.charge 9 ≤ j.H.room m0
    rw [split]
    change j.H.room m ≤ j.H.room m0 + 0 at this
    omega
  · exact sp.trans (base'.symm.trans stack.symm)
  · exact g.trans thread.symm
  rw [Nat.sub_add_cancel some, ← eq] at answer
  refine (answer.same (same _)).after fee ?_
  replace spent : GoSpent j.H (f + word (24 + 8 * n))
      ((f + word (24 + 8 * n + 8), 0) :: home (ground j v m))
      (0 + ((n - 1 + 1) * j.H.charge 24 + j.H.charge 9)) m t.mem := spent
  rw [split, Nat.zero_add] at spent
  rw [base']
  refine ⟨spent.grown, fun x safe off => spent.kept x safe fun r mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Nat.zero_le _
  exact off r (.tail _ mem)

end BtcLean.Impl.ISA.RV64
