import BtcLean.Impl.ISA.LoopBody
import BtcLean.Impl.ISA.LoopLeafCheck
import BtcLean.Impl.ISA.SigOpsBudget

/-!
  # A tapscript signature check inside an opcode function of btcd

  A signature opcode of a tapscript has three parts: it takes its operands off
  the main stack, it runs one signature check, and it pushes one item. The proof
  of the signature check has its own form of a stack frame. This module connects
  the three parts. The layout is the same on both architectures.

  Checked claims:
  * After the first part the signature check finds its frame and the budget.
  * After the signature check the frame, the main stack and the budget are ready
    for the push.
  * After the push the memory holds the new state of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot (Budget charged tallied remaining)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)

variable {j : Job} {v : Visit} {m m1 m2 heap : Memory} {C : GoAssert} {items : List Item}
  {size d D args cost more c : Nat} {rs : List (Word × Nat)} {l q : List (Nat × Word)}
  {sig bytes : List UInt8} {fields : Fields} {weight : Int} {err : Word}

/-- The known words of a frame as fields of eight bytes. -/
def eights (l : List (Nat × Word)) : Fields := l.map fun r => (r.1, 8, r.2)

/-- The change since the entry in terms of the stack pointer of the caller. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.since
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: rs) cost m heap := by
  have s := b.spent
  have eq : v.a.sp - word size + word size = v.a.sp := BitVec.sub_add_cancel _ _
  rwa [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, eq] at s

/-- The parts of the main stack are cells that a signature opcode changes. -/
theorem home_weighed {r : Word × Nat} (mem : r ∈ home (ground j v m)) :
    r ∈ weighedCells j.pl := by
  simp only [home, ground, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp [weighedCells]

/-- The first part changes none of the bytes that the signature check reads. -/
theorem Given.rest_same (g : Given j v m)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1) :
    ∀ x, Rest j v m x → m1 x = m x := fun x mem => by
  refine b.since.kept x mem.1 fun r one => ?_
  rcases List.mem_cons.mp one with rfl | one
  · exact g.frame.held.off_high mem.2.1 (by change 8 + 40 ≤ v.a.top; have := g.area.2; omega)
  exact mem.2.2 r (home_weighed (b.only r one))

/-- The frame of the signature check. -/
theorem Given.rest_locals (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1)
    (deep : size + D ≤ v.a.depth) (even : size % 8 = 0) (cached : C.Cached j.p j.H m1)
    (inner : ∀ r ∈ l, r.1 + 8 ≤ size + 48) (sub : ∀ q ∈ fields, q ∈ eights l) :
    GoLocals C j.p j.H ⟨v.a.sp - word size, D, size + 48⟩ v.g (Rest j v m) m1 m1
      [(0, size), (size + 8, 40)] fields 0 m1 := by
  have top := g.area.2
  have outer : GoFrame j.p j.H v.a v.g (Rest j v m) m m1 :=
    b.since.frame (g.rest_frame version) fun x mem r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact g.frame.held.off_high mem.2.1 (by change 8 + 40 ≤ v.a.top; omega)
      exact mem.2.2 r (home_weighed (b.only r one))
  exact {
    frame := outer.rebase.callee deep (by omega) even
    effect := .refl
    holds := fun q mem => by
      obtain ⟨r, own, rfl⟩ := List.mem_map.mp (sub q mem)
      exact b.words r own
    inside := fun q mem => by
      obtain ⟨r, own, rfl⟩ := List.mem_map.mp (sub q mem)
      exact inner r own
    cached := cached }

/-- The cell of the budget. -/
theorem Given.budget_cell (g : Given j v m) (version : j.ctx.sigVersion = .tapscript) :
    GoOwned j.p j.H v.a v.I (j.pl.tap + 60) 4 m :=
  g.holds.owned (j.pl.tap + 60, 4) (weighed_cell version (by simp [weighedCells]))

/-- The parts of the main stack do not meet the budget. -/
theorem Given.budget_clear (g : Given j v m) (version : j.ctx.sigVersion = .tapscript) :
    Clear (slots v.a.sp :: home (ground j v m)) (j.pl.tap + 60) 4 := by
  have at9 : (cells j.pl v.conds v.room j.ctx.sigVersion)[9]? = some (j.pl.tap + 60, 4) := by
    rw [version]
    rfl
  intro r one
  simp only [home, ground, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact (g.budget_cell version).frame g.frame (by
      change 8 + 40 ≤ v.a.top
      have := g.area.2
      omega)
  · exact (g.cells_apart (i := 1) (k := 9) rfl at9 (by decide)).reads
  exact (g.cells_apart (i := 5) (k := 9) rfl at9 (by decide)).reads

/-- The signature check finds the budget of the rule. -/
theorem Given.rest_budget (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1)
    (deep : size + D ≤ v.a.depth) :
    Budget j.p j.H ⟨v.a.sp - word size, D, size + 48⟩ (Rest j v m) m1 j.pl.tap
        (BitVec.ofInt 32 v.st.validationWeight) ∧
      (BitVec.ofInt 32 v.st.validationWeight).toInt = v.st.validationWeight := by
  have own := g.budget_cell version
  have low := (own.callee g.frame (k := size) (d := D) (top := size + 48) deep
    (by have := g.area.2; omega)).after b.since.grown
  have tap := g.holds.tap
  rw [version] at tap
  obtain ⟨-, -, left, range, -, -⟩ := tap
  have number : (BitVec.ofInt 32 v.st.validationWeight).toInt = v.st.validationWeight := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨{
    read := low.read
    write := low.write
    off := low.off
    safe := low.safe
    apart := ⟨own.read.1, fun i lt mem => ?_⟩
    value := (b.since.read own.safe fun r one => ?_).trans left
    sign := by rw [number]; exact range.1 }, number⟩
  · have := mem.2.2 (j.pl.tap + 60, 4) (by simp [weighedCells])
    dsimp only at this
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
    omega
  refine g.budget_clear version r ?_
  rcases List.mem_cons.mp one with rfl | one
  · exact .head _
  exact .tail _ (b.only r one)

/-- What the signature check leaves for the push: the frame with its known
words, the other items, the budget, and a bound on the changes since the
entry. -/
structure Settled (j : Job) (v : Visit) (m : Memory) (size d : Nat) (l : List (Nat × Word))
    (items : List Item) (cost : Nat) (weight : Int) (heap : Memory) : Prop where
  /-- The frame, counted from this point. -/
  body : Body (ground j v m) (v.a.sp - word size) d size 40 (home (ground j v m)) heap 0 l heap
  /-- The other items. -/
  items : Items (ground j v m) items heap
  /-- The changes since the entry. -/
  spent : GoSpent j.H v.a.sp (slots v.a.sp :: weighedCells j.pl) cost m heap
  /-- The budget. -/
  left : readLE heap (j.pl.tap + 60) 4 = (BitVec.ofInt 32 weight).zeroExtend 64
  /-- It fits its word. -/
  range : 0 ≤ weight ∧ weight < 2 ^ 31

/-- The charge and the signature check change the frame, the argument slots and
the budget. -/
private theorem Given.check_own (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1)
    (deep : size + D ≤ v.a.depth)
    (k : GoLocals C j.p j.H ⟨v.a.sp - word size, D, size + 48⟩ v.g (Rest j v m) m1
      (charged m1 j.pl.tap (BitVec.ofInt 32 v.st.validationWeight) sig)
      [(0, size), (size + 8, 40)] fields more m2) :
    GoSpent j.H (v.a.sp - word size) [(v.a.sp - word size + word 0, size),
      (v.a.sp - word size + word (size + 8), 40), (j.pl.tap + 60, 4)] more m1 m2 := by
  obtain ⟨start, -⟩ := g.rest_budget version b deep
  -- The charge changes only the budget.
  have charge : (∀ x, j.H.records x → charged m1 j.pl.tap (BitVec.ofInt 32 v.st.validationWeight)
      sig x = m1 x) ∧ ∀ x, Outside [(j.pl.tap + 60, 4)] x →
        charged m1 j.pl.tap (BitVec.ofInt 32 v.st.validationWeight) sig x = m1 x := by
    unfold charged
    split
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨start.spare m1 _, fun x off => ?_⟩
    exact ite_eq_right (Nat.not_lt.mpr (off _ (List.mem_singleton_self _)))
  refine ⟨by simpa using (GoHeap.Grown.plain charge.1).trans k.effect.grown,
    fun x safe off => ?_⟩
  refine (k.effect.kept x (safe.grown (.plain charge.1)) fun r one => off r ?_).trans
    (charge.2 x fun r one => off r ?_)
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
    tauto
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one ⊢
  exact .inr (.inr one)

/-- The change from the entry of the opcode to the end of the signature check. -/
theorem Given.check_spent (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1)
    (deep : size + D ≤ v.a.depth)
    (k : GoLocals C j.p j.H ⟨v.a.sp - word size, D, size + 48⟩ v.g (Rest j v m) m1
      (charged m1 j.pl.tap (BitVec.ofInt 32 v.st.validationWeight) sig)
      [(0, size), (size + 8, 40)] fields more m2) :
    GoSpent j.H v.a.sp (slots v.a.sp :: weighedCells j.pl) (cost + more) m m2 := by
  have own := g.check_own version b deep k
  have up := rise (qs := [(v.a.sp - word size + word (size + 8), 40), (j.pl.tap + 60, 4)])
    b.stage.frame (k := 0) (Nat.zero_le _)
    (by rw [show v.a.sp - word size - word 0 = _ from BitVec.sub_zero _]; exact own)
    fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one ⊢
      rcases one with rfl | rfl | rfl
      · exact .inl ⟨0, size, rfl, by omega⟩
      · exact .inr (.inl rfl)
      exact .inr (.inr rfl)
  have eq : v.a.sp - word size + word size = v.a.sp := BitVec.sub_add_cancel _ _
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, eq] at up
  refine (b.since.wider (fun r one => ?_) le_rfl).trans (up.wider (fun r one => ?_) le_rfl)
  · rcases List.mem_cons.mp one with rfl | one
    · exact .head _
    exact .tail _ (home_weighed (b.only r one))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact .head _
  exact .tail _ (.tail _ (.tail _ (.head _)))

/-- After the charge and the signature check the opcode can push. -/
theorem Given.settled (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1)
    (stack : Items (ground j v m) items m1) (low : size + d ≤ v.a.depth)
    (deep : size + D ≤ v.a.depth)
    (k : GoLocals C j.p j.H ⟨v.a.sp - word size, D, size + 48⟩ v.g (Rest j v m) m1
      (charged m1 j.pl.tap (BitVec.ofInt 32 v.st.validationWeight) sig)
      [(0, size), (size + 8, 40)] fields more m2)
    (budget : Budget j.p j.H ⟨v.a.sp - word size, D, size + 48⟩ (Rest j v m) m2 j.pl.tap
      (remaining (BitVec.ofInt 32 v.st.validationWeight) sig))
    (known : ∀ r ∈ q, (r.1, 8, r.2) ∈ fields)
    (left : weight = if sig = [] then v.st.validationWeight else v.st.validationWeight - 50)
    (enough : 0 ≤ weight) :
    Settled j v m size d q items (cost + more) weight m2 := by
  obtain ⟨start, number⟩ := g.rest_budget version b deep
  have fr := b.stage.frame
  have cell := ((g.budget_cell version).callee g.frame (k := size) (d := d) (top := size + 48)
    low (by have := g.area.2; omega)).after b.since.grown
  have own := g.check_own version b deep k
  -- The three ranges meet neither an input nor the main stack.
  have clear {o : Word} {n : Nat} (mine : GoOwned j.p j.H ⟨v.a.sp - word size, d, size + 48⟩ v.I o n
      m1) (apart : Apart (j.pl.tap + 60, 4) (o, n)) : Clear [(v.a.sp - word size + word 0, size),
      (v.a.sp - word size + word (size + 8), 40), (j.pl.tap + 60, 4)] o n := by
    intro r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact mine.frame fr (off := 0) (l := size) (by dsimp only; omega)
    · exact mine.frame fr (off := size + 8) (l := 40) (by dsimp only; omega)
    exact apart.reads
  have at9 : (cells j.pl v.conds v.room j.ctx.sigVersion)[9]? = some (j.pl.tap + 60, 4) := by
    rw [version]
    rfl
  have depth := clear b.stage.depth (g.cells_apart (i := 9) (k := 1) at9 rfl (by decide))
  have rows := clear b.stage.rows (g.cells_apart (i := 9) (k := 5) at9 rfl (by decide))
  have stage : Stage (ground j v m) ⟨v.a.sp - word size, d, size + 48⟩ m2 := { b.stage with
    frame := own.frame fr fun x mem r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · exact fr.held.off_high (fr.off x mem) (by dsimp only; omega)
      · exact fr.held.off_high (fr.off x mem) (by dsimp only; omega)
      exact cell.apart x mem
    depth := b.stage.depth.after own.grown
    rows := b.stage.rows.after own.grown }
  have same : (remaining (BitVec.ofInt 32 v.st.validationWeight) sig).toInt = weight := by
    rw [start.remaining_toInt, number, left]
  have small : weight < 2 ^ 31 := by
    have := (remaining (BitVec.ofInt 32 v.st.validationWeight) sig).toInt_lt
    omega
  refine {
    body := ⟨stage, fun r mem => k.holds _ (known r mem), .refl, fun _ h => h⟩
    items := stacked_kept stack (fun x mem => ⟨mem, ?_⟩) (own.read b.stage.depth.safe depth)
      (fun x hit => ?_) b.stage.rows.read.1
    spent := g.check_spent version b deep k
    left := budget.value.trans (congrArg _ (BitVec.eq_of_toInt_eq (same.trans ?_)))
    range := ⟨enough, small⟩ }
  · exact (stage.frame.same x mem).trans (fr.same x mem).symm
  · obtain ⟨o, lt, rfl⟩ := hit.offset
    exact own.kept _ (b.stage.rows.safe.2 o lt) fun r one => rows r one o lt
  rw [BitVec.toInt_ofInt]
  exact (Int.bmod_eq_of_le (by omega) (by omega)).symm

/-- After the push the memory holds the new state of the rule. -/
theorem Settled.pushed (h : Settled j v m size d l items cost weight m2) (g : Given j v m)
    (version : j.ctx.sigVersion = .tapscript)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 (home (ground j v m)) m2 c q heap)
    (push : Pushed (ground j v m) items bytes m2 heap)
    (fee : cost + c + j.hoard weight v.room ≤ j.fee + j.hoard v.st.validationWeight v.room)
    (nil : err = 0) :
    After j v m (.ok { v.st with
      stack := bytes :: items.map Item.bytes, validationWeight := weight }) err heap := by
  obtain ⟨J, x, fresh, rfl, stack⟩ := push
  have eq : v.a.sp - word size + word size = v.a.sp := BitVec.sub_add_cancel _ _
  have since := b.spent
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, eq] at since
  refine g.weighed version (h.spent.trans (since.wider (fun r one => ?_) le_rfl)) fee nil
    (J := J) (items := x :: items) (fun y new => ⟨(fresh y new).1, fun old => (fresh y new).2
      (h.spent.grown.live y old)⟩) stack ?_ h.range
  · rcases List.mem_cons.mp one with rfl | one
    · exact .head _
    exact .tail _ (home_weighed one)
  exact (since.read (((g.budget_cell version).after h.spent.grown).safe)
    (g.budget_clear version)).trans h.left

/-- An error meets the contract of the loop. -/
theorem weighed_refused {e : ScriptError} (version : j.ctx.sigVersion = .tapscript)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp :: weighedCells j.pl) cost m heap)
    (fee : cost ≤ j.fee + j.hoard v.st.validationWeight v.room) (bad : err ≠ 0) :
    After j v m (.error e) err heap :=
  ⟨cost, weighed_spent version spent le_rfl, bad, fee⟩

end BtcLean.Impl.ISA.Loop
