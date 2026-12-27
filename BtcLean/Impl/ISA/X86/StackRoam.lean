import BtcLean.Impl.ISA.X86.StackGrow

/-!
  # btcd's stack methods with a table that can move on x86-64

  Only the first opcode of a witness script can start with more than 1,000
  items. If it pushes to a full table, the table moves, and Step returns an
  error after the opcode. So the caller only needs the number of the items and
  a bound on the changes.

  Checked claims:
  * After the stores of the address and the capacity a method goes on with the
    new table.
  * A proof about the frame of a method gives the contract for its caller.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds Rows ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g stk main new ret : Word} {depth d slots cap cost n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {xs : List Item} {u : State} {post : State → Prop}

/-- A method whose table may have moved. At the entry the table was at `old` with `rows` rows. The
ranges `qs` are new memory or parts of the old stack. -/
structure Roaming (p : Permissions) (H : GoHeap) (L : Layout) (qs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (stk old : Word)
    (rows : Nat) (main : Word) (slots : Nat) (l : Fields) (cost : Nat) (xs : List Item)
    (m : Memory) : Prop where
  /-- The frame and the stack. -/
  stage : StackStage p H L (qs ++ wides stk old rows) sp g depth I start first stk main slots l
    cost xs m
  /-- The caller sees no change of the ranges besides the old stack. -/
  free : ∀ q ∈ qs, (∃ r ∈ wides stk old rows, Inside q r) ∨
    ∀ i, i < q.2 → ¬H.live first (q.1 + word i)

/-- After the stores of the address and the capacity a method goes on with the new table. -/
theorem Regrown.roams {old : Word} {rows : Nat}
    (h : Regrown p H L (qs ++ wides stk old rows) sp g depth I start first stk main slots new cap l
      cost xs m)
    (free : ∀ q ∈ qs, (∃ r ∈ wides stk old rows, Inside q r) ∨
      ∀ i, i < q.2 → ¬H.live first (q.1 + word i))
    (header : GoOwned p H ⟨sp, depth, L.top⟩ I stk 24 first) (small : slots < 2 ^ 30)
    (b : Stage p H L (qs ++ wides stk old rows) sp g depth I start first l' n heap)
    (e : GoEffect p writerAssert H sp [(stk, 24)] 0 m heap)
    (words : readLE heap stk 8 = new ∧ readLE heap (stk + 16) 8 = word cap ∧
      readLE heap (stk + 8) 8 = readLE m (stk + 8) 8) :
    Roaming p H L (ranges stk new cap ++ qs) sp g depth I start first stk old rows new cap l' n xs
      heap := by
  have used : Span (H.live first) stk 24 := header.safe.mono fun _ s => s.live
  refine ⟨?_, fun q mem => ?_⟩
  · rw [List.append_assoc]
    exact h.renewed (header.after h.stage.stage.effect.grown) used small b e words
  rcases List.mem_append.mp mem with mem | mem
  · simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl ⟨(stk, 24), .head _, 8, rfl, by dsimp only; decide⟩
    · exact .inr h.free
  · exact free q mem

/-- The memory after a method on a stack with more items than the limit: the stack still has more
items, and its table may have moved. -/
def Overfull (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots n bulk : Nat)
    (m heap : Memory) : Prop :=
  (∃ k, 1000 < k ∧ k < 2 ^ 31 ∧ readLE heap (stk + 8) 8 = word k) ∧
    GoEffect p writerAssert H sp (wides stk main slots ++ [(sp + 8, n)]) bulk m heap

/-- What a method with a result leaves behind in this case. It returns nil. -/
def Crowded (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots n bulk : Nat) (m : Memory)
    (t : State) : Prop :=
  t.regs 0 = 0 ∧ Overfull p H sp stk main slots n bulk m t.mem

/-- A proof about the frame of a method gives the contract. The registers at the return have the
property `Q`. -/
theorem overfull_run (Q : State → Prop) {base : Word} {code : Array (BitVec 8)} {bulk : Nat}
    {s : State} (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0)
    (owned : Owned p H ⟨s.regs 4, depth, 8 + L.args⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs)
    (header : GoOwned p H ⟨s.regs 4, depth, 8 + L.args⟩ I stk 24 s.mem)
    (run : ∀ sp, Runs base (sp + word L.frame) (s.regs 14) s →
      GoOwned p H ⟨sp, d, L.top⟩ I stk 24 s.mem →
      Roaming p H L [] sp (s.regs 14) d I start s.mem stk main slots main slots
        [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 xs s.mem →
      Served p lib (fun t => Runs (readLE s.mem (s.regs 4) 8) (sp + word (L.frame + 8)) (s.regs 14)
        t ∧ Q t ∧ ∃ qs main' slots' l cost ys, cost ≤ bulk ∧ 1000 < ys.length ∧
          Roaming p H L qs sp (s.regs 14) d I start s.mem stk main slots main' slots' l cost ys
            t.mem) s) :
    Served p lib (fun t => Back s t ∧ Q t ∧
      Overfull p H (s.regs 4) stk main slots L.args bulk s.mem t.mem) s := by
  obtain ⟨sp, rfl, at_, b, close⟩ := Stage.place (rs := wides stk main slots) e deep even
  have fits : L.top ≤ L.frame + (8 + L.args) := by unfold Layout.top; omega
  refine (run _ at_ (header.callee e.frame deep fits) ⟨⟨b, owned.callee e.frame deep fits, holds,
    fun _ mem => List.mem_append_right _ (.tail _ mem)⟩, nofun⟩).mono
    fun t ⟨back, q, qs, main', slots', l, cost, ys, le, many, r⟩ => ?_
  have ⟨back, e⟩ := close (r.stage.stage.shed r.free) back
  exact ⟨back, q, ⟨_, many, lt_of_le_of_lt r.stage.holds.room r.stage.owned.small,
    r.stage.holds.count⟩, e.weaken le⟩

/-- The same for a method that returns nil. -/
theorem crowded_run {base : Word} {code : Array (BitVec 8)} {bulk : Nat} {s : State}
    (e : GoEnter p H depth (8 + L.args) base code I start s) (deep : L.frame + d ≤ depth)
    (even : L.frame % 8 = 0)
    (owned : Owned p H ⟨s.regs 4, depth, 8 + L.args⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs)
    (header : GoOwned p H ⟨s.regs 4, depth, 8 + L.args⟩ I stk 24 s.mem)
    (run : ∀ sp, Runs base (sp + word L.frame) (s.regs 14) s →
      GoOwned p H ⟨sp, d, L.top⟩ I stk 24 s.mem →
      Roaming p H L [] sp (s.regs 14) d I start s.mem stk main slots main slots
        [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 xs s.mem →
      Served p lib (fun t => Runs (readLE s.mem (s.regs 4) 8) (sp + word (L.frame + 8)) (s.regs 14)
        t ∧ t.regs 0 = 0 ∧ ∃ qs main' slots' l cost ys, cost ≤ bulk ∧ 1000 < ys.length ∧
          Roaming p H L qs sp (s.regs 14) d I start s.mem stk main slots main' slots' l cost ys
            t.mem) s) :
    Served p lib (fun t => Back s t ∧
      Crowded p H (s.regs 4) stk main slots L.args bulk s.mem t) s :=
  overfull_run (fun t => t.regs 0 = 0) e deep even owned holds header run

end BtcLean.Impl.ISA.X86
