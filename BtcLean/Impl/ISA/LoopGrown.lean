import BtcLean.Impl.ISA.LoopChange
import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.LoopKept

/-!
  # The state of the loop after OP_IF and OP_NOTIF

  Both opcodes open a conditional. btcd appends a word to the array of the open
  conditionals. If the array is full, the runtime copies it to a new and longer
  one. This module does not depend on the architecture.

  Checked claims:
  * A new array is apart from all other cells of the loop and from the words
    that only the loop changes.
  * If the array has the new word at its end, the memory holds the new state of
    the Script rule. This is true for the old array and for a new one.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState SigVersion)

variable {p : Permissions} {H : GoHeap} {a b : StackArea} {conds array : Word}
  {I K : Word → Prop} {ctx : Context} {pl : Place} {room size : Nat} {st : ExecState}
  {m heap : Memory} {rest : List (List UInt8)} {c : Bool} {j : Job} {v : Visit} {cost : Nat}

/-- The array of the open conditionals is the cell with number 7. -/
theorem cells_set (pl : Place) (conds array : Word) (room size : Nat) (version : SigVersion) :
    cells pl array size version = (cells pl conds room version).set 7 (array, 8 * size) := by
  cases version <;> rfl

/-- The cells with a new array are apart. -/
theorem Holds.cells_moved (h : Holds p H a I ctx pl conds room st m)
    (free : ∀ i < 8 * size, ¬H.live m (array + word i)) :
    (cells pl array size ctx.sigVersion).Pairwise Apart := by
  have new {q : Word × Nat} (mem : q ∈ cells pl conds room ctx.sigVersion) :
      Apart (array, 8 * size) q := by
    intro x one two
    obtain ⟨o, lt, rfl⟩ := one.offset
    obtain ⟨k, lt', eq⟩ := two.offset
    have live := ((h.owned q mem).safe.2 k lt').live
    rw [show BitVec.ofNat 64 k = word k from rfl, eq] at live
    exact free o lt live
  rw [cells_set pl conds array room size, List.pairwise_iff_getElem]
  intro i k hi hk lt
  rw [List.length_set] at hi hk
  rw [List.getElem_set, List.getElem_set]
  split <;> split
  · omega
  · exact new (List.getElem_mem hk)
  · exact (new (List.getElem_mem hi)).symm
  · exact h.cell_apart hi hk (by omega)

/-- A new array is apart from the words that only the loop changes. -/
theorem Holds.still_moved (h : Holds p H a I ctx pl conds room st m)
    (free : ∀ i < 8 * size, ¬H.live m (array + word i)) :
    ∀ r ∈ stillWords pl.vm, ∀ q ∈ cells pl array size ctx.sigVersion, Apart r q := by
  intro r mem q one
  rw [cells_set pl conds array room size] at one
  rcases List.mem_or_eq_of_mem_set one with one | rfl
  · exact h.clear r mem q one
  · intro x hit two
    obtain ⟨o, lt, rfl⟩ := two.offset
    obtain ⟨k, lt', eq⟩ := hit.offset
    have live := ((h.still r mem).safe.2 k lt').live
    rw [show BitVec.ofNat 64 k = word k from rfl, eq] at live
    exact free o lt live

/-- The state after one more conditional, in the old array or in a new one. -/
theorem Holds.opened (h : Holds p H a I ctx pl conds room st m)
    (calm : Calm p H b I K pl.vm m heap)
    (keep : ∀ i q, (cells pl conds room ctx.sigVersion)[i]? = some q → i ∉ [1, 3, 5, 7] →
      ∀ x, Hits q x → heap x = m x)
    (owned : ∀ r ∈ cells pl array size ctx.sigVersion, GoOwned p H b K r.1 r.2 heap)
    (apart : (cells pl array size ctx.sigVersion).Pairwise Apart)
    (clear : ∀ r ∈ stillWords pl.vm, ∀ q ∈ cells pl array size ctx.sigVersion, Apart r q)
    (stack : ∃ items, rest = items.map Item.bytes ∧
      Stacked p K heap (pl.vm + 296) pl.main pl.rows items)
    (record : readLE heap (pl.vm + 352) 8 = array ∧
      readLE heap (pl.vm + 360) 8 = word (st.conditions.length + 1) ∧
        readLE heap (pl.vm + 368) 8 = word size)
    (line : array.toNat % 8 = 0) (few : st.conditions.length + 1 ≤ size) (small : size < 2 ^ 60)
    (words : Conds heap array (c :: st.conditions)) :
    Holds p H b K ctx pl array size { st with stack := rest, conditions := c :: st.conditions }
      heap := by
  have fits {i : Nat} {q : Word × Nat}
      (at_ : (cells pl conds room ctx.sigVersion)[i]? = some q) : q.1.toNat + q.2 ≤ 2 ^ 64 :=
    (h.owned q (List.mem_of_getElem? at_)).read.1
  have word8 {i : Nat} {b : Word} (at_ : (cells pl conds room ctx.sigVersion)[i]? = some (b, 8))
      (ne : i ∉ [1, 3, 5, 7]) : readLE heap b 8 = readLE m b 8 :=
    read_first (keep i _ at_ ne) (fits at_) le_rfl
  have same := calm.1
  obtain ⟨items, eq, old⟩ := h.altStack
  exact {
    owned, apart, clear, stack, record
    still := fun r mem => (calm.2 r mem).1
    engine := h.engine.kept same (script_still fun r mem => (calm.2 r mem).2)
    altStack := ⟨items, eq, stacked_kept old same (word8 (i := 2) rfl (by decide))
      (keep 6 _ rfl (by decide)) (fits (i := 6) rfl)⟩
    conditions := ⟨line, few, small, words⟩
    count := ⟨(word8 (i := 4) rfl (by decide)).trans h.count.1, h.count.2⟩
    separator := ⟨(word8 (i := 0) rfl (by decide)).trans h.separator.1, h.separator.2⟩
    tap := by
      have old := tap_kept h.tap same (heap := heap) fun r mem => by
        obtain ⟨i, look⟩ := List.mem_iff_getElem?.mp mem
        have at_ : (cells pl conds room ctx.sigVersion)[8 + i]? = some r := by
          unfold cells
          rw [List.getElem?_append_right (by simp [openWords])]
          simpa [openWords] using look
        exact read_first (keep _ _ at_ (by simp; omega)) (fits at_) le_rfl
      revert old
      cases ctx.sigVersion <;> simp only [TapHolds, imp_self] }

/-- The result of OP_IF and OP_NOTIF. The memory changes only in the cells of
the main stack and of the open conditionals. -/
theorem Given.opened (h : Given j v m)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp :: [(j.pl.vm + 296, 8), (j.pl.vm + 352, 24),
      (j.pl.main, 24 * j.pl.rows), (v.conds, 8 * v.room)]) cost m heap)
    (cheap : cost + j.hoard v.st.validationWeight size ≤
      j.fee + j.hoard v.st.validationWeight v.room)
    (stack : ∃ items, rest = items.map Item.bytes ∧
      Stacked j.p v.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (place : (array = v.conds ∧ size = v.room) ∨
      (∀ i < 8 * size, ¬j.H.live m (array + word i)) ∧
        GoOwned j.p j.H v.a v.I array (8 * size) heap)
    (record : readLE heap (j.pl.vm + 352) 8 = array ∧
      readLE heap (j.pl.vm + 360) 8 = word (v.st.conditions.length + 1) ∧
        readLE heap (j.pl.vm + 368) 8 = word size)
    (line : array.toNat % 8 = 0) (few : v.st.conditions.length + 1 ≤ size)
    (small : size < 2 ^ 60) (words : Conds heap array (c :: v.st.conditions)) :
    After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions }) 0 heap := by
  have listed : ∀ r ∈ [(j.pl.vm + 296, 8), (j.pl.vm + 352, 24), (j.pl.main, 24 * j.pl.rows),
      (v.conds, 8 * v.room)],
      ∃ k ∈ [1, 3, 5, 7], (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨3, by simp, rfl⟩
    · exact ⟨5, by simp, rfl⟩
    · exact ⟨7, by simp, rfl⟩
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      cost m heap := spent.wider (fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · obtain ⟨k, _, eq⟩ := listed r mem
      exact .tail _ (List.mem_of_getElem? eq)) le_rfl
  have top : 48 ≤ v.a.top := h.area.2.ge
  have old : ∀ r ∈ cells j.pl v.conds v.room j.ctx.sigVersion,
      GoOwned j.p j.H v.a v.I r.1 r.2 heap := fun r mem => (h.holds.owned r mem).after spent.grown
  have none : (fun x => v.I x ∨ False) = v.I := funext fun _ => or_false _
  refine ⟨_, wide, rfl, fun _ => False, array, size, cheap, fun _ h => h.elim,
    place.imp id And.left, ?_⟩
  rw [none]
  refine h.holds.opened ⟨fun x mem => ⟨mem, (h.holds.inputs (J := v.I) h.frame top wide x mem).2⟩,
    fun r mem => ⟨(h.holds.still r mem).after spent.grown, h.holds.quiet h.frame top wide r mem⟩⟩
    (fun i q at_ ne => (h.holds.others h.frame top spent [1, 3, 5, 7] listed at_ ne).1) ?_ ?_ ?_
    stack record line few small words
  · rcases place with ⟨rfl, rfl⟩ | ⟨_, own⟩
    · exact old
    · intro r mem
      rw [cells_set j.pl v.conds array v.room size] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old r mem
      · exact own
  · rcases place with ⟨rfl, rfl⟩ | ⟨free, _⟩
    · exact h.holds.apart
    · exact h.holds.cells_moved free
  · rcases place with ⟨rfl, rfl⟩ | ⟨free, _⟩
    · exact h.holds.clear
    · exact h.holds.still_moved free

end BtcLean.Impl.ISA.Loop
