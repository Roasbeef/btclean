import BtcLean.Impl.ISA.LoopChange

/-!
  # btcd's loop state after some cells changed

  An opcode gives new contents for a few cells. All the others are as before.

  Checked claims:
  * The memory holds the new state if each part of the state is either new or
    has its old value in untouched cells.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState)

variable {p : Permissions} {H : GoHeap} {a b : StackArea} {conds : Word} {I K : Word → Prop}
  {ctx : Context} {pl : Place} {room : Nat} {st new : ExecState} {m heap : Memory}

/-- The state after a change. The list `C` has the numbers of the cells that
may have changed. A part that does not use one of them keeps its value. -/
theorem Holds.renew (h : Holds p H a I ctx pl conds room st m) (C : List Nat)
    (same : ∀ x, I x → K x ∧ heap x = m x)
    (still : ∀ r ∈ stillWords pl.vm, GoOwned p H b K r.1 r.2 heap)
    (script : ∀ r ∈ scriptWords pl.vm, ∀ x, Hits r x → heap x = m x)
    (keep : ∀ i q, (cells pl conds room ctx.sigVersion)[i]? = some q → i ∉ C →
      ∀ x, Hits q x → heap x = m x)
    (owned : ∀ r ∈ cells pl conds room ctx.sigVersion, GoOwned p H b K r.1 r.2 heap)
    (stack : (1 ∉ C ∧ 5 ∉ C ∧ new.stack = st.stack) ∨ ∃ items, new.stack = items.map Item.bytes ∧
      Stacked p K heap (pl.vm + 296) pl.main pl.rows items)
    (altStack : (2 ∉ C ∧ 6 ∉ C ∧ new.altStack = st.altStack) ∨
      ∃ items, new.altStack = items.map Item.bytes ∧
        Stacked p K heap (pl.vm + 328) pl.alt 1000 items)
    (conditions : (3 ∉ C ∧ 7 ∉ C ∧ new.conditions = st.conditions) ∨
      readLE heap (pl.vm + 352) 8 = conds ∧
        readLE heap (pl.vm + 360) 8 = word new.conditions.length ∧
        readLE heap (pl.vm + 368) 8 = word room ∧ new.conditions.length ≤ room ∧
        Conds heap conds new.conditions)
    (count : (4 ∉ C ∧ new.opCount = st.opCount) ∨
      readLE heap (pl.vm + 376) 8 = word new.opCount ∧ new.opCount ≤ 201)
    (separator : (0 ∉ C ∧ new.codeSeparator = st.codeSeparator) ∨
      readLE heap (pl.vm + 168) 8 = word (new.codeSeparator.elim 0 (·.byteAfter)) ∧
        new.codeSeparator.elim 0 (·.byteAfter) ≤ ctx.script.length)
    (tap : (8 ∉ C ∧ 9 ∉ C ∧ new.codeSeparator = st.codeSeparator ∧
      new.validationWeight = st.validationWeight) ∨ TapHolds p K pl.tap new heap ctx.sigVersion) :
    Holds p H b K ctx pl conds room new heap := by
  have fits {i : Nat} {q : Word × Nat}
      (at_ : (cells pl conds room ctx.sigVersion)[i]? = some q) : q.1.toNat + q.2 ≤ 2 ^ 64 :=
    (h.owned q (List.mem_of_getElem? at_)).read.1
  have word8 {i : Nat} {b : Word} (at_ : (cells pl conds room ctx.sigVersion)[i]? = some (b, 8))
      (ne : i ∉ C) : readLE heap b 8 = readLE m b 8 :=
    read_first (keep i _ at_ ne) (fits at_) le_rfl
  refine ⟨owned, h.apart, still, h.clear, h.engine.kept same script, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine stack.elim (fun ⟨one, two, eq⟩ => ?_) id
    obtain ⟨items, eq', old⟩ := h.stack
    exact ⟨items, eq.trans eq', stacked_kept old same (word8 (i := 1) rfl one)
      (keep 5 _ rfl two) (fits (i := 5) rfl)⟩
  · refine altStack.elim (fun ⟨one, two, eq⟩ => ?_) id
    obtain ⟨items, eq', old⟩ := h.altStack
    exact ⟨items, eq.trans eq', stacked_kept old same (word8 (i := 2) rfl one)
      (keep 6 _ rfl two) (fits (i := 6) rfl)⟩
  · refine conditions.elim (fun ⟨one, _, eq⟩ => ?_) fun new => ⟨new.1, new.2.1, new.2.2.1⟩
    have field (off k : Nat) (inner : off + k ≤ 24) :
        readLE heap (pl.vm + word (352 + off)) k = readLE m (pl.vm + word (352 + off)) k := by
      have := read_part (keep 3 _ rfl one) (fits (i := 3) rfl) (off := off) (k := k) inner
      rwa [show pl.vm + 352 + word off = pl.vm + word (352 + off) by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add 352 off).symm] at this
    rw [eq]
    exact ⟨(field 0 8 (by decide)).trans h.record.1, (field 8 8 (by decide)).trans h.record.2.1,
      (field 16 8 (by decide)).trans h.record.2.2⟩
  · obtain ⟨line, few, small, old⟩ := h.conditions
    refine conditions.elim (fun ⟨_, two, eq⟩ => ?_) fun new =>
      ⟨line, new.2.2.2.1, small, new.2.2.2.2⟩
    rw [eq]
    exact ⟨line, few, small, conds_kept old (keep 7 _ rfl two) few (fits (i := 7) rfl)⟩
  · refine count.elim (fun ⟨one, eq⟩ => ?_) id
    rw [eq]
    exact ⟨(word8 (i := 4) rfl one).trans h.count.1, h.count.2⟩
  · refine separator.elim (fun ⟨one, eq⟩ => ?_) id
    rw [eq]
    exact ⟨(word8 (i := 0) rfl one).trans h.separator.1, h.separator.2⟩
  · refine tap.elim (fun ⟨one, two, eq, eq'⟩ => ?_) id
    have old := tap_kept h.tap same (heap := heap) fun r mem => by
      obtain ⟨i, look⟩ := List.mem_iff_getElem?.mp mem
      have at_ : (cells pl conds room ctx.sigVersion)[8 + i]? = some r := by
        unfold cells
        rw [List.getElem?_append_right (by simp [openWords])]
        simpa [openWords] using look
      have small : i < 2 := by
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp look
        refine lt_of_lt_of_le lt ?_
        cases ctx.sigVersion <;> simp [tapWords]
      have out : 8 + i ∉ C := by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact one
        · exact two
      exact read_first (keep _ _ at_ out) (fits at_) le_rfl
    revert old
    cases ctx.sigVersion <;> simp only [TapHolds, eq, eq', imp_self]

/-- The same if the words that only the loop changes keep their values too. -/
theorem Holds.rebuild (h : Holds p H a I ctx pl conds room st m) (C : List Nat)
    (calm : Calm p H b I K pl.vm m heap)
    (keep : ∀ i q, (cells pl conds room ctx.sigVersion)[i]? = some q → i ∉ C →
      ∀ x, Hits q x → heap x = m x)
    (owned : ∀ r ∈ cells pl conds room ctx.sigVersion, GoOwned p H b K r.1 r.2 heap)
    (stack : (1 ∉ C ∧ 5 ∉ C ∧ new.stack = st.stack) ∨ ∃ items, new.stack = items.map Item.bytes ∧
      Stacked p K heap (pl.vm + 296) pl.main pl.rows items)
    (altStack : (2 ∉ C ∧ 6 ∉ C ∧ new.altStack = st.altStack) ∨
      ∃ items, new.altStack = items.map Item.bytes ∧
        Stacked p K heap (pl.vm + 328) pl.alt 1000 items)
    (conditions : (3 ∉ C ∧ 7 ∉ C ∧ new.conditions = st.conditions) ∨
      readLE heap (pl.vm + 352) 8 = conds ∧
        readLE heap (pl.vm + 360) 8 = word new.conditions.length ∧
        readLE heap (pl.vm + 368) 8 = word room ∧ new.conditions.length ≤ room ∧
        Conds heap conds new.conditions)
    (count : (4 ∉ C ∧ new.opCount = st.opCount) ∨
      readLE heap (pl.vm + 376) 8 = word new.opCount ∧ new.opCount ≤ 201)
    (separator : (0 ∉ C ∧ new.codeSeparator = st.codeSeparator) ∨
      readLE heap (pl.vm + 168) 8 = word (new.codeSeparator.elim 0 (·.byteAfter)) ∧
        new.codeSeparator.elim 0 (·.byteAfter) ≤ ctx.script.length)
    (tap : (8 ∉ C ∧ 9 ∉ C ∧ new.codeSeparator = st.codeSeparator ∧
      new.validationWeight = st.validationWeight) ∨ TapHolds p K pl.tap new heap ctx.sigVersion) :
    Holds p H b K ctx pl conds room new heap :=
  h.renew C calm.1 (fun r mem => (calm.2 r mem).1) (script_still fun r mem => (calm.2 r mem).2)
    keep owned stack altStack conditions count separator tap

end BtcLean.Impl.ISA.Loop
