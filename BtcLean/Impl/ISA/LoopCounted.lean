import BtcLean.Impl.ISA.LoopCells
import BtcLean.Impl.ISA.LoopFetched
import BtcLean.Impl.ISA.LoopLower

/-!
  # The steps of btcd's executeOpcode on the state of the loop

  executeOpcode counts the opcode in one word of the engine. It then calls the
  dispatcher or returns at once, if the branch does not run. This module does
  not depend on the architecture.

  Checked claims:
  * The count changes one cell of the engine.
  * After the count the memory holds the counted state of the rule.
  * If all checks pass, then the dispatcher finds its contract.
  * A result of the dispatcher after these stores is a result from the entry of
    executeOpcode.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode ScriptError)

/-- The visit after the opcode is counted. -/
def Visit.counted (v : Visit) (ctx : Context) : Visit := { v with st := countState ctx v.op v.st }

/-- The memory after the opcode is counted. -/
def countStore (j : Job) (v : Visit) (m : Memory) : Memory :=
  if j.ctx.sigVersion.isPreTapscript && 0x60 < v.op.toNat then
    storeLE 8 m (j.pl.vm + 376) (word (v.st.opCount + 1))
  else m

variable {j : Job} {v : Visit} {m mid heap : Memory} {err : Word} {k : Nat}
  {rs : List (Word × Nat)} {res : Except ScriptError ExecState}

/-- An opcode that does not count changes nothing. -/
theorem countStore_same (no : ¬Counts j.ctx v.op) : countStore j v m = m := by
  unfold countStore
  unfold Counts at no
  rw [ite_eq_right (by simpa using no)]

/-- Any other opcode stores the new number. -/
theorem countStore_new (yes : Counts j.ctx v.op) :
    countStore j v m = storeLE 8 m (j.pl.vm + 376) (word (v.st.opCount + 1)) := by
  unfold countStore
  unfold Counts at yes
  rw [ite_eq_left (by simpa using yes)]

/-- The store of the number changes one cell at most. -/
theorem countStore_changes : Changes [(j.pl.vm + 376, 8)] m (countStore j v m) := by
  by_cases yes : Counts j.ctx v.op
  · rw [countStore_new yes]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  · rw [countStore_same yes]
    exact .refl

/-- No input lies in the argument slots or in a cell. -/
theorem Holds.spare {p : RV64.Permissions} {H : GoHeap} {a : StackArea} {g conds : Word}
    {I : Word → Prop} {ctx : Context} {pl : Place} {room : Nat} {st : ExecState} {start : Memory}
    (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I start m)
    (top : 48 ≤ a.top) :
    ∀ x, I x → Outside (slots a.sp :: cells pl conds room ctx.sigVersion) x := by
  intro x mem r one
  rcases List.mem_cons.mp one with rfl | one
  · exact f.held.off_high (f.off x mem) (by change 8 + 40 ≤ a.top; omega)
  · exact (h.owned r one).apart x mem

/-- A field in a word that only the loop changes. -/
theorem Calm.field {p : RV64.Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop}
    {vm : Word} {off n add : Nat} (calm : Calm p H a I J vm m heap)
    (mem : (vm + word off, n) ∈ stillWords vm) (fits : add + k ≤ n) :
    readLE heap (vm + word (off + add)) k = readLE m (vm + word (off + add)) k := by
  obtain ⟨own, same⟩ := calm.2 _ mem
  have := read_part same own.read.1 fits
  rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at this

/-- Stores to the stack area keep the contract of executeOpcode, for stacks of any size. -/
theorem Decoded.touch (h : Decoded j v m) (same : ∀ x, v.a.Off x → heap x = m x) :
    Decoded j v heap := by
  have holds := h.holds.area h.frame same
  have calm : Calm j.p j.H v.a v.I v.I j.pl.vm m heap :=
    ⟨fun x mem => ⟨mem, same x (h.frame.off x mem)⟩, fun r mem =>
      ⟨holds.still r mem, area_still h.holds same r mem⟩⟩
  have tok : (j.pl.vm + word 176, 112) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have wit : (j.pl.vm + word 384, 32) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  exact { h with
    frame := area_frame h.frame same
    holds := holds
    data := ⟨h.data.1, fun i lt =>
      (same _ (h.frame.off _ (h.data.1.2 i lt).2)).trans (h.data.2 i lt)⟩
    next := ⟨(calm.field tok (add := 28) (by decide)).trans h.next.1, h.next.2⟩
    position := ⟨(calm.field tok (add := 32) (by decide)).trans h.position.1, h.position.2⟩
    mode := h.mode.kept (calm.field wit (add := 0) (by decide))
      (calm.field wit (add := 8) (by decide))
    extra := j.steady _ _ _ _ h.extra fun x mem => ⟨mem, same x (h.frame.off x mem)⟩
    rich := by
      have room : j.H.room m ≤ j.H.room heap + 0 := (area_grown h.frame.held same).room
      exact le_trans h.rich room }

/-- Stores to the stack area keep the contract of executeOpcode. -/
theorem Fetched.touch (h : Fetched j v m) (same : ∀ x, v.a.Off x → heap x = m x) :
    Fetched j v heap := ⟨h.toDecoded.touch same, h.small⟩

/-- The count changes one cell of the engine, also for one opcode too many. -/
theorem Decoded.marked (h : Decoded j v m) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 m
        (countStore j v m) ∧
      GoFrame j.p j.H v.a v.g v.I (countStore j v m) (countStore j v m) ∧
      j.extra v.I (countStore j v m) := by
  obtain ⟨spent, calm, _, _⟩ := h.holds.touched h.frame h.area.2.ge [4]
    (fun r mem => ⟨4, by simp, by rw [List.mem_singleton.mp mem]; rfl⟩)
    (countStore_changes (j := j) (v := v))
  exact ⟨spent, (spent.frame h.frame (h.holds.spare h.frame h.area.2.ge)).rebase,
    j.steady _ _ _ _ h.extra calm.1⟩

/-- After the count the memory holds the counted state. -/
theorem Decoded.stored (h : Decoded j v m)
    (few : countWith j.ctx v.op v.st.opCount ≤ 201) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 m
        (countStore j v m) ∧
      Calm j.p j.H v.a v.I v.I j.pl.vm m (countStore j v m) ∧
      Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room (countState j.ctx v.op v.st)
        (countStore j v m) := by
  obtain ⟨spent, calm, keep, owned⟩ := h.holds.touched h.frame h.area.2.ge [4]
    (fun r mem => ⟨4, by simp, by rw [List.mem_singleton.mp mem]; rfl⟩)
    (countStore_changes (j := j) (v := v))
  refine ⟨spent, calm, h.holds.rebuild [4] calm keep owned (.inl ⟨by decide, by decide, rfl⟩)
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩) (.inr ⟨?_, few⟩)
    (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl, rfl⟩)⟩
  by_cases yes : Counts j.ctx v.op
  · rw [countStore_new yes]
    exact (Scan.read_eight _ _ _).trans (congrArg word (countWith_eq.1 yes).symm)
  · rw [countStore_same yes]
    exact h.holds.count.1.trans (congrArg word (countWith_eq.2 yes).symm)

/-- If all checks pass, then the dispatcher finds its contract, for stacks of any size. -/
theorem Decoded.poised (h : Decoded j v m) (few : countWith j.ctx v.op v.st.opCount ≤ 201)
    (short : v.data.bytes.length ≤ 520) (on : (Opcode.ofByte v.op).isDisabled = false)
    (reached : v.st.conditions.all id = true ∨ (Opcode.ofByte v.op).isConditional = true) :
    Poised j (v.counted j.ctx) (countStore j v m) := by
  obtain ⟨spent, calm, holds⟩ := h.stored few
  have tok : (j.pl.vm + word 176, 112) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have wit : (j.pl.vm + word 384, 32) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  exact {
    frame := (spent.frame h.frame (h.holds.spare h.frame h.area.2.ge)).rebase
    area := h.area
    holds := holds
    data := item_kept ⟨h.data.1, h.data.2, short, h.size⟩ calm.1
    plain := h.plain
    next := ⟨(calm.field tok (add := 28) (by decide)).trans h.next.1, h.next.2⟩
    position := ⟨(calm.field tok (add := 32) (by decide)).trans h.position.1, h.position.2⟩
    nested := h.nested
    parses := h.parses
    running := h.running
    mode := h.mode.kept (calm.field wit (add := 0) (by decide))
      (calm.field wit (add := 8) (by decide))
    enabled := on
    reached := reached
    extra := j.steady _ _ _ _ h.extra calm.1
    rich := le_trans h.rich spent.grown.room }

/-- If all checks pass, then the dispatcher finds its contract. -/
theorem Fetched.given (h : Fetched j v m) (few : countWith j.ctx v.op v.st.opCount ≤ 201)
    (short : v.data.bytes.length ≤ 520) (on : (Opcode.ofByte v.op).isDisabled = false)
    (reached : v.st.conditions.all id = true ∨ (Opcode.ofByte v.op).isConditional = true) :
    Given j (v.counted j.ctx) (countStore j v m) := ⟨h.poised few short on reached, h.small⟩

/-- Stores of the caller that take nothing from the heap can come first. -/
theorem After.prepend (spent : GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 m mid)
    (done : After j (v.counted j.ctx) mid res err heap) : After j v m res err heap := by
  obtain ⟨cost, more, result⟩ := done
  refine ⟨cost, by simpa using spent.trans more, ?_⟩
  cases res with
  | error e => exact result
  | ok new =>
    obtain ⟨nil, J, conds, room, less, fresh, place, holds⟩ := result
    exact ⟨nil, J, conds, room, less,
      fun x mem => ⟨(fresh x mem).1, fun live => (fresh x mem).2 (spent.grown.live x live)⟩,
      place.imp_right fun free i lt live => free i lt (spent.grown.live _ live), holds⟩

/-- Stores to the frame and to the argument slots take nothing from the heap. -/
theorem Decoded.framed (h : Decoded j v m) (deep : k ≤ v.a.depth)
    (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: rs) 0 m heap := by
  have top := h.area.2
  have held := h.frame.held
  have floor := held.deep
  refine .plain (fun x mine => area_writes held deep top.ge writes x (held.records x mine))
    fun x safe away => writes x fun r mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have := x.isLt
    have := v.a.sp.isLt
    dsimp only
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
    rcases safe.high with low | high <;> omega
  · exact away _ (.head _)

/-- An opcode in a branch that does not run is only counted. -/
theorem Decoded.skipped (h : Decoded j v m) (few : countWith j.ctx v.op v.st.opCount ≤ 201)
    (short : v.data.bytes.length ≤ 520) (on : (Opcode.ofByte v.op).isDisabled = false)
    (idle : v.st.conditions.all id = false) (other : (Opcode.ofByte v.op).isConditional = false) :
    After j v m (fetchRule j.ctx v) 0 (countStore j v m) := by
  obtain ⟨spent, _, holds⟩ := h.stored few
  rw [fetch_skip few short on idle other]
  exact Given.finish (spent.wider (fun _ mem => mem) (Nat.zero_le _)) holds

end BtcLean.Impl.ISA.Loop
