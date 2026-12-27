import BtcLean.Impl.ISA.LoopRebuild

/-!
  # The state of btcd's loop in a deeper frame

  The dispatcher has a frame of its own and calls the function of the opcode
  below it. The function finds the same state, and what it leaves is also the
  result of the dispatcher.

  Checked claims:
  * Stores to the stack area keep the state and the whole contract.
  * A result after such stores is a result from before them.
  * The function gets the contract at its own stack pointer.
  * The result of the function is a result at the stack pointer of the caller.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState ScriptError)

/-- The same run with `k` more bytes of stack for each opcode. -/
def Job.under (j : Job) (k : Nat) : Job := { j with need := j.need + k }

/-- The same opcode at an entry `k` bytes lower. -/
def Visit.lower (v : Visit) (k : Nat) : Visit := { v with a := v.a.callee k (v.a.depth - k) 48 }

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g conds err x : Word} {I J : Word → Prop}
  {ctx : Context} {pl : Place} {room k : Nat} {st : ExecState} {m heap out : Memory} {j : Job}
  {v : Visit} {res : Except ScriptError ExecState}

/-- Stores to the stack area keep the heap as it is. -/
theorem area_grown (held : StackArea.Held p H a) (same : ∀ x, a.Off x → heap x = m x) :
    H.Grown 0 m heap := .plain fun x mine => same x (held.records x mine)

/-- Stores to the stack area keep the frame. -/
theorem area_frame (f : GoFrame p H a g I m m) (same : ∀ x, a.Off x → heap x = m x) :
    GoFrame p H a g I heap heap := by
  have grown := area_grown f.held same
  have next : GoFrame p H a g I m heap := { f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (f.used.whole x low high)⟩
    same := fun x mem => same x (f.off x mem)
    safe := fun x mem => (f.safe x mem).grown grown }
  exact next.rebase

/-- Stores to the stack area keep the words that only the loop changes. -/
theorem area_still (h : Holds p H a I ctx pl conds room st m)
    (same : ∀ x, a.Off x → heap x = m x) :
    ∀ r ∈ stillWords pl.vm, ∀ x, Hits r x → heap x = m x := by
  intro r mem x hit
  obtain ⟨o, lt, rfl⟩ := hit.offset
  exact same _ ((h.still r mem).off.2 o lt)

/-- Stores to the stack area keep the state of the loop. -/
theorem Holds.area (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m)
    (same : ∀ x, a.Off x → heap x = m x) : Holds p H a I ctx pl conds room st heap := by
  have grown := area_grown f.held same
  refine h.rebuild [] ⟨fun x mem => ⟨mem, same x (f.off x mem)⟩, fun r mem =>
    ⟨(h.still r mem).after grown, area_still h same r mem⟩⟩ (fun i q at_ _ x hit => ?_)
    (fun r mem => (h.owned r mem).after (area_grown f.held same)) (.inl ⟨by simp, by simp, rfl⟩)
    (.inl ⟨by simp, by simp, rfl⟩) (.inl ⟨by simp, by simp, rfl⟩) (.inl ⟨by simp, rfl⟩)
    (.inl ⟨by simp, rfl⟩) (.inl ⟨by simp, by simp, rfl, rfl⟩)
  obtain ⟨o, lt, rfl⟩ := hit.offset
  exact same _ ((h.owned q (List.mem_of_getElem? at_)).off.2 o lt)

/-- The cells of the loop as seen from another stack area. -/
theorem Holds.seen {b : StackArea} (h : Holds p H a I ctx pl conds room st m)
    (owned : ∀ r ∈ cells pl conds room ctx.sigVersion, GoOwned p H b I r.1 r.2 m)
    (still : ∀ r ∈ stillWords pl.vm, GoOwned p H b I r.1 r.2 m) :
    Holds p H b I ctx pl conds room st m := { h with owned := owned, still := still }

/-- Stores to the stack area keep the contract, for stacks of any size. -/
theorem Poised.touch (h : Poised j v m) (same : ∀ x, v.a.Off x → heap x = m x) :
    Poised j v heap := by
  have keep (off n k : Nat) (mem : (j.pl.vm + word off, n) ∈ stillWords j.pl.vm) (add : Nat)
      (fits : add + k ≤ n) (le : off + n ≤ 440) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part (area_still h.holds same _ mem) (h.holds.engine.read.field off n le).1 fits
    rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at this
  have tok : (j.pl.vm + word 176, 112) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have wit : (j.pl.vm + word 384, 32) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  exact {
    frame := area_frame h.frame same
    area := h.area
    holds := h.holds.area h.frame same
    data := item_kept h.data fun x mem => ⟨mem, same x (h.frame.off x mem)⟩
    plain := h.plain
    next := ⟨(keep 176 112 4 tok 28 (by decide) (by decide)).trans h.next.1, h.next.2⟩
    position := ⟨(keep 176 112 4 tok 32 (by decide) (by decide)).trans h.position.1, h.position.2⟩
    nested := h.nested
    parses := h.parses
    running := h.running
    mode := by
      have one := keep 384 32 8 wit 8 (by decide) (by decide)
      have two := keep 384 32 8 wit 0 (by decide) (by decide)
      have mode := h.mode
      change Mode heap j.pl v.op j.ctx.sigVersion
      revert mode
      change Mode m j.pl v.op j.ctx.sigVersion → _
      cases j.ctx.sigVersion
      · exact fun ⟨tap, old⟩ => ⟨tap, old.imp_left one.trans⟩
      · exact fun ⟨tap, set, old⟩ => ⟨tap, fun no => set (one.symm.trans no), two.trans old⟩
      · exact fun ⟨tap, set, old⟩ => ⟨tap, fun no => set (one.symm.trans no), two.trans old⟩
    enabled := h.enabled
    reached := h.reached
    extra := j.steady _ _ _ _ h.extra fun x mem => ⟨mem, same x (h.frame.off x mem)⟩
    rich := by
      have room : j.H.room m ≤ j.H.room heap + 0 := (area_grown h.frame.held same).room
      exact le_trans h.rich room }

/-- Stores to the stack area keep the contract. -/
theorem Given.touch (h : Given j v m) (same : ∀ x, v.a.Off x → heap x = m x) : Given j v heap :=
  ⟨h.toPoised.touch same, h.small⟩

/-- The contract at the entry of a function that the caller calls `k` bytes
lower, for stacks of any size. In between, the caller may write to its frame and
to its argument slots. -/
theorem Poised.lower (h : Poised (j.under k) v m) (same : ∀ x, v.a.Off x → heap x = m x)
    (even : k % 8 = 0) : Poised j (v.lower k) heap := by
  have now := h.touch same
  have deep : j.need + k ≤ v.a.depth := h.area.1
  have top := h.area.2
  exact {
    frame := now.frame.callee (by omega) (by omega) even
    area := ⟨by change j.need ≤ v.a.depth - k; omega, rfl⟩
    holds := now.holds.seen
      (fun r mem => (now.holds.owned r mem).callee now.frame (by omega) (by omega))
      fun r mem => (now.holds.still r mem).callee now.frame (by omega) (by omega)
    data := now.data
    plain := now.plain
    next := now.next
    position := now.position
    nested := now.nested
    parses := now.parses
    running := now.running
    mode := now.mode
    enabled := now.enabled
    reached := now.reached
    extra := now.extra
    rich := now.rich }

/-- The contract at the entry of such a function. -/
theorem Given.lower (h : Given (j.under k) v m) (same : ∀ x, v.a.Off x → heap x = m x)
    (even : k % 8 = 0) : Given j (v.lower k) heap :=
  ⟨h.toPoised.lower same even, h.small⟩

/-- The frame of `k` bytes and the argument slots belong to the area. -/
theorem area_writes (held : StackArea.Held p H a) (deep : k ≤ a.depth) (top : 48 ≤ a.top)
    (writes : Changes [(a.sp - word k, k), slots a.sp] m heap) :
    ∀ x, a.Off x → heap x = m x := by
  refine fun x off => writes x fun r mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact held.off_low off deep (by omega)
  · exact held.off_high off (by change 8 + 40 ≤ a.top; omega)

/-- Stores to the frame and to the argument slots can come before a stretch. -/
theorem spent_before {rs : List (Word × Nat)} {cost : Nat} (f : GoFrame p H a g I m m)
    (top : 48 ≤ a.top) (deep : k ≤ a.depth)
    (writes : Changes [(a.sp - word k, k), slots a.sp] m heap)
    (spent : GoSpent H a.sp (slots a.sp :: rs) cost heap out) :
    GoSpent H a.sp (slots a.sp :: rs) cost m out := by
  have floor := f.held.deep
  have grown := area_grown f.held (area_writes f.held deep top writes)
  refine ⟨by simpa using grown.trans spent.grown, fun x safe away => ?_⟩
  refine (spent.kept x (safe.grown grown) away).trans (writes x fun r mem => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have := x.isLt
    have := a.sp.isLt
    dsimp only
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
    rcases safe.high with low | high <;> omega
  · exact away _ (.head _)

/-- A result after stores to the frame and to the argument slots is also a
result from before these stores. -/
theorem After.before (h : Given j v m) (deep : k ≤ v.a.depth)
    (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m heap)
    (done : After j v heap res err out) : After j v m res err out := by
  have f := h.frame
  have same := area_writes f.held deep h.area.2.ge writes
  have live : j.H.live heap = j.H.live m := (j.H.view m heap fun x mine =>
    same x (f.held.records x mine)).1
  obtain ⟨cost, spent, result⟩ := done
  refine ⟨cost, spent_before f h.area.2.ge deep writes spent, ?_⟩
  cases res with
  | error e => exact result
  | ok new => rwa [live] at result

/-- The array of the open conditionals is the only cell that can move. -/
theorem cells_moved {old : Word} {size : Nat} {version : BtcLean.Script.SigVersion}
    {r : Word × Nat} (mem : r ∈ cells pl conds room version) :
    r = (conds, 8 * room) ∨ r ∈ cells pl old size version := by
  simp only [cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- The changes of the function are changes that its caller may make. -/
theorem spent_raise {rs : List (Word × Nat)} {cost : Nat} (h : Poised (j.under k) v m)
    (size : 48 ≤ k) (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m out)
    (spent : GoSpent j.H (v.lower k).a.sp (slots (v.lower k).a.sp :: rs) cost out heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: rs) cost m heap := by
  have deep : j.need + k ≤ v.a.depth := h.area.1
  have top := h.area.2
  have f := h.frame
  have floor : j.H.floor + v.a.depth ≤ v.a.sp.toNat := f.held.deep
  have grown := area_grown f.held (area_writes f.held (by omega) (by omega) writes)
  have all : j.H.Grown cost m heap := by
    have := GoHeap.Grown.trans grown spent.grown
    rwa [Nat.zero_add] at this
  have base : (v.a.sp - word k).toNat = v.a.sp.toNat - k := StackArea.below_nat (by omega)
  refine ⟨all, fun x safe away => ?_⟩
  have far : ∀ n, n ≤ k → n ≤ (x - (v.a.sp - word k)).toNat := fun n le => by
    have := x.isLt
    have := v.a.sp.isLt
    rw [BitVec.toNat_sub, base]
    rcases safe.high with low | high <;> omega
  refine (spent.kept x ((safe.grown grown).deeper (by
    change (v.a.sp - word k).toNat ≤ _; omega)) fun r mem => ?_).trans (writes x fun r mem => ?_)
  · rcases List.mem_cons.mp mem with rfl | mem
    · have := far k le_rfl
      have less := (x - (v.a.sp - word k)).isLt
      change 40 ≤ (x - (v.a.sp - word k + word 8)).toNat
      rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
      omega
    · exact away r (List.mem_cons_of_mem _ mem)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact far k le_rfl
    · exact away _ (.head _)

/-- What the function leaves is a result for its caller. -/
theorem After.raise (h : Given (j.under k) v m) (size : 48 ≤ k)
    (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m out)
    (done : After j (v.lower k) out res err heap) : After (j.under k) v m res err heap := by
  have deep : j.need + k ≤ v.a.depth := h.area.1
  have top := h.area.2
  have f := h.frame
  obtain ⟨cost, spent, result⟩ := done
  have all := spent_raise h.toPoised size writes spent
  have live : j.H.live out = j.H.live m := (j.H.view m out fun x mine =>
    area_writes f.held (by omega) (by omega) writes x (f.held.records x mine)).1
  refine ⟨cost, all, ?_⟩
  cases res with
  | error e => exact result
  | ok new =>
    obtain ⟨nil, J, conds, room, less, fresh, place, holds⟩ := result
    rw [live] at fresh place
    refine ⟨nil, J, conds, room, less, fresh, place, holds.seen (fun r mem => ?_)
      fun r mem => owned_joined (h.holds.still r mem) all.grown fun x new => (fresh x new).2⟩
    have old := h.holds.owned
    by_cases mine : r ∈ cells j.pl v.conds v.room j.ctx.sigVersion
    · exact owned_joined (old r mine) all.grown fun x new => (fresh x new).2
    obtain rfl := (cells_moved mem).resolve_right mine
    have free := place.resolve_left fun ⟨eq, eq'⟩ => mine (by
      rw [eq, eq']
      simp [cells, Visit.lower])
    have own := holds.owned _ mem
    exact { GoOwned.fresh f own.read own.write free fun i lt => (own.safe.2 i lt).live with
      apart := own.apart }

end BtcLean.Impl.ISA.Loop
