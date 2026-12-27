import BtcLean.Impl.ISA.RV64.Chain.PushOnly.Saved
import BtcLean.Impl.ISA.RV64.Chain.ReadNull
import BtcLean.Impl.ISA.RV64.Chain.ScriptPlace
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk

/-!
# The loop of Core's push-only test

`CScript::IsPushOnly(const_iterator)` reads a script token by token. It returns
false at the first opcode above `OP_16` and at a token that cannot be read.

Checked claims:

* `pushRound`: one round reads a push and leaves fewer bytes, or the function
  returns.
* `pushLoop`: the function returns the answer for the whole script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {r u : Nat → Word} {ptr cell d s : Word}
  {bytes rest : List UInt8} {m mid heap : Memory}

/-- The loop has the bytes `rest` in front of it. -/
def PushLoop (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (bytes : List UInt8) (stop : Word) (m : Memory) (rest : List UInt8) (t : State) : Prop :=
  t.pc = coreRV64IsPushOnlyFromBase + 80#64 ∧ t.regs 2 = r 2 - 96#64 ∧ t.regs 8 = 28#64 ∧
    t.regs 9 = r 2 - 88#64 ∧ t.regs 18 = r 2 - 76#64 ∧ t.regs 19 = 96#64 ∧ t.regs 20 = cell ∧
    t.regs 21 = r 10 ∧ Keeps [3, 4, 22, 23, 24, 25, 26, 27] t.regs r ∧
    PushSaved p lib cell r t.mem ∧ Changes [(r 2 - 208#64, 208)] m t.mem ∧
    isPushOnly bytes = isPushOnly rest ∧ ∃ ptr, readLE t.mem (r 2 - 88#64) 8 = ptr ∧
      BytesAt p ptr rest t.mem ∧ stop = ptr + BitVec.ofNat 64 rest.length

/-- What the test returns. -/
def PushBack (r : Nat → Word) (bytes : List UInt8) (m : Memory) (pc : Word) : State → Prop :=
  Returned ⟨pc, r, m⟩ [(r 2 - 208#64, 208)] fun q _ =>
    q 10 = if isPushOnly bytes then 1#64 else 0#64

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem pushEnd {pc : Word} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 208#64, 208))
    (saved : PushSaved p lib cell r heap) (old : Changes [(r 2 - 208#64, 208)] m heap)
    (u2 : u 2 = r 2 - 96#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r)
    (u10 : u 10 = if isPushOnly bytes then 1#64 else 0#64) :
    Leads p lib ⟨coreRV64IsPushOnlyFromBase + 104#64, u, heap⟩ (PushBack r bytes m pc) := by
  have code' := saved.code .isPushOnlyFrom
  obtain ⟨host, _, _, s1, s8, s9, s18, s19, s20, s21, sg⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem pushRound {pc stop : Word} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 208#64, 208))
    (script : ScriptAt p (r 10) bytes m) (place : ScriptPlaced (r 10) s bytes.length m)
    (stop_ : stop = s + BitVec.ofNat 64 bytes.length) {t : State}
    (limit : bytes.length < 2 ^ 30) (short : rest.length ≤ bytes.length)
    (now : PushLoop p lib cell r bytes stop m rest t) :
    Leads p lib t fun t => PushBack r bytes m pc t ∨ ∃ tail, tail.length < rest.length ∧
      PushLoop p lib cell r bytes stop m tail t := by
  obtain ⟨at_, u, heap⟩ := t
  obtain ⟨rfl, u2, u8, u9, u18, u19, u20, u21, kept, saved, old, same, ptr, cursor, text, stopAt⟩ :=
    now
  dsimp only at u2 u8 u9 u18 u19 u20 u21 kept saved old cursor text
  have small := script.small
  have still := changes_frozen (p := p) old (by simpa using stack.write)
  have place := place.kept script.object still
  have object := script.object.shown
  have code' := saved.code .isPushOnlyFrom
  -- The loop test.
  have room := text.room
  subst stop_
  have ends (h : r 10 + BitVec.ofNat 64 bytes.length = ptr + BitVec.ofNat 64 rest.length) :
      (r 10 + BitVec.ofNat 64 bytes.length).toNat ≤ ptr.toNat ↔ rest = [] := by
    rw [h]
    exact walk_empty room
  have test : Leads p lib ⟨coreRV64IsPushOnlyFromBase + 80#64, u, heap⟩ (Reached
      (if rest = [] then coreRV64IsPushOnlyFromBase + 102#64
        else coreRV64IsPushOnlyFromBase + 62#64) fun q out => out = heap ∧
          q 11 = s + BitVec.ofNat 64 bytes.length ∧
          Keeps [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u) := by
    rcases place with ⟨size, le, rfl⟩ | ⟨size, start⟩
    · rv_run code' 62 102
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun _ => ?_) fun no => absurd le no
      rv_run code' 62 102
      rw [up_down (by omega)]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rw [ite_eq_left ((ends stopAt).mp yes)]
        exact reached ⟨rfl, by rv_fact, by rv_keeps⟩
      · rw [ite_eq_right fun empty => no ((ends stopAt).mpr empty)]
        exact reached ⟨rfl, by rv_fact, by rv_keeps⟩
    · rv_run code' 62 102
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
      rv_run code' 62 102
      rw [size_word (by omega), stopAt]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rw [ite_eq_right fun empty => Nat.not_le.mpr yes ((walk_empty room).mpr empty)]
        exact reached ⟨rfl, by rv_fact, by rv_keeps⟩
      · rw [ite_eq_left ((walk_empty room).mp (Nat.not_lt.mp no))]
        exact reached ⟨rfl, by rv_fact, by rv_keeps⟩
  refine test.bind ?_
  rintro ⟨pc, q, out⟩ ⟨at_, still', q11, all⟩
  dsimp only at at_ still' q11 all
  subst at_ still'
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  by_cases empty : rest = []
  · subst empty
    rw [ite_eq_left rfl]
    clear place object
    rv_run code' 104
    refine .mono (pushEnd link stack saved old ?_ ?_ ?_ ?_) fun _ => .inl
    · rv_fact
    · rv_fact
    · rv_keeps
    · rw [same, isPushOnly, ite_eq_left rfl]
      rv_fact
  rw [ite_eq_right empty]
  clear place object
  have callees := saved.callees
  have few : rest.length < 2 ^ 31 := by omega
  have here : readLE out (r 2 + 18446744073709551528#64) 8 = ptr := by rv_fact
  rv_run code' 104 80
  rv_call (leads_readNull (ptr := ptr) (bytes := rest) host) with w fin changes result
  have part : ∀ q ∈ [(r 2 + 18446744073709551528#64, 8), (r 2 + 18446744073709551540#64, 4),
      (r 2 - 96#64 - 112#64, 112)], ∃ s ∈ [(r 2 - 208#64, 208)], Part q s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_left]
    exact ⟨by region, by region, by region⟩
  have old' := old.trans (changes_parts changes part)
  have own : ∀ q ∈ [(r 2 + 18446744073709551528#64, 8), (r 2 + 18446744073709551540#64, 4),
      (r 2 - 96#64 - 112#64, 112)], Span p.writable q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region⟩
  have still := changes_frozen (p := p) changes own
  have saved := saved.copied still (changes_copy changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region⟩))
  obtain ⟨op, byte, one, opcode, next⟩ := Core.pushOnly_result result empty
  clear changes old
  have code' := saved.code .isPushOnlyFrom
  have failed (q : Nat → Word) (q10 : q 10 = 0#64) (q2 : q 2 = r 2 - 96#64) (q20 : q 20 = cell)
      (others : Keeps [3, 4, 22, 23, 24, 25, 26, 27] q r) (no : isPushOnly rest = false) :
      Leads p lib ⟨coreRV64IsPushOnlyFromBase + 104#64, q, fin⟩ (PushBack r bytes m pc) :=
    pushEnd link stack saved old' q2 q20 others (by rw [q10, same, no]; rfl)
  replace one : w 10 = 0#64 ∨ w 10 = 1#64 := one
  rcases one with zero | one
  · rw [ite_eq_right (by rw [zero]; exact fun h => absurd h.1 (by decide))] at next
    rv_run code' 104 80
    exact .mono (failed _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) next) fun _ => .inl
  · rv_run code' 104 80
    replace opcode : readLE fin (r 2 + 18446744073709551540#64) 4 = BitVec.ofNat 64 op := opcode
    rv_run code' 104 80
    rw [sext_word (by omega), toInt_small (by omega)]
    refine leads_branch (fun large => ?_) fun push => ?_
    · rw [ite_eq_right fun h => by omega] at next
      rv_run code' 104 80
      exact .mono (failed _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) next) fun _ => .inl
    · rw [ite_eq_left ⟨one, by omega⟩] at next
      obtain ⟨j, pos, fit, cursorNow, eq⟩ := next
      refine .done (.inr ⟨rest.drop j, by rw [List.length_drop]; omega, rfl, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved,
        old', same.trans eq, ptr + word j, ?_, text.drop fit, ?_⟩)
      · dsimp only
        rv_fact
      rw [stopAt, List.length_drop, word, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_sub_cancel' fit]

/-- The loop returns the answer. -/
theorem pushLoop {pc stop : Word} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 208#64, 208))
    (script : ScriptAt p (r 10) bytes m) (place : ScriptPlaced (r 10) s bytes.length m)
    (stop_ : stop = s + BitVec.ofNat 64 bytes.length) {t : State} (limit : bytes.length < 2 ^ 30)
    (short : rest.length ≤ bytes.length) (now : PushLoop p lib cell r bytes stop m rest t) :
    Leads p lib t (PushBack r bytes m pc) := by
  generalize size : rest.length = n at short
  induction n using Nat.strong_induction_on generalizing rest t with
  | _ n ih =>
    refine (pushRound (pc := pc) link stack script place stop_ limit (size ▸ short) now).bind ?_
    rintro t (done | ⟨tail, less, now⟩)
    · exact .done done
    · exact ih tail.length (size ▸ less) now rfl (by omega)

end BtcLean.Impl.ISA.RV64.Chain
