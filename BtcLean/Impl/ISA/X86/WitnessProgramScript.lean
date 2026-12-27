import BtcLean.Impl.ISA.X86.WitnessProgramDigest
import BtcLean.Impl.ISA.X86.WitnessProgramRun

/-!
  # VerifyWitnessProgram for a script hash on x86-64

  A program of 32 bytes is the hash of a script. The last witness item is
  that script, and the others are its first stack.

  Checked claims:
  * From its entry to its return the function has the result of the
    reference rule for a script hash.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ItemsFit)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (EvalRuns)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src q : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n cost cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {code : List UInt8} {items : List (List UInt8)}
  {result : Except ScriptError (List (List UInt8))}

/-- The verdict for a script hash. The first of `items` is the script, and
the others have the result `result` under it. -/
def scriptRule (hash : List UInt8) (items : List (List UInt8))
    (result : Except ScriptError (List (List UInt8))) : Except SpendError Unit :=
  match items with
  | [] => .error .witnessProgramWitnessEmpty
  | code :: items =>
    if Sha256.sha256 code = hash then itemsRule items result else .error .witnessProgramMismatch

/-- The last row is the first item. -/
private theorem last_item (count : rows.length = n + 1) (last : n < rows.length) :
    stackItems rows = rows[n].bytes :: stackItems (rows.take n) := by
  have split : rows = rows.take n ++ [rows[n]] := by
    rw [List.take_append_getElem, List.take_of_length_le (by omega)]
  refine (congrArg stackItems split).trans ?_
  rw [stackItems, List.map_append, List.reverse_append]
  rfl

/-- The script runs on the other items. -/
private theorem runScript (world : ProgramSetting p H lib S base start fs C)
    (runs : ItemsFit items → EvalRuns p H lib S base fs C.flags C.checker 1 code items cost result)
    (small : code.length ≤ 4000000) (input : RowsInput H p.readable S base src rows)
    (same : stackItems rows = items)
    (at_ : DigestSite C fs src (rows.length + 1) (programEntry + 954) u)
    (script : HeapScript u.mem (C.sp + 112#64) q cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + stackUnits rows)
      u.mem C.building (scriptBlocks q cap))
    (next : ∀ v, ProgramDone p H S base start fs C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have cell {v : Word × Nat × Word} (mem : v ∈ C.cells) :
      readLE u.mem (C.sp + v.1) v.2.1 = v.2.2 := h.cells v (List.mem_cons_of_mem _ mem)
  have checker := cell (v := (40#64, 8, C.checker)) (by simp [ProgramCall.cells])
  have flags := cell (v := (52#64, 4, C.flags)) (by simp [ProgramCall.cells])
  obtain ⟨⟨pc, tls, df, top, frame⟩, count, status, items_⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, kept, r7, r6, r2, r1, r8, r9, keep, pushed⟩ := digestCall
    (f := f) (fs := fsV) linked fixed.room top frame count checker flags
  rw [status] at pushed
  have gap : ∀ o ∈ [((18446744073709551592#64 : Word), 24)], ∀ z ∈ cellSlots C.building,
      SlotsApart o z := by
    simp only [ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have script1 := FrameState.keepScript h fixed script keep (by decide) (by decide)
  have h1 := (h.store (rs := []) (os := [(18446744073709551592#64, 24)]) fixed keep (by simp)
    (by decide) gap building_clear.fits).forget (news := C.cells)
      fun v mem => List.mem_cons_of_mem _ mem
  refine .code path (runWitness (back := programEntry + 1003) world runs input same small
    (by decide) script1 h1 pcT tlsT (path.direction.trans df) topT (r7.trans items_) r6 r2 r1 r8 r9
    (by simpa only [Cells, List.forall_mem_cons] using pushed)
    fun v site value code script h => ?_)
  have kept' := calleeSaved_all.mp site.kept
  exact programReturn world site.pc site.tls site.direction site.top
    (kept'.2.1.trans ((calleeSaved_all.mp kept).2.1.trans frame)) value (by
      cases itemsRule items result <;> rfl) script h code next

/-- For a program of 32 bytes the function has the result of the reference
rule. -/
theorem programScriptHash (world : ProgramSetting p H lib S base u.mem fs C)
    (cover : lib.Covers (CoreSha.library p)) (size : C.hash.length = 32)
    (runs : ∀ code rest, items = code :: rest → Sha256.sha256 code = C.hash →
      ItemsFit rest → EvalRuns p H lib S base fs C.flags C.checker 1 code rest cost result)
    (input : WitnessInput p H S base vec src rows) (same : stackItems rows = items)
    (entry : ProgramEntry p H S base fs C vec mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ProgramDone p H S base u.mem fs C mine k
      (spendValue (scriptRule C.hash items result))
      (spendStatus (scriptRule C.hash items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  refine programStart world input entry fun v site kind script h => ?_
  rw [ite_eq_left size] at site
  generalize u.mem = start at *
  obtain none | ⟨n, count⟩ : rows.length = 0 ∨ ∃ n, rows.length = n + 1 := by
    cases h : rows.length with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨n, rfl⟩
  · obtain rfl := List.length_eq_zero_iff.mp none
    obtain rfl : items = [] := same.symm
    have linked := world.linked.work fixed.ses h.work
    obtain ⟨pcU, r, f, m, fsV⟩ := v
    obtain ⟨pc, tls, df, top, frame⟩ := site
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, bad⟩ := badEmpty (f := f) (fs := fsV) linked fixed.room frame kind.status
      world.errSome (kind.count.trans (by simp [word])) world.stored
    refine .code path (programFail world bad (path.direction.trans df) top frame (by decide)
      (h.fewer.fewer (j := cost) |>.forget fun v mem => List.mem_cons_of_mem _ mem) next)
  · have last : n < rows.length := by omega
    have length : (rows.take n).length = n := by
      rw [List.length_take]
      omega
    have items_ := last_item count last
    rw [same] at items_
    rw [items_, scriptRule] at next
    have h := (Nat.exists_eq_add_of_le (stackUnits_item last)).elim fun spare eq =>
      FrameState.fewer (k := k + cost + (stackUnits (rows.take n) + units rows[n].bytes.length))
        (j := spare) (by rwa [Nat.add_assoc, ← eq])
    rw [← Nat.add_assoc] at h
    refine programCopy world input.items last count kind site script h fun v q cap done temp h =>
      programDigest world cover size done temp h fun v d at_ script h => ?_
    by_cases match_ : Sha256.sha256 rows[n].bytes = C.hash
    · rw [ite_eq_left match_] at at_ next
      exact runScript world (runs _ _ items_ match_) (input.items.now h.work last).small
        (input.items.take n) rfl (by rw [length, ← count]; exact at_) script
        h next
    · rw [ite_eq_right match_] at at_ next
      exact programMismatch world at_.site at_.status script
        (h.fewer |>.fewer (j := cost) |>.forget fun v mem =>
          List.mem_cons_of_mem _ mem) next

end BtcLean.Impl.ISA.X86.Witness
