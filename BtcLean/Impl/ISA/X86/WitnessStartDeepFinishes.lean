import BtcLean.Impl.ISA.X86.WitnessStartDeepEnds
import BtcLean.Impl.ISA.X86.WitnessStartFinishes

/-!
  # From a parsed script to the return, for any number of items on x86-64

  This is the end of verifyWitnessProgram for a witness script whose stack may not fit in the
  table of the main stack.

  Checked claim: `deep_finishes`: the function returns an error exactly if an item is too long.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Calls Engine Image RowPrice longWrites)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main wit cap text room : Word}
  {depth d fee len rate : Nat} {I : Word → Prop} {start : Memory} {s : State} {v : Setup}
  {items front rest : List Item}

/-- What the function takes from the heap after the script parses, for `n` items. A row of a new
table costs at most `rate`. -/
abbrev deepCost (H : GoHeap) (rate n : Nat) : Nat :=
  H.charge 96 + (H.charge 24 + 3 * n * rate) + (H.charge (24 * n) + H.charge 24)

/-- From the return of checkScriptParses to the return of the function. The header of the stack is
no input. -/
theorem deep_finishes (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start) (needs : StackNeeds p lib H d I start)
    (grows : GrowsRows p lib H d) (price : RowPrice H rate)
    (b : Stage p H layout (v.writes vm main) sp g depth I start s.mem
      (long.slice text room len (spilled vm wit cap link items.length)) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word long.parsed) sp g s) (r0 : s.regs 0 = 0) (some' : v.data ≠ 0)
    (space : (v.count = 2 ∧ v.limit = 2) ∨ (v.count < v.limit ∧ v.limit < 2 ^ 31))
    (lined : v.list.toNat % 8 = 0) (free : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (old : Span (Seen p I) v.list (24 * v.count))
    (witness : Witnessed p I s.mem wit items) (split : items = front ++ rest)
    (less : front.length = long.less) (small : rest.length < 2 ^ 29) (short : v.items ≤ 1000)
    (rich : deepCost H rate rest.length ≤ H.room s.mem) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout ((vm + 288, 24) :: v.writes vm main) sp g depth I start s.mem
        [(384, 8, link)] (deepCost H rate rest.length) t.mem ∧
      ((t.regs 0 = 0 ∧ ∀ x ∈ rest, x.bytes.length ≤ 520) ∨
        (t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length))) s := by
  have size : items.length = long.less + rest.length := by rw [split, List.length_append, less]
  unfold deepCost at rich ⊢
  refine (listed (.inr rfl) image code calls.grows b e (by omega) run r0 space lined free
    (input_apart b.kept e old).1 (by omega) (by omega)).bind
    fun t ⟨m1, new, limit, b1, e1, at1, args, _, _⟩ => ?_
  change Served p lib _ t
  rw [size, Nat.add_sub_cancel_left] at args
  have low : Witnessed p I s.mem wit rest := (split ▸ witness).below
  have keep : ∀ x, I x → I x ∧ m1 x = s.mem x := fun x mem =>
    ⟨mem, (b1.kept.frame.same x mem).trans (b.kept.frame.same x mem).symm⟩
  have low1 := low.kept keep
  obtain ⟨copy, clear⟩ := input_apart b1.kept e1 low1.table
  have left1 := b1.effect.grown.room
  have header1 := header.after b1.effect.grown
  have far : Clear (longWrites vm main) wit (24 * rest.length) := fun r mem => by
    simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fun i lt => header1.apart _ (low1.table.2 i lt).2
    · exact clear _ (List.mem_append_right _ (.head _))
  have b2 : Stage p H layout ((vm + 288, 24) :: v.writes vm main) sp g depth I start s.mem
      (spilled vm wit cap link items.length) (H.charge 96) m1 := b1.widen fun _ => .tail _
  refine (fills_long (old := v.items) (E := [(384, 8, 0), (392, 8, v.data)]) image needs grows
    price b2 (e1.forget fun q mem => ?_) (by simp) header1
    ⟨e1.holds (288, 8, main) (by field_mem), e1.holds (296, 8, word v.items) (by field_mem),
      e1.holds (304, 8, word 1003) (by field_mem)⟩ (fun r mem => ?_) (of_decide_eq_true rfl) deep
    (by decide) at1 args small short copy far (by omega)).bind
    fun u ⟨run2, b3, e2, table, limit', filled⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> field_mem
  · simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .head _
    · exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))
  change Served p lib _ u
  have left2 := b3.effect.grown.room
  have own : Source p H ⟨sp, depth, layout.top⟩ u.mem table (24 * rest.length) := by
    have room := filled.room.1
    rcases filled.place with ⟨rfl, rfl⟩ | new
    · exact PayToHash.source_front (.owned e2.table) (by omega)
    · exact PayToHash.source_front (.owned (new.owned b1.kept.frame)) (by omega)
  have mid : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have low : vm + 288 + 0 = vm + 288 := BitVec.add_zero _
  have fields := filled.header
  unfold RV64.NewEngine.SliceAt at fields
  rw [low, mid] at fields
  refine .block (deep_reads b3.kept (by field_mem) e2 ⟨.head _, .tail _ (.head _)⟩ code image.user
    (by omega) run2 some') fun x ⟨at2, x0⟩ => ?_
  have k3 := (b3.kept.forget (l' := [(384, 8, link)]) fun q one => by
    rw [List.mem_singleton.mp one]
    field_mem).rebase
  refine (deep_sized image code calls error k3
    (.owned (header.after b3.effect.grown)) ⟨fields.1, fields.2.1⟩ own (by omega) canonical
    at2 x0 small (rows_copied low1.rows filled.copies)
    (fun x mem => lt_of_le_of_lt (low1.bytes x mem).2.2.1 (low1.bytes x mem).2.2.2)
    (by omega)).mono fun w ⟨run3, k4, out⟩ => ⟨run3, (b3.turn k4).weaken (by omega), out⟩

end BtcLean.Impl.ISA.X86.WitnessStart
