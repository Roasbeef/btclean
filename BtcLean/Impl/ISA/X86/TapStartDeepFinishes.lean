import BtcLean.Impl.ISA.X86.TapStartFinishes
import BtcLean.Impl.ISA.X86.WitnessStartDeepEnds

/-!
  # verifyWitnessProgram refuses a tapscript with more than 1,000 inputs on x86-64

  Checked claim: `tap_refuses`: after the leaf hash of a tapscript that starts with more than
  1,000 items, the function returns an error. Before this it puts the items on the main stack,
  and the table of this stack may move.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Loop (Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapData)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Image RowPrice engineWrites longWrites)
open BtcLean.Impl.ISA.X86.WitnessTree (entered leafed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap data room o budget a b c : Word}
  {depth d fee cost k len rate : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {v : Setup} {items front rest : List Item} {rs : List (Word × Nat)}

/-- What the function takes from the heap for the list of scripts, for the `n` items on the main
stack and for the error. A row of a new table costs at most `rate`. -/
abbrev crowdCost (H : GoHeap) (rate n : Nat) : Nat :=
  H.charge 96 + (H.charge 24 + 3 * n * rate) + H.charge 24

/-- From the return of tapLeafHash to the error. The header of the stack is no input. -/
theorem tap_refuses (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (calls : PayToHash.Calls p lib H d fee) (error : ErrorCode p lib H d I start)
    (needs : StackNeeds p lib H d I start) (grows : GrowsRows p lib H d) (price : RowPrice H rate)
    (b0 : Stage p H layout rs sp g depth I start first
      (leafed data (word len) room k (entered link vm wit cap)) cost s.mem)
    (sub : ∀ r ∈ (vm + 288, 24) :: engineWrites vm main, r ∈ rs)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.tapFields main o))
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 first)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I o 72 s.mem)
    (free : ∀ i, i < 72 → ¬H.live first (o + word i)) (apart : DisjointRead vm 440 o 72)
    (made : TapData s.mem o budget a b c)
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 3472) sp g s) (some' : v.data ≠ 0)
    (list : v.limit = 2 ∧ v.count = 2) (old : Span (Seen p I) v.list 48)
    (witness : Witnessed p I start wit items) (split : items = front ++ rest)
    (less : k - 2 = rest.length) (many : 1000 < rest.length ∧ rest.length < 2 ^ 29)
    (short : v.items ≤ 1000) (rich : cost + crowdCost H rate rest.length ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout rs sp g depth I start first [(384, 8, link)]
        (cost + crowdCost H rate rest.length) t.mem ∧ t.regs 0 ≠ 0) s := by
  unfold crowdCost at rich ⊢
  refine .block (leaves b0 e own free apart made code image.user (by omega) run list.1 list.2)
    fun t0 ⟨m0, b1, e1, own1, _, _, at0, r0, size, type⟩ => ?_
  have left0 := b1.effect.grown.room
  refine (tapListed image code calls.grows ⟨b1.kept, .refl⟩ e1 (by omega) at0 r0 size type
    (input_apart b1.kept e1 old).1 (by omega)).bind
    fun t1 ⟨m1, new, b2, e2, at1, args, _, _, _⟩ => ?_
  change Served p lib _ t1
  rw [less] at args
  have low1 := (split ▸ witness).below.kept fun x mem => ⟨mem, b2.kept.frame.same x mem⟩
  obtain ⟨copy, clear⟩ := input_apart b2.kept e2 low1.table
  have both := b1.join (b2.widen fun r mem => sub r (.tail _ mem))
  have left1 := both.effect.grown.room
  have header1 := header.after both.effect.grown
  have far : Clear (longWrites vm main) wit (24 * rest.length) := fun r mem => by
    simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fun i lt => header1.apart _ (low1.table.2 i lt).2
    · exact clear _ (List.mem_append_right _ (.head _))
  refine (fills_long (old := v.items) (E := [(384, 8, 1), (392, 8, v.data)]) image needs grows
    price both (e2.forget fun q mem => ?_) (by simp) header1
    ⟨e2.holds (288, 8, main) (by field_mem), e2.holds (296, 8, word v.items) (by field_mem),
      e2.holds (304, 8, word 1003) (by field_mem)⟩ (fun r mem => ?_) (of_decide_eq_true rfl) deep
    (by decide) at1 args many.2 short copy far (by omega)).bind
    fun u ⟨run2, b3, e3, table, limit', filled⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> field_mem
  · simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact sub _ (.head _)
    · exact sub _ (.tail _ (List.mem_append_right _ (.head _)))
  change Served p lib _ u
  have left2 := b3.effect.grown.room
  exact (deep_fails b3.kept ⟨by field_mem, by field_mem⟩ e3 ⟨.head _, .tail _ (.head _)⟩ filled code
    image.user error (by omega) canonical run2 some' many (by omega)).mono
    fun t ⟨run3, bad, k3⟩ => ⟨run3, (b3.turn k3).weaken (by omega), bad⟩

end BtcLean.Impl.ISA.X86.WitnessStart
