import BtcLean.Impl.ISA.X86.PayToHashRestoreAny
import BtcLean.Impl.ISA.X86.WitnessStartSite

/-!
  # The new stack in verifyWitnessProgram on x86-64

  Checked claim: the call of SetStack replaces the main stack by the first items
  of the witness.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Copied Engine Image engineWrites movedWords setWrites set_all
  texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Site}
  {sp g link vm main wit cap : Word} {depth d count n cost : Nat} {I : Word → Prop}
  {start first m : Memory} {s : State} {v : Setup}

/-- SetStack puts the items of the witness on the main stack. -/
theorem stacked (site : c = short ∨ c = long) (image : Image p I start)
    (needs : StackNeeds p lib H d I start)
    (b : Stage p H layout (engineWrites vm main) sp g depth I start first
      (spilled vm wit cap link count) cost m)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main (v.fields main))
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth)
    (at_ : Enters btcdAMD64SetStackBase (here + word c.filled) sp g m s)
    (args : s.regs 0 = vm + 288 ∧ s.regs 3 = wit ∧ s.regs 1 = word n)
    (few : n ≤ 1000) (items : v.items ≤ 1000)
    (copy : Source p H ⟨sp, depth, layout.top⟩ m wit (24 * n))
    (engine : Clear (movedWords vm) wit (24 * n))
    (table : DisjointRead main (24 * 1003) wit (24 * n))
    (rich : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Runs (here + word c.filled) sp g u ∧
      Stage p H layout (engineWrites vm main) sp g depth I start first
        (spilled vm wit cap link count) (cost + H.charge 24) u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with items := n } : Setup).fields main) ∧
      ∀ x, x < n → Copied u.mem m main wit x) s := by
  have set := image.code (PayToHash.Set.here, btcdAMD64SetStack) (by simp [texts])
  have drop := image.code (PayToHash.Drop.here, btcdAMD64DropN) (by simp [texts])
  obtain ⟨k, eq⟩ : ∃ k, depth = 8 + k := ⟨depth - 8, by omega⟩
  have inner : 8 + k ≤ depth := by omega
  have tall : 40 ≤ 8 + layout.top := by decide
  have inside := e.enter b.kept at_ inner tall
  have hidden := at_.hidden b.kept.frame (by omega)
  have left := b.effect.grown.room
  have more := hidden.grown.room
  refine (set_all (size := 24 * 1003) (cap := 1003) (old := v.items)
    (at_.enter b.kept.frame set inner tall (by rcases site with rfl | rfl <;> decide)) set drop
    needs image.opcodes (by omega) args.1 args.2.1 args.2.2 {
      items := inside.items (by field_mem) (by field_mem) (by decide)
      table := inside.table
      wide := ⟨by omega, by omega⟩
      source := b.kept.passes at_ inner tall copy
      engine := inside.apart
      far := ⟨engine _ (.tail _ (.tail _ (.tail _ (.head _)))), table⟩ }
    (field% inside 296 8 (word v.items)) (by omega) (by omega) (by omega)).bind
    fun u ⟨back, count, copies, effect⟩ => ?_
  change Served p lib _ u
  have same := ((b.rebase.turn (b.kept.entered at_ (by omega))).far copy fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact engine r mem
    obtain rfl := List.mem_singleton.mp mem
    exact table).2
  have ⟨effect, c⟩ := b.settle at_ (by omega) effect (fun q mem => ?_) (fun q mem => ?_)
    (of_decide_eq_true rfl) (by decide)
  · have e := e.resized (n := 32) (F := ({ v with items := n } : Setup).fields main) b.kept effect
      count (by decide) rfl rfl
    exact .done ⟨at_.back back, c, e, fun x lt => Copied.from same (by omega) (copies x lt)⟩
  · simp only [setWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(vm + 296, 8), by simp, .refl _⟩
    exact ⟨(main, 24 * 1003), by simp, .refl _⟩
  simp only [setWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact e.part 296 8 (by decide)
  exact e.table

end BtcLean.Impl.ISA.X86.WitnessStart
