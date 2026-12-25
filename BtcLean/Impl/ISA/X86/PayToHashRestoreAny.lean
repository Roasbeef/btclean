import BtcLean.Impl.ISA.X86.PayToHashRestore
import BtcLean.Impl.ISA.X86.PayToHashSetNone

/-!
  # Step puts the saved stack back on x86-64

  After the output script of a P2SH input Step replaces the main stack by the
  saved one, without its top item. The redeem script may need no argument, and
  then the check of the output script left an empty stack.

  Checked claim: Step replaces a stack of any depth.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (StackNeeds)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {l : Fields}
  {sp g vm main old : Word} {depth d n cost : Nat} {I : Word → Prop} {start first m : Memory}
  {s : State} {v : View}

/-- Step replaces the main stack by the saved one, without its top item. -/
theorem restore_run (F : Held L vm l) (image : Image p I start) (needs : StackNeeds p lib H d I start)
    (b : Stage p H L (engineWrites vm main) sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main (v.fields main))
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth)
    (at_ : Enters btcdAMD64SetStackBase (here + 997) sp g m s)
    (args : s.regs 0 = vm + 288 ∧ s.regs 3 = old ∧ s.regs 1 = word n)
    (few : n ≤ 1000) (items : v.items ≤ 1000)
    (copy : Source p H ⟨sp, depth, L.top⟩ m old (24 * n))
    (engine : Clear (movedWords vm) old (24 * n)) (table : DisjointRead main (24 * 1003) old
      (24 * n)) (heap : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Runs (here + 1220) sp g u ∧ u.regs 2 = vm ∧
      Stage p H L (engineWrites vm main) sp g depth I start first l (cost + H.charge 24) u.mem ∧
      Engine p H ⟨sp, depth, L.top⟩ I u.mem vm main (({ v with items := n } : View).fields main) ∧
      ∀ x, x < n → Copied u.mem m main old x) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have set := image.code (Set.here, btcdAMD64SetStack) (by simp [texts])
  have drop := image.code (Drop.here, btcdAMD64DropN) (by simp [texts])
  obtain ⟨k, eq⟩ : ∃ k, depth = 8 + k := ⟨depth - 8, by omega⟩
  have inner : 8 + k ≤ depth := by omega
  have tall : 40 ≤ 8 + L.top := by have := F.top; omega
  have inside := e.enter b.kept at_ inner tall
  have hidden := at_.hidden b.kept.frame (by omega)
  have left := b.effect.grown.room
  have more := hidden.grown.room
  refine (set_all (size := 24 * 1003) (cap := 1003) (old := v.items)
    (at_.enter b.kept.frame set inner tall (by decide)) set drop needs image.opcodes (by omega)
    args.1 args.2.1 args.2.2 {
      items := inside.items (by field_mem) (by field_mem) (by decide)
      table := inside.table
      wide := ⟨by omega, by omega⟩
      source := b.kept.passes at_ inner tall copy
      engine := inside.apart
      far := ⟨engine _ (.tail _ (.tail _ (.tail _ (.head _)))), table⟩ }
    (field% inside 296 8 (word v.items)) (by omega) (by omega) (by omega)).bind
    fun u ⟨back, count, copies, effect⟩ => ?_
  have same := ((b.rebase.turn (b.kept.entered at_ (by omega))).far copy fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact engine r mem
    obtain rfl := List.mem_singleton.mp mem
    exact table).2
  have ⟨effect, c⟩ := b.settle at_ (by omega) effect (fun q mem => ?_) (fun q mem => ?_)
    (F.away (by decide)) (F.under (by decide))
  · have e := e.resized (n := 32) (F := ({ v with items := n } : View).fields main) b.kept effect
      count (F.under (by decide)) rfl rfl
    refine .block (resume F c code user (at_.back back)) fun w ⟨run, r2, mem⟩ => ?_
    refine .done ?_
    rw [mem]
    exact ⟨run, r2, c, e, fun x lt => Copied.from same (by omega) (copies x lt)⟩
  · simp only [setWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(vm + 296, 8), by simp, .refl _⟩
    exact ⟨(main, 24 * 1003), by simp, .refl _⟩
  simp only [setWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact e.part 296 8 (by decide)
  exact e.table

end BtcLean.Impl.ISA.X86.PayToHash.Tail
