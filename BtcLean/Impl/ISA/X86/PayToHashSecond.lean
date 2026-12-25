import BtcLean.Impl.ISA.X86.PayToHashAppend
import BtcLean.Impl.ISA.X86.PayToHashCheckRun
import BtcLean.Impl.ISA.X86.PayToHashFirst
import BtcLean.Impl.ISA.X86.PayToHashParse
import BtcLean.Impl.ISA.X86.PayToHashSetRun

/-!
  # The end of the locking script in Step on x86-64

  Checked claims:
  * After the last opcode of the locking script, Step removes the Boolean from
    the stack and tests it.
  * If it is true, Step restores the saved stack without the redeem script and
    starts this script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {L : Layout} {l : Fields} {sp g vm main bp ra data len room ptr cap : Word}
  {depth d fee n cost i : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {v : View} {rs : List (Word × Nat)} {bit : Bool}

/-- Step has the top item removed and tested. -/
theorem judge_run (F : Held L vm l) (image : Image p I start) (calls : Calls p lib H d fee)
    (b : Stage p H L rs sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs) (deep : 232 + d ≤ depth) (run : Runs (here + 453) sp g s)
    (index : v.index = 1) (count : v.count = 2) (clean : v.flags.getLsbD 5 = false)
    (plain : v.program = 0)
    (items : v.items = n + 1) (few : n < 1000)
    (top : ItemAt p H ⟨sp, depth, L.top⟩ vm s.mem (main + word (24 * n)) ptr cap
      (Bool.item bit)) (far : Clear (movedWords vm) ptr (Bool.item bit).length)
    (heap : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Runs (here + 655) sp g u ∧
      u.regs 0 = (if bit then 0 else btcdAMD64ErrorITabBase) ∧
      Stage p H L rs sp g depth I start first l (cost + H.charge 24)
        u.mem ∧
      Engine p H ⟨sp, depth, L.top⟩ I u.mem vm main (({ v with
        ordinal := 0, counted := 0, index := 2, items := n } : View).fields main)) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have check := image.code (Check.here, btcdAMD64CheckErrorCondition) (by simp [texts])
  have inner : 8 + (224 + d) ≤ depth := by omega
  have tall : 24 ≤ 8 + L.top := by have := F.top; omega
  have base : Stage p H L (movedWords vm) sp g depth I start s.mem l 0
      s.mem := ⟨b.kept, .refl⟩
  refine .block (judge F base e (fun _ mem => mem) code user (by omega) run index)
    fun t ⟨m, c, e, at_, t0, t3⟩ => ?_
  have hidden := at_.hidden c.kept.frame (by omega)
  have top := top.past c (moved_clear (e.apart.flip.field (24 * n) 24 (by omega))) far
  have b := b.join (c.widen mine)
  have left := b.effect.grown.room
  have now := hidden.grown.room
  have inside := e.enter b.kept at_ inner tall
  have size : readLE t.mem (vm + 296) 8 = word (n + 1) :=
    (field% inside 296 8 (word v.items)).trans (by rw [items])
  refine (check_run (main := main) (n := n) (final := false) (cap := 1003) (at_.enter b.kept.frame
    check inner tall (by decide)) calls image le_rfl t0 t3 {
      engine := inside.whole
      taproot := field% inside 424 8 (0)
      witness := (field% inside 392 8 (v.program)).trans plain
      over := by
        rw [(field% inside 136 8 (v.count)).trans count, field% inside 152 8 (2)]
      clean := by
        simpa using (congrArg (·.getLsbD 5) (inside.holds (0, 4, v.flags) (.head _))).trans clean
      count := size
      small := by omega }
    (inside.items (by field_mem) (by field_mem) (by omega))
    (top.enter b.kept at_ inner tall) (by omega)).bind fun u ⟨back, u0, count, effect⟩ => ?_
  have b0 := b
  have ⟨effect, b⟩ := b.settle at_ (by omega) effect (fun q mem => ?_) (fun q mem => ?_)
    (F.away (by decide)) (F.under (by decide))
  · have e := e.resized (n := 16) (F := ({ v with
        ordinal := 0, counted := 0, index := 2, items := n } : View).fields main) b0.kept
      (effect.mono fun q mem => ⟨q, ?_, .refl q⟩) count (F.under (by decide)) rfl rfl
    · exact .done ⟨at_.back back, u0, by simpa using b, e⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at *
    tauto
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨(vm + 296, 8), mine _ (by simp), .refl _⟩
  obtain rfl := List.mem_singleton.mp mem
  exact e.part 296 8 (by decide)

end BtcLean.Impl.ISA.X86.PayToHash.Tail
