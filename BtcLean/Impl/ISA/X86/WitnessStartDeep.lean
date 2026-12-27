import BtcLean.Impl.ISA.X86.PayToHashSetLongRun
import BtcLean.Impl.ISA.X86.WitnessStartStacked

/-!
  # The new stack of verifyWitnessProgram for any number of items on x86-64

  If the witness has more items than the table of the main stack has rows, SetStack moves
  the table.

  Checked claim: the call of SetStack replaces the main stack by the first items of the
  witness. The other words of the engine stay the same.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Copied Engine Filled Image RowPrice Tabled
  area_enter longWrites set_long tables texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main wit ret : Word}
  {depth d n cost rate old : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {rs : List (Word × Nat)} {l E : Fields}

/-- SetStack puts the items of the witness on the main stack, however many they are. The function
returns to `ret`, and its frame has the known words `l`. The engine has the known fields `E`, which
do not include the header of the stack. -/
theorem fills_long (image : Image p I start) (needs : StackNeeds p lib H d I start)
    (grows : GrowsRows p lib H d) (price : RowPrice H rate)
    (b : Stage p H layout rs sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main E)
    (free : ∀ q ∈ E, q.1 + q.2.1 ≤ 288 ∨ 312 ≤ q.1)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 m)
    (words : readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = word old ∧
      readLE m (vm + 304) 8 = word 1003)
    (mine : ∀ r ∈ longWrites vm main, r ∈ rs) (away : Avoid l [(0, 32)] layout.top)
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (at_ : Enters btcdAMD64SetStackBase ret sp g m s)
    (args : s.regs 0 = vm + 288 ∧ s.regs 3 = wit ∧ s.regs 1 = word n)
    (small : n < 2 ^ 29) (items : old ≤ 1000)
    (copy : Source p H ⟨sp, depth, layout.top⟩ m wit (24 * n))
    (far : Clear (longWrites vm main) wit (24 * n))
    (rich : cost + (H.charge 24 + 3 * n * rate) ≤ H.room first) :
    Served p lib (fun u => Runs ret sp g u ∧
      Stage p H layout rs sp g depth I start first l (cost + (H.charge 24 + 3 * n * rate)) u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main E ∧
      ∃ table cap, Filled p H vm main wit n m table cap u.mem) s := by
  have set := image.code (PayToHash.Set.here, btcdAMD64SetStack) (by simp [texts])
  have drop := image.code (PayToHash.Drop.here, btcdAMD64DropN) (by simp [texts])
  have body := image.code (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice) (by simp [texts])
  have type := image.data (GoElement.bytes.base, GoElement.bytes.image) (by simp [tables])
  obtain ⟨k, eq⟩ : ∃ k, depth = 8 + k := ⟨depth - 8, by omega⟩
  have inner : 8 + k ≤ depth := by omega
  have tall : 40 ≤ 8 + layout.top := by decide
  have inside := e.enter b.kept at_ inner tall
  have hidden := at_.hidden b.kept.frame (by omega)
  have entered := b.kept.rebase.entered at_ (by omega)
  have left := b.effect.grown.room
  have more := hidden.grown.room
  have low : vm + 288 + word 0 = vm + 288 := BitVec.add_zero _
  have mid : vm + 288 + word 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + word 16 = vm + 304 := BitVec.add_assoc _ _ _
  have same (off : Nat) (fits : off + 8 ≤ 24) :=
    entered.word (.owned (PayToHash.part_owned header off 8 fits))
  have one := same 0 (by decide)
  have two := same 8 (by decide)
  have three := same 16 (by decide)
  rw [low] at one
  rw [mid] at two
  rw [high] at three
  have own {o : Word} {z : Nat} (h : GoOwned p H ⟨sp, depth, layout.top⟩ I o z m) :
      GoOwned p H ⟨s.regs 4, k, 40⟩ I o z s.mem := by
    rw [← area_enter (depth := depth) (slots := layout.top) at_]
    exact (h.after entered.effect.grown).callee entered.frame inner tall
  have t : Tabled p H ⟨s.regs 4, k, 40⟩ I s.mem (longWrites vm main) vm main 1003 s.mem := {
    header := own header
    words := ⟨one.trans words.1, three.trans words.2.2⟩
    table := own e.table
    place := .inr (.tail _ (.head _))
    apart := (e.apart.field 288 24 (by decide)).flip
    large := le_rfl }
  refine (set_long (old := old) (at_.enter b.kept.frame set inner tall canonical) set drop needs
    image.opcodes grows body type price (by omega) args.1 args.2.1 args.2.2 t
    (b.kept.passes at_ inner tall copy) far small (two.trans words.2.1) (by omega)
    (by omega)).bind fun u ⟨back, ⟨table, cap, filled⟩, effect⟩ => ?_
  have ⟨effect, c⟩ := b.settle at_ (by omega) effect (fun q mem => ⟨q, mine q mem, .refl q⟩)
    (fun q mem => ?_) away (by decide)
  · refine .done ⟨at_.back back, c, e.after effect fun q mem r one => ?_, table, cap, {
      header := filled.header
      copies := fun x lt => ?_
      place := filled.place.imp_right fun new => ⟨new.1.before hidden.grown, new.2⟩
      room := filled.room }⟩
    · have fits := e.inside q mem
      simp only [longWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at one
      rcases one with rfl | rfl | rfl
      · exact PayToHash.fields_apart (a := vm) (i := 288) (k := 24) (by have := free q mem; omega)
          (by decide) (by omega)
      · exact e.apart.field _ _ fits
      have low := b.kept.clear (e.source q.1 q.2.1 fits) (sp, layout.frame) (.head _)
      exact fun i hi => (show 32 ≤ layout.frame by decide).trans (low i hi)
    · exact (filled.copies x lt).from
        (fun off n fits => entered.word (PayToHash.part_source copy off n fits)) (by omega)
  · simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact header
    · exact e.table

end BtcLean.Impl.ISA.X86.WitnessStart
