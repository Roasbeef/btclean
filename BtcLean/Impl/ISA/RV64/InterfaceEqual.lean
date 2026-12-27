import BtcLean.Impl.ISA.InterfaceImages
import BtcLean.Impl.ISA.RV64.BufferStage
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.TaprootImages

/-!
  # The comparison of two errors on RV64

  verifyTaprootLeafCommitment compares its error with two errors that errors.New
  made. The Go compiler calls runtime.ifaceeq if both interfaces have the same
  type. For a pointer type the function compares the two data words.

  Checked claims:
  * For two errors from errors.New the linked code returns whether the two
    pointers are equal. It needs no other function.
-/

namespace BtcLean.Impl.ISA.RV64.InterfaceEqual

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (readText)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64InterfaceEqualBase

/-- The frame of the function and its three argument slots. -/
abbrev layout : Layout := ⟨48, 24⟩

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The function reads the type from the interface table and compares the pointers. -/
theorem code_run (b : On [] cost s.mem)
    (code : Linked p I start (here, btcdRV64InterfaceEqual))
    (table : Constant p I start (btcdRV64ErrorStringITabBase, btcdRV64ErrorStringITab))
    (type : Constant p I start (btcdRV64ErrorStringPointerTypeBase,
      btcdRV64ErrorStringPointerType))
    (even : link &&& ~~~1 = link) (run : Runs here (sp + word 48) g s) (back : s.regs 1 = link)
    (arg : s.regs 10 = btcdRV64ErrorStringITabBase) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧ On [(0, 8, link)] cost u.mem ∧
      u.regs 10 = if s.regs 11 = s.regs 12 then 1 else 0 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 48 48 back
  have kind : readLE _ (btcdRV64ErrorStringITabBase + 8) 8 =
      btcdRV64ErrorStringPointerTypeBase :=
    (readText (by decide +kernel) (table.now b.kept.frame) 8 8 (by decide +kernel)).trans
      (by decide +kernel)
  have equal : readLE _ (btcdRV64ErrorStringPointerTypeBase + 24) 8 = 0x5cce88 :=
    (readText (by decide +kernel) (type.now b.kept.frame) 24 8 (by decide +kernel)).trans
      (by decide +kernel)
  have flag : readLE _ (btcdRV64ErrorStringPointerTypeBase + 20) 1 = 0x29 :=
    (readText (by decide +kernel) (type.now b.kept.frame) 20 1 (by decide +kernel)).trans
      (by decide +kernel)
  have slot := table.1.field 8 8 (by decide)
  have func := type.1.field 24 8 (by decide)
  have byte := type.1.field 20 1 (by decide)
  rv_step text run [arg]
  rw [ite_eq_right (by decide)]
  refine from_pc (a := here + 40#64) rfl ?_
  rv_step text run [arg, kind, equal]
  refine ⟨⟨by decide, slot⟩, ⟨by decide, func⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  refine from_pc (a := here + 50#64) rfl ?_
  rv_step text run [arg, kind, flag]
  refine ⟨⟨by decide, byte⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  refine from_pc (a := here + 62#64) rfl ?_
  have ⟨saved, access⟩ := b.kept.saved (link := link) (.head _)
  rv_step text run [saved, even]
  refine ⟨access, ⟨rfl, rfl, run.thread⟩, b, ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl⟩
  constructor
  · intro low
    have none : s.regs 11 - s.regs 12 = 0 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp low)
    exact BitVec.sub_eq_iff_eq_add.mp none |>.trans (BitVec.zero_add _)
  intro same
  simp [same]

/-- Every run from the entry returns 1 for equal pointers and 0 for other pointers. -/
theorem equal_run (enter : GoEnter p H depth 32 here btcdRV64InterfaceEqual I start s)
    (code : Linked p I start (here, btcdRV64InterfaceEqual)) (deep : 48 ≤ depth)
    (table : Constant p I start (btcdRV64ErrorStringITabBase, btcdRV64ErrorStringITab))
    (type : Constant p I start (btcdRV64ErrorStringPointerTypeBase,
      btcdRV64ErrorStringPointerType))
    (arg : s.regs 10 = btcdRV64ErrorStringITabBase) :
    CheckedArrives p s fun t => Back s t ∧
      t.regs 10 &&& 0xff = (if s.regs 11 = s.regs 12 then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] 0 s.mem t.mem := by
  obtain ⟨sp, -, run, b, close⟩ := Stage.place (L := layout) (d := depth - 48) (rs := []) enter
    (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  obtain ⟨t, path, back, b, answer⟩ := code_run b code table type enter.even run rfl arg
  have ⟨done, effect⟩ := close b back
  refine ⟨t, path, done, ?_, effect⟩
  rw [answer]
  split <;> decide

end BtcLean.Impl.ISA.RV64.InterfaceEqual
