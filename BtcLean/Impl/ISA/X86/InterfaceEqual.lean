import BtcLean.Impl.ISA.InterfaceImages
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.LoopImageSteady

/-!
  # The comparison of two errors on x86-64

  verifyTaprootLeafCommitment compares its error with two errors that errors.New
  made. The Go compiler calls runtime.ifaceeq if both interfaces have the same
  type. For a pointer type the function compares the two data words.

  Checked claims:
  * For two errors from errors.New the linked code returns whether the two
    pointers are equal. It needs no other function.
-/

namespace BtcLean.Impl.ISA.X86.InterfaceEqual

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64InterfaceEqualBase

/-- The frame of the function and its three argument slots. -/
abbrev layout : Layout := ⟨48, 24⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word} {depth : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The function reads the type from the interface table and compares the pointers. -/
theorem code_run (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64InterfaceEqual)) (user : Canonical p)
    (table : Constant p I start (btcdAMD64ErrorStringITabBase, btcdAMD64ErrorStringITab))
    (type : Constant p I start (btcdAMD64ErrorStringPointerTypeBase,
      btcdAMD64ErrorStringPointerType))
    (canonical : link.toNat < 2 ^ 47) (run : Runs here (sp + word 48) g s)
    (arg : s.regs 0 = btcdAMD64ErrorStringITabBase) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 u.mem ∧
      u.regs 0 &&& 0xff = if s.regs 3 = s.regs 1 then 1 else 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 48 40 [(48, 8, link)]
  have kind : readLE _ (btcdAMD64ErrorStringITabBase + 8) 8 =
      btcdAMD64ErrorStringPointerTypeBase :=
    (readText (by decide +kernel) (table.now k.frame) 8 8 (by decide +kernel)).trans
      (by decide +kernel)
  have equal : readLE _ (btcdAMD64ErrorStringPointerTypeBase + 24) 8 = 0xb028f0 :=
    (readText (by decide +kernel) (type.now k.frame) 24 8 (by decide +kernel)).trans
      (by decide +kernel)
  have flag : readLE _ (btcdAMD64ErrorStringPointerTypeBase + 20) 1 = 0x29 :=
    (readText (by decide +kernel) (type.now k.frame) 20 1 (by decide +kernel)).trans
      (by decide +kernel)
  rw [arg, ite_eq_right (by decide)]
  have slot := user.read (table.1.field 8 8 (by decide))
  have func := user.read (type.1.field 24 8 (by decide))
  have byte := user.read (type.1.field 20 1 (by decide))
  go_step text run [arg, kind, equal]
  refine ⟨slot, func, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [arg, kind, flag]
  refine ⟨byte, ?_⟩
  rw [ite_eq_right (by decide)]
  have ret := k.holds (48, 8, link) (by field_mem)
  go_step text run [ret]
  refine ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, k, ?_⟩
  by_cases same : s.regs 3 = s.regs 1
  · rw [ite_eq_left same, ite_eq_left (by simp [same])]
    decide
  · rw [ite_eq_right same, ite_eq_right (by simpa using Ne.symm same)]
    decide

/-- Every run from the entry returns 1 for equal pointers and 0 for other pointers. -/
theorem equal_run (enter : GoEnter p H depth 32 here btcdAMD64InterfaceEqual I start s)
    (code : Linked p I start (here, btcdAMD64InterfaceEqual)) (user : Canonical p)
    (deep : 48 ≤ depth)
    (table : Constant p I start (btcdAMD64ErrorStringITabBase, btcdAMD64ErrorStringITab))
    (type : Constant p I start (btcdAMD64ErrorStringPointerTypeBase,
      btcdAMD64ErrorStringPointerType))
    (arg : s.regs 0 = btcdAMD64ErrorStringITabBase) :
    CheckedArrives p s fun t => Back s t ∧
      t.regs 0 &&& 0xff = (if s.regs 3 = s.regs 1 then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] 0 s.mem t.mem := by
  obtain ⟨sp, -, run, b, close⟩ := Stage.place (L := layout) (d := depth - 48) (rs := []) enter
    (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  refine arrives_mono (code_run b.kept code user table type enter.canonical run arg)
    fun t ⟨back, k, answer⟩ => ?_
  have ⟨done, effect⟩ := close (b.turn k) back
  exact ⟨done, answer, effect⟩

end BtcLean.Impl.ISA.X86.InterfaceEqual
