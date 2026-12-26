import BtcLean.Impl.ISA.X86.DupGrow
import BtcLean.Impl.ISA.X86.IfDupGrow
import BtcLean.Impl.ISA.X86.LoopContracts
import BtcLean.Impl.ISA.X86.LoopNipTuck
import BtcLean.Impl.ISA.X86.LoopNumber
import BtcLean.Impl.ISA.X86.LoopPressed
import BtcLean.Impl.ISA.X86.OverGrow
import BtcLean.Impl.ISA.X86.SizeGrow
import BtcLean.Impl.ISA.X86.TuckGrow

/-!
  # The functions of the pushing opcodes with more than 1,000 items on x86-64

  Checked claims:
  * With the image, the library and enough stack and heap, the functions behind
    OP_DUP, OP_2DUP, OP_3DUP, OP_OVER, OP_2OVER, OP_IFDUP, OP_TUCK and OP_SIZE
    return and leave more than 1,000 items.
  * The same holds for the function that pushes a number.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the loop needs from the function of an opcode if the stack has more items than the
limit: it returns an error or leaves more items than the limit. -/
def Presses (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8) : Prop :=
  ∀ (v : Visit) (J : Word → Prop) (s : State), v.op = op → Pressed j v J base args s →
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 0) t.mem) s

/-- The premises for an opcode that finds more items than the limit. -/
structure PressNeeds (j : Job) (lib : Library) (f : Fees) (d : Nat) : Prop where
  /-- The image of btcd. -/
  image : ∀ I m, j.extra I m → LoopImage j.p I m
  /-- The runtime of Go. -/
  runtime : Runtime j.p lib j.H f
  /-- The stack for the opcodes and for growslice. -/
  deep : 2200 + f.stack ≤ j.need ∧ 2200 + d ≤ j.need
  /-- growslice makes a longer table. -/
  grows : GrowsRows j.p lib j.H d
  /-- There is enough heap for a number and for a longer table. -/
  price : ∀ k ≤ 2 * j.pl.rows, j.H.charge 9 + j.H.charge (24 * k) ≤ j.fee

variable {j : Job} {lib : Library} {f : Fees} {d : Nat} {I : Word → Prop} {m : Memory}

/-- The library and the image give what a method needs to move its table. -/
theorem PressNeeds.grow (h : PressNeeds j lib f d) (user : Canonical j.p) (x : j.extra I m) :
    GrowNeeds j.p lib j.H d I m :=
  have image := h.image _ _ x
  ⟨user, image.quiet, image.text (by simp [loopTexts]), image.tables _ (by
    simp [loopTables, GoElement.base, GoElement.image]), h.grows⟩

/-- OP_DUP, OP_2DUP and OP_3DUP. -/
theorem dup_presses (h : PressNeeds j lib f d) {n : Nat} (some' : 0 < n) (few : n ≤ 3)
    (op : UInt8) : Presses j lib btcdAMD64DupNBase (stackArgs n) op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).text (t := (btcdAMD64DupNBase, btcdAMD64DupN))
    (by simp [loopTexts])
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 16) code (by decide)
  have deep := h.deep
  refine (Dup.dup_crowded enter code (h.grow e.user e.crammed.extra) (by omega) e.args.1
    (by rw [e.args.2]; simp [word]) some' few owned holds header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Overfull.spent full (by decide) e.poised e.crammed _

/-- OP_OVER and OP_2OVER. -/
theorem over_presses (h : PressNeeds j lib f d) {n : Nat} (some' : 0 < n) (few : n ≤ 2)
    (op : UInt8) : Presses j lib btcdAMD64OverNBase (stackArgs n) op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).text (t := (btcdAMD64OverNBase, btcdAMD64OverN))
    (by simp [loopTexts])
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 16) code (by decide)
  have deep := h.deep
  refine (Over.over_crowded enter code (h.grow e.user e.crammed.extra) (by omega) e.args.1
    (by rw [e.args.2]; simp [word]) some' few owned holds header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Overfull.spent full (by decide) e.poised e.crammed _

/-- OP_IFDUP. -/
theorem if_dup_presses (h : PressNeeds j lib f d) (op : UInt8) :
    Presses j lib btcdAMD64OpIfDupBase opcodeArgs op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).text (t := (btcdAMD64OpIfDupBase, btcdAMD64OpIfDup))
    (by simp [loopTexts])
  obtain ⟨items, seen, many, enter, owned, holds, header⟩ := e.opened (n := 40) code (by decide)
  have deep := h.deep
  refine (IfDup.if_dup_crowded enter code (h.grow e.user e.crammed.extra) (by omega)
    e.args.2.2.2.2 owned holds seen header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Overfull.spent full (by decide) e.poised e.crammed _

/-- OP_TUCK. -/
theorem tuck_presses (h : PressNeeds j lib f d) (op : UInt8) :
    Presses j lib btcdAMD64TuckBase tuckArgs op := by
  intro v J s _ e
  have image := h.image _ _ e.crammed.extra
  have code := image.text (t := (btcdAMD64TuckBase, btcdAMD64Tuck)) (by simp [loopTexts])
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 8) code (by decide)
  have deep := h.deep
  refine (Tuck.tuck_crowded enter code (image.stack h.runtime)
    (h.grow e.user e.crammed.extra) (by omega) e.args owned holds header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Overfull.spent full (by decide) e.poised e.crammed _

/-- OP_SIZE. -/
theorem size_presses (h : PressNeeds j lib f d) (op : UInt8) :
    Presses j lib btcdAMD64OpSizeBase opcodeArgs op := by
  intro v J s _ e
  have image := h.image _ _ e.crammed.extra
  have code := image.text (t := (btcdAMD64OpSizeBase, btcdAMD64OpSize)) (by simp [loopTexts])
  obtain ⟨items, seen, many, enter, owned, holds, header⟩ := e.opened (n := 40) code (by decide)
  have deep := h.deep
  refine (Size.size_crowded enter code (image.push h.runtime) (h.grow e.user e.crammed.extra)
    (by omega) e.args.2.2.2.2 owned holds seen header many e.crammed.size h.price
    e.poised.enough).mono fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Overfull.spent full (by decide) e.poised e.crammed _

/-- PushInt. It has no result, and its caller returns nil. -/
theorem number_presses (h : PressNeeds j lib f d) {n : Int} (small : n.natAbs < 2 ^ 63)
    {v : Visit} {J : Word → Prop} {s : State}
    (e : Pressed j v J btcdAMD64PushIntBase (numberArgs n) s) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem 0 t.mem) s := by
  have image := h.image _ _ e.crammed.extra
  have code := image.text (t := (btcdAMD64PushIntBase, btcdAMD64PushInt)) (by simp [loopTexts])
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 16) code (by decide)
  have deep := h.deep
  refine (NumberPush.push_crowded enter (image.push h.runtime) (h.grow e.user e.crammed.extra)
    (by omega) e.args.1 e.args.2 small owned holds header many e.crammed.size h.price
    e.poised.enough).mono fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Overfull.spent full (by decide) e.poised e.crammed _

end BtcLean.Impl.ISA.X86.Loop
