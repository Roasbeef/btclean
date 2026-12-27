import BtcLean.Impl.ISA.RV64.IfDupGrow
import BtcLean.Impl.ISA.RV64.LoopCalls
import BtcLean.Impl.ISA.RV64.LoopLinked
import BtcLean.Impl.ISA.RV64.LoopPressed
import BtcLean.Impl.ISA.RV64.MethodDupGrow
import BtcLean.Impl.ISA.RV64.MethodOverGrow
import BtcLean.Impl.ISA.RV64.MethodTuckGrow
import BtcLean.Impl.ISA.RV64.SizeGrow

/-!
  # The functions of the pushing opcodes with more than 1,000 items on RV64

  Checked claims:
  * With the image, the library and enough stack and heap, the functions behind
    OP_DUP, OP_2DUP, OP_3DUP, OP_OVER, OP_2OVER, OP_IFDUP, OP_TUCK and OP_SIZE
    return and leave more than 1,000 items.
  * The same holds for the function that pushes a number.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Method (GrowNeeds StackNeeds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The premises for an opcode that finds more items than the limit. -/
structure PressNeeds (j : Job) (lib : Library) (depth cost d : Nat) : Prop where
  /-- The image of btcd. -/
  image : ∀ I m, j.extra I m → LoopImage j.p I m
  /-- The runtime of Go. -/
  calls : LoopLibrary j.p lib j.H depth cost
  /-- The stack for the opcodes and for growslice. -/
  deep : 320 ≤ j.need ∧ 168 + d ≤ j.need
  /-- growslice makes a longer table. -/
  grows : GrowsRows j.p lib j.H d
  /-- There is enough heap for a number and for a longer table. -/
  price : ∀ k ≤ 2 * j.pl.rows, j.H.charge 9 + j.H.charge (24 * k) ≤ j.fee

/-- The arguments of PushInt: the main stack and the number. -/
def numberArgs (n : Int) : Args := fun vm _ _ r => r 10 = vm + 288 ∧ r 11 = BitVec.ofInt 64 n

variable {j : Job} {lib : Library} {depth cost d : Nat} {I : Word → Prop} {m : Memory}

/-- The memory and the main stack for the proofs of the opcodes. -/
abbrev PressNeeds.ground (_ : PressNeeds j lib depth cost d) (I : Word → Prop) (m : Memory) :
    Ground := ⟨j.p, j.H, 0, I, m, j.pl.vm, j.pl.main, j.pl.rows⟩

/-- The image and the library give what a method of the main stack needs. -/
theorem PressNeeds.stack (h : PressNeeds j lib depth cost d) (x : j.extra I m) :
    StackNeeds j.p lib j.H I m := LoopImage.stack (G := h.ground I m) (h.image _ _ x) h.calls

/-- They give what a method needs to move its table. -/
theorem PressNeeds.grow (h : PressNeeds j lib depth cost d) (x : j.extra I m) :
    GrowNeeds j.p lib j.H d I m where
  quiet := (h.stack x).slices.quiet
  jump := (h.image _ _ x).texts _ (by in_image)
  body := (h.image _ _ x).texts _ (by in_image)
  type := (h.stack x).slices.type
  grows := h.grows

/-- They give what the push of a number needs. -/
theorem PressNeeds.push (h : PressNeeds j lib depth cost d) (x : j.extra I m) :
    PushCode (h.ground I m) lib := LoopImage.push (h.image _ _ x) h.calls

/-- More stack does no harm. -/
theorem PressNeeds.lower {k : Nat} (h : PressNeeds j lib depth cost d) :
    PressNeeds (j.under k) lib depth cost d where
  image := h.image
  calls := h.calls
  deep := ⟨h.deep.1.trans (Nat.le_add_right _ _), h.deep.2.trans (Nat.le_add_right _ _)⟩
  grows := h.grows
  price := h.price

/-- OP_DUP, OP_2DUP and OP_3DUP. -/
theorem dup_presses (h : PressNeeds j lib depth cost d) {n : Nat} (some' : 0 < n) (few : n ≤ 3)
    (op : UInt8) : Presses j lib btcdRV64DupNBase (stackArgs n) op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).texts (btcdRV64DupNBase, btcdRV64DupN) (by in_image)
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 16) code (by decide)
  have deep := h.deep
  refine (Method.Dup.dup_crowded enter code (h.grow e.crammed.extra) (by omega) e.args.1
    (by rw [e.args.2]; simp [word]) some' few owned holds header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact full.spent (by decide) e.poised e.crammed _

/-- OP_OVER and OP_2OVER. -/
theorem over_presses (h : PressNeeds j lib depth cost d) {n : Nat} (some' : 0 < n) (few : n ≤ 2)
    (op : UInt8) : Presses j lib btcdRV64OverNBase (stackArgs n) op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).texts (btcdRV64OverNBase, btcdRV64OverN)
    (by in_image)
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 16) code (by decide)
  have deep := h.deep
  refine (Method.Over.over_crowded enter code (h.grow e.crammed.extra) (by omega) e.args.1
    (by rw [e.args.2]; simp [word]) some' few owned holds header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact full.spent (by decide) e.poised e.crammed _

/-- OP_IFDUP. -/
theorem if_dup_presses (h : PressNeeds j lib depth cost d) (op : UInt8) :
    Presses j lib btcdRV64OpIfDupBase opcodeArgs op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).texts (btcdRV64OpIfDupBase, btcdRV64OpIfDup)
    (by in_image)
  obtain ⟨items, seen, many, enter, owned, holds, header⟩ := e.opened (n := 40) code (by decide)
  have deep := h.deep
  refine (Method.IfDup.if_dup_crowded enter code (h.grow e.crammed.extra) (by omega)
    e.args.2.2.2.2 owned holds seen header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact full.spent (by decide) e.poised e.crammed _

/-- OP_TUCK. -/
theorem tuck_presses (h : PressNeeds j lib depth cost d) (op : UInt8) :
    Presses j lib btcdRV64TuckBase tuckArgs op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).texts (btcdRV64TuckBase, btcdRV64Tuck) (by in_image)
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 8) code (by decide)
  have deep := h.deep
  refine (Method.Tuck.tuck_crowded enter code (h.stack e.crammed.extra) (h.grow e.crammed.extra)
    (by omega) e.args owned holds header many e.crammed.size
    (fun k le => by have := h.price k le; omega) e.poised.enough).mono
    fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact full.spent (by decide) e.poised e.crammed _

/-- OP_SIZE. -/
theorem size_presses (h : PressNeeds j lib depth cost d) (op : UInt8) :
    Presses j lib btcdRV64OpSizeBase opcodeArgs op := by
  intro v J s _ e
  have code := (h.image _ _ e.crammed.extra).texts (btcdRV64OpSizeBase, btcdRV64OpSize)
    (by in_image)
  obtain ⟨items, seen, many, enter, owned, holds, header⟩ := e.opened (n := 40) code (by decide)
  have deep := h.deep
  refine (Method.Size.size_crowded (G := h.ground J s.mem) enter code (h.push e.crammed.extra)
    (h.grow e.crammed.extra) (by omega) e.args.2.2.2.2 owned holds seen header many
    e.crammed.size h.price e.poised.enough).mono fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Method.Overfull.spent full (by decide) e.poised e.crammed _

/-- PushInt. It has no result, and its caller returns nil. -/
theorem number_presses (h : PressNeeds j lib depth cost d) {n : Int} (small : n.natAbs < 2 ^ 63)
    {v : Visit} {J : Word → Prop} {s : State}
    (e : Pressed j v J btcdRV64PushIntBase (numberArgs n) s) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem 0 t.mem) s := by
  have code := (h.image _ _ e.crammed.extra).texts (btcdRV64PushIntBase, btcdRV64PushInt)
    (by in_image)
  obtain ⟨items, _, many, enter, owned, holds, header⟩ := e.opened (n := 16) code (by decide)
  have deep := h.deep
  refine (Method.NumberPush.push_crowded (G := h.ground J s.mem) enter (h.push e.crammed.extra)
    (h.grow e.crammed.extra) (by omega) e.args.1 e.args.2 small owned holds header many
    e.crammed.size h.price e.poised.enough).mono fun t ⟨back, _, full⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at full
  exact Method.Overfull.spent full (by decide) e.poised e.crammed _

end BtcLean.Impl.ISA.RV64.Loop
