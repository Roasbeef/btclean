import BtcLean.Impl.ISA.X86.EvalEqualInline

/-!
  # Publishing the x86-64 Boolean vector

  The item end advances by zero or one. The outer end always
  advances by one header, before the interpreter checks for
  EQUALVERIFY.

  Checked claims:
  * The element end and stack end are written and opcode 136
    takes the fall-through to +18043.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def piece := isa_region coreAMD64EvalScript 18008 35

/-- The two end updates precede the opcode test. -/
def publishCode := piece.val

/-- The linked block begins where the two copy arms join. -/
theorem publish_eq : publishCode = region coreAMD64EvalScript 18008 35 := piece.property

/-- The item and stack ends are distinct stores. -/
def published (m : Memory) (slot ptr stack : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (slot + 8) (ptr + word n)) (stack + 8) (slot + 24)

/-- The actual stores publish the result before testing R13B. -/
theorem publish {slot ptr : Word} {n : Nat}
    (mapped : Mapped base publishCode m)
    (site : base = coreAMD64EvalScriptBase + 18008)
    (ex : UserSpan p.executable base publishCode.size)
    (bp : r 5 = sp + 1840)
    (atSlot : r 3 = slot) (dst : r 1 = ptr) (len : r 14 = word n)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : readLE m (stack + 8) 8 = slot)
    (opcode : readLE m (sp + 180#64) 4 = 136)
    (access : UserSpan p.readable sp 1848)
    (read : UserSpan p.readable stack 24) (write : UserSpan p.writable stack 24)
    (fill : UserSpan p.writable slot 24)
    (away : DisjointRead slot 24 sp 1848) (other : DisjointRead slot 24 stack 24)
    (outside : DisjointRead stack 24 sp 1848) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = base + 35 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.mem = published m slot ptr stack n := by
  x86_block mapped
  simp only [bp, atSlot, dst, len, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have item := fill.field 8 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), item, ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex item
  x86_block a
  simp only [arg, zeroAdd]
  have sep : DisjointRead (slot + 8#64) 8 (stack + 8) 8 :=
    (other.storeField 8 8 (by decide)).field 8 8 (by decide)
  rw [sep.read_store, head]
  have main := write.field 8 8 (by decide)
  refine ⟨⟨read.field 8 8 (by decide), main⟩, ?_⟩
  have b := Eval.mapStore (v := slot + 24) a ex main
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have gap : DisjointRead (stack + 8#64) 8 (sp + 180#64) 4 :=
    (outside.storeField 8 8 (by decide)).field 180 4 (by decide)
  rw [gap.read_store, ((away.storeField 8 8 (by decide)).field 180 4 (by decide)).read_store,
    opcode]
  have user : (base + 35).toNat < 2 ^ 47 := by rw [site]; decide
  exact ⟨Spend.xSlot access (by decide), user, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
