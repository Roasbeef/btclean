import BtcLean.Impl.ISA.X86.EvalRowWriterSave

/-!
  # Helper sites in the output writer

  An amount, script length and script bytes go through the same
  call slot. The preserved registers hold the writer context, the
  script object and the state of the outer output loop.

  Checked claims:
  * The amount call passes exactly the eight-byte local copy to SHA.
-/

namespace BtcLean.Impl.ISA.X86.Eval.RowWriter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- Each nested call supplies an exact receiver and operands while
preserving the six nonvolatile registers and pushing its actual link. -/
def AtCall (m : Memory) (sp fs : Word) (r : Nat → Word)
    (dest link arg len : Word) (t : State) : Prop :=
  t.pc = dest ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp - 8) link ∧
    t.regs 4 = sp - 8 ∧ t.regs 7 = r 5 ∧ t.regs 6 = arg ∧ t.regs 2 = len ∧
    t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
    t.regs 14 = r 14 ∧ t.regs 15 = r 15

/-- The first SHA write reads the local word and returns to +45. -/
theorem amount (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp) (receiver : r 7 = r 5) (count : r 2 = 8)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + 107968).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 37, r, f, m, fs⟩
      (AtCall m sp fs r (base + 107968) (base + 45) sp 8) := by
  x86_block code
  simp only [top]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, receiver, rfl, count,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.RowWriter
