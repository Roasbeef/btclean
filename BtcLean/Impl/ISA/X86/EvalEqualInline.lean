import BtcLean.Impl.ISA.X86.EvalEqualPrepare

/-!
  # Copying the selected x86-64 comparison byte

  The length test at +18159 uses the flags from +17984. It skips
  both memory accesses for the empty vector.

  Checked claims:
  * The two short paths reach +18008 with the source byte copied
    exactly when the vector has length one.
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

private def piece := isa_region coreAMD64EvalScript 18159 16

/-- The conditional copy ends with the jump back to publication. -/
def inlineCode := piece.val

/-- The 16 instruction bytes are part of the linked interpreter. -/
theorem inline_eq : inlineCode = region coreAMD64EvalScript 18159 16 := piece.property

/-- An empty vector performs no write and a singleton copies its only byte. -/
def shortCopy (m : Memory) (src ptr : Word) (n : Nat) : Memory :=
  if n = 1 then storeLE 1 m ptr (readLE m src 1) else m

/-- The source and destination need permission only on the singleton branch. -/
theorem inlineCopy {buf ptr : Word} {n : Nat}
    (mapped : Mapped base inlineCode m)
    (site : base = coreAMD64EvalScriptBase + 18159)
    (ex : UserSpan p.executable base inlineCode.size)
    (reg : r 1 = ptr) (src : r 6 = buf) (bound : n ≤ 1)
    (io : n = 1 → UserSpan p.readable buf 1 ∧ UserSpan p.writable ptr 1) :
    CheckedArrives p ⟨base + 0, r, .compare true (word n) 1, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 18008 ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 3 = r 3 ∧ t.regs 1 = ptr ∧ t.regs 14 = r 14 ∧
      t.mem = shortCopy m buf ptr n := by
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
  · x86_block mapped
    subst base
    exact ⟨show (coreAMD64EvalScriptBase + 18008).toNat < 2 ^ 47 from by decide,
      _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, reg, rfl, rfl⟩
  · x86_block mapped
    x86_block mapped
    simp only [src, reg, zeroAdd, addZero]
    obtain ⟨source, dest⟩ := io rfl
    refine ⟨source, dest, ?_⟩
    have stored := Eval.mapStore (v := readLE m buf 1) mapped ex dest
    x86_block stored
    subst base
    exact ⟨show (coreAMD64EvalScriptBase + 18008).toNat < 2 ^ 47 from by decide,
      _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, reg, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
