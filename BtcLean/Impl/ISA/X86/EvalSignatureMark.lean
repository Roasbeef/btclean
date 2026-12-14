import BtcLean.Impl.ISA.X86.EvalSignatureRoute

/-!
  # The first x86-64 signature marker and insert call

  Each arm writes one byte at a distinct offset below the canary.
  The destination script starts empty, so this byte always goes at
  the beginning of its inline storage.

  Checked claims:
  * The checked calls enter the same linked prevector insertion.
  * RDX addresses the selected byte. RBX and RBP still name the
    destination and the original signature vector.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array script guard : Word} {s t : State} {n : Nat}

/-- Byte offset in the builder frame of the first inserted value. -/
def markerOffset (n : Nat) : Word :=
  if n < 76 then 3 else if n ≤ 255 then 4 else 6

/-- The direct length or PUSHDATA marker stored before insertion. -/
def marker (n : Nat) : Word :=
  if n < 76 then word n else if n ≤ 255 then 76 else 77

/-- The return offset of the first linked insertion. -/
def continuation (n : Nat) : Word :=
  if n < 76 then 90 else if n ≤ 255 then 317 else 429

/-- Stack changes on the checked route from the marker to the first call. -/
def marked (m : Memory) (sp : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 1 m (sp + markerOffset n) (marker n))
    (sp - 8) (coreAMD64BuildSignatureScriptBase + continuation n)

/-- With an empty prevector all three branches pass its start as the
insertion point and call the same linked helper with the marker's address. -/
theorem mark (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (rsp : r 4 = sp) (write : UserSpan p.writable sp 72)
    (link : UserSpan p.writable (sp - 8) 8)
    (dst : r 7 = script) (obj : r 3 = script) (size : r 0 = 0) (len : r 2 = word n) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + markerPC n, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64PrevectorInsertBase ∧ t.fsBase = fs ∧ t.mem = marked m sp n ∧
      t.regs 4 = sp - 8 ∧ t.regs 3 = script ∧ t.regs 5 = r 5 ∧
      t.regs 7 = script ∧ t.regs 6 = script ∧ t.regs 2 = sp + markerOffset n) := by
  have safe := Payload.textAway write ex
  by_cases direct : n < 76
  · simp only [markerPC, marked, marker, markerOffset, continuation, ite_eq_left direct]
    x86_block code
    simp only [rsp, zeroAdd, len]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    have saved := code.afterStore 1 (word n) (safe.storeField 3 1 (by decide))
    x86_block saved
    rw [size, ite_eq_right (by decide)]
    x86_block saved
    simp only [rsp, dst, obj, zeroAdd, addZero]
    exact ⟨link, by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, obj, rfl, rfl, rfl, rfl⟩
  by_cases small : n ≤ 255
  · simp only [markerPC, marked, marker, markerOffset, continuation,
      ite_eq_right direct, ite_eq_left small]
    x86_block code
    simp only [rsp, zeroAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    have saved := code.afterStore 1 76 (safe.storeField 4 1 (by decide))
    x86_block saved
    rw [size, ite_eq_left (by decide)]
    x86_block saved
    simp only [rsp, dst, obj, zeroAdd, addZero]
    exact ⟨link, by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, obj, rfl, rfl, rfl, rfl⟩
  simp only [markerPC, marked, marker, markerOffset, continuation,
      ite_eq_right direct, ite_eq_right small]
  x86_block code
  simp only [rsp, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := code.afterStore 1 77 (safe.storeField 6 1 (by decide))
  x86_block saved
  rw [size, ite_eq_left (by decide)]
  x86_block saved
  simp only [rsp, dst, obj, zeroAdd, addZero]
  exact ⟨link, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, obj, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
