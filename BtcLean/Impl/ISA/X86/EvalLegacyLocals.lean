import BtcLean.Impl.ISA.X86.EvalLegacySave

/-!
  # Local arguments in the x86-64 SignatureHash frame

  The base version and cache pointer are passed above the return
  address. The routine saves the output pointer, input index, hash
  type and stack guard in its own frame before inspecting any fields.

  Checked claims:
  * The first four stores and three loads reach the input count.
  * The stores stay within the reserved frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The four local stores in instruction order. -/
def locals (m : Memory) (sp dest index method guard : Word) : Memory :=
  let a := storeLE 8 m (sp + 48) dest
  let b := storeLE 4 a (sp + 24) index
  let c := storeLE 4 b (sp + 44) method
  storeLE 8 c (sp + 728) guard

/-- The prologue pushes change only the six slots above the locals. -/
theorem spills_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Scan.Framed m (spills m sp r) sp 792 := by
  unfold spills
  iterate 6 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- All four local stores fall below the saved registers. -/
theorem locals_frame (m : Memory) (sp dest index method guard : Word) :
    Scan.Framed m (locals m sp dest index method guard) sp 792 := by
  unfold locals
  iterate 4 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The routine loads the signature version and cache pointer and
saves the passed values and guard within its own frame. -/
theorem saveLocals (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (write : UserSpan p.writable sp 792)
    (version : UserSpan p.readable (sp + 800) 4) (cache : UserSpan p.readable (sp + 808) 8)
    (tls : UserSpan p.readable (fs + 40) 8) (away : DisjointRead sp 792 (fs + 40) 8) :
    CheckedArrives p ⟨base + 40, r, f, m, fs⟩ (fun t =>
      t.pc = base + 87 ∧ t.fsBase = fs ∧
      t.mem = locals m sp (r 7) (r 14) (r 8) (readLE m (fs + 40) 8) ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 6 = r 6 ∧ t.regs 1 = resize false (readLE m (sp + 800) 4) ∧
      t.regs 2 = readLE m (sp + 808) 8 ∧ t.regs 9 = r 9) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 8 (r 7) (safe.storeField 48 8 (by decide))
  x86_block a
  simp only [top, zeroAdd]
  refine ⟨version, Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 4 (r 14) (safe.storeField 24 4 (by decide))
  x86_block b
  simp only [top, zeroAdd]
  refine ⟨cache, Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 4 (r 8) (safe.storeField 44 4 (by decide))
  x86_block c
  simp only [top, zeroAdd, (away.storeField 44 4 (by decide)).read_store,
    (away.storeField 24 4 (by decide)).read_store, (away.storeField 48 8 (by decide)).read_store]
  refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
  refine ⟨(ex.2 87 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  all_goals
    simp (disch := decide) only [DisjointRead.read_field, put_apply, ite_eq_right,
      ite_eq_left]

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
