import BtcLean.Impl.ISA.X86.EvalCheckSigSave

/-!
  # Loading the x86-64 EvalChecksig stack arguments

  The six register saves end just before the call link. The method
  reads four stack arguments past that link, saves its TLS guard
  and selects the base-version branch.

  Checked claims:
  * Version zero reaches +352 with the script range and both vectors.
  * The checker and guard occupy their two actual slots.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

/-- The frame now holds the checker and the stack guard. -/
def activated (m : Memory) (sp checker guard : Word) : Memory :=
  storeLE 8 (storeLE 8 m sp checker) (sp + 120) guard

/-- The checked frame loads and comparisons enter the legacy script
branch. The signature and key headers remain in RBP and R12. -/
theorem loadBase (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp) (write : UserSpan p.writable sp 184) (read : UserSpan p.readable sp 224)
    (args : readLE m (sp + 192) 8 = checker)
    (version : (readLE m (sp + 200) 4).truncate 32 = 0)
    (status : readLE m (sp + 208) 8 = err)
    (result : readLE m (sp + 216) 8 = slot)
    (canary : readLE m (fs + 40) 8 = guard)
    (access : UserSpan p.readable (fs + 40) 8)
    (apart : DisjointRead sp 8 (fs + 40) 8) :
    CheckedArrives p ⟨base + 26, r, f, m, fs⟩ (fun t =>
      t.pc = base + 352 ∧ t.fsBase = fs ∧ t.mem = activated m sp checker guard ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 2 = r 2 ∧ t.regs 1 = r 1 ∧ t.regs 14 = err ∧ t.regs 15 = slot ∧
      t.regs 3 = 0) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [zeroAdd, addZero, rsp, args, version, status, result]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have store : UserSpan p.writable sp 8 := by simpa using write.field 0 8 (by decide)
  refine ⟨store, ?_⟩
  have start := code.afterStore 8 checker (Payload.textAway store ex)
  x86_block start
  simp only [zeroAdd, rsp, apart.read_store, canary]
  refine ⟨access, Spend.xSlot write (by decide), ?_⟩
  have saved := start.afterStore 8 guard (safe.storeField 120 8 (by decide))
  x86_block saved
  x86_block saved
  exact ⟨(ex.2 352 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
