import BtcLean.Impl.ISA.X86.ExecuteSwitchSelect

/-!
  # The temporary tokenizer at the x86-64 script switch

  Checked claims:
  * Six vector stores clear the 88-byte temporary, including an overlap.
  * The stores set the slice, version, initial ordinal and nil error.
  * All writes stay below the saved tokenizer pointer.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}


private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem twice (m : Memory) (a v : Word) :
    storeLE 8 (storeLE 8 m a v) a v = storeLE 8 m a v := Btcd.RiscV.store64_twice ..

local macro "vectorStore " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply continueFrame $mapped $safe
     · exact Framed.write (by decide) (Framed.write (by decide) (by assumption))
     intro live written
     x86_block live))

/-- The six vector stores clear eleven contiguous words. -/
def clearScratch (m : Memory) (sp : Word) : Memory :=
  [232, 240, 248, 256, 264, 272, 280, 288, 296, 304, 312].foldl
    (fun out off => storeLE 8 out (sp + off) 0) m

/-- The scratch stores populate a fresh version-zero tokenizer. -/
def initScratch (m : Memory) (sp data len cap : Word) : Memory :=
  let version := storeLE 2 m (sp + 256) 0
  let slice := storeLE 8 (storeLE 8 (storeLE 8 version (sp + 232) data)
    (sp + 240) len) (sp + 248) cap
  storeLE 4 (storeLE 8 (storeLE 8 slice (sp + 304) 0) (sp + 312) 0) (sp + 264) (-1)

/-- Clearing and installing the tokenizer leave all reads outside the low frame intact. -/
theorem scratch_framed (m : Memory) (sp data len cap : Word) :
    Framed m (initScratch (clearScratch m sp) sp data len cap) sp 320 := by
  simp only [initScratch, clearScratch, List.foldl_cons, List.foldl_nil]
  iterate 18 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The last vector store overlaps the previous word without changing its value. -/
theorem clearTemp (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead sp 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (write : UserSpan p.writable sp 440)
    (stack : r 4 = sp + 128) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 1478, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1512 ∧ t.regs = put r 7 (sp + 232) ∧
      t.fsBase = fs ∧ t.mem = clearScratch m sp) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  iterate 5
    simp only [zeroAdd, stack, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
    vectorStore mapped safe write
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · dsimp only
    rw [twice]
    rfl

/-- The checked field stores install the second slice and the empty tokenizer state. -/
theorem initTemp (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead sp 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (write : UserSpan p.writable sp 440)
    (stack : r 4 = sp + 128) (version : r 2 = 0) (left : r 0 = 0) (right : r 1 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 1512, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1562 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = initScratch m sp (r 8) (r 9) (r 6)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  iterate 6
    simp only [zeroAdd, stack, left, right, version, BitVec.add_assoc, BitVec.reduceAdd]
    x86_execute_store mapped safe write
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
