import BtcLean.Impl.ISA.X86.ExecuteSwitchScratch

/-!
  # Copying the second tokenizer in the x86-64 Step

  Checked claims:
  * The disabled barrier selects the six vector copies.
  * Each copy reads the original temporary, with writes confined to the receiver.
  * The transfer reaches the nonterminal return with the caller state intact.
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

/-- Install the stack temporary at the embedded tokenizer in eleven word writes. -/
def lockCopy (m : Memory) (sp vm : Word) : Memory :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80].foldl
    (fun out off => storeLE 8 out (vm + 176 + off) (readLE m (sp + (232 + off)) 8)) m

/-- Copying the temporary changes only the embedded tokenizer. -/
theorem lockCopy_framed (m : Memory) (sp vm : Word) :
    Framed m (lockCopy m sp vm) (vm + 176) 88 := by
  simp only [lockCopy, List.foldl_cons, List.foldl_nil]
  iterate 11 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem fromStack (apart : DisjointRead sp 440 vm 440)
    {a b : Word} (va : a.toNat + 8 ≤ 440) (vb : b.toNat + 8 ≤ 440)
    {v : Word} : readLE (storeLE 8 m (vm + a) v) (sp + b) 8 = readLE m (sp + b) 8 :=
  (show DisjointRead (vm + a) 8 (sp + b) 8 by
    simpa using (apart.flip.storeField a.toNat 8 va).field b.toNat 8 vb).read_store _ _

set_option maxHeartbeats 1800000 in
-- The last vector read must commute through the ten previous stores.
/-- With the write barrier disabled the real Step copies the temporary
into the saved receiver and branches to its nonterminal epilogue. -/
theorem copyTemp (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (write : UserSpan p.writable vm 440) (read : UserSpan p.readable sp 440)
    (apart : DisjointRead sp 440 vm 440) (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (stack : r 4 = sp + 128) (src : r 7 = sp + 232)
    (dest : readLE m (sp + 360) 8 = vm + 176) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 1562, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1765 ∧ t.regs 4 = sp + 128 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = lockCopy m sp vm) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  have addr : btcdAMD64EngineStepBase + (1562#64 + (7#64 + 0x84b08f)) =
      btcdAMD64Barrier := by decide
  x86_block mapped
  rw [addr, disabled, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  x86_block mapped
  change readLE m (sp + 360#64) 8 = vm + 176 at dest
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, dest]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  iterate 6
    simp (config := {failIfUnchanged := false}) (disch := decide) only
      [zeroAdd, src, BitVec.add_assoc, BitVec.reduceAdd, fromStack apart]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    vectorStore mapped safe write
  rw [twice]
  refine ⟨?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · simp only [lockCopy, List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd]

end BtcLean.Impl.ISA.X86.Execute
