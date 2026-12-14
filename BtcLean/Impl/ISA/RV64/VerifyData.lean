import BtcLean.Impl.ISA.RV64.VerifyFill
import BtcLean.Impl.ISA.EvalImages

/-!
  # RV64 construction of ScriptExecutionData

  Both interpreter calls need two zero fills. Each pair is separated
  by byte stores to the execution data. These stores lie above the
  vector headers and below the saved stack guard.

  Checked claims:
  * The intervening stores preserve the work stacks and caller saves.
  * The verifier requests the second and fourth fills at the linked
    stub with the intended destinations and lengths.
  * The two linked interpreter calls pass the input and output scripts
    in sequence with distinct execution data fields.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary : Word}

/-- The local work stacks and save area remain intact, and reads
outside the two frames and error field are unchanged. -/
def Intact (r : Nat → Word) (sp canary : Word) (m heap : Memory) : Prop :=
  Preserved sp (r 15) m heap ∧ Stacks sp heap ∧ Saved heap sp canary r

/-- Initialization preserves all six stack pointers and the
save area independently of the values of those pointers. -/
def Written (r : Nat → Word) (sp canary : Word) (m heap : Memory) : Prop :=
  Preserved sp (r 15) m heap ∧ Keeps sp 56 104 m heap ∧ Saved heap sp canary r

private theorem mark {off pc : Word} {post : State → Prop}
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (ex : TextAccess p base part.size)
    (low : 104 ≤ off.toNat) (high : off.toNat + 1 ≤ 600)
    (mapped : Text.Mapped base part heap) (intact : Written r sp canary m heap)
    (run : Text.Mapped base part (storeLE 1 heap (sp + off) 0) →
      Written r sp canary m (storeLE 1 heap (sp + off) 0) →
      CheckedArrives p ⟨pc, regs, storeLE 1 heap (sp + off) 0⟩ post) :
    DataAccess p.writable (sp + off) 1 ∧
    CheckedArrives p ⟨pc, regs, storeLE 1 heap (sp + off) 0⟩ post := by
  have ok := Spend.rvSlot (off := off) (n := 1) write aligned (by omega) (by decide)
    (by omega)
  have change := Scan.Framed.write (v := 0) high
    (show Scan.Framed heap heap sp 600 from fun _ _ _ => rfl)
  obtain ⟨prior, headers, saved⟩ := intact
  refine ⟨ok, run ?_ ⟨?_, headers.trans ?_, saved.after (keeps_upper change)⟩⟩
  · intro i hi
    exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) heap 0).trans (mapped i hi)
  · intro a n away
    rw [change _ _ (fun i hi => le_trans (by decide : 600 ≤ 720) (away.1 i hi))]
    exact prior _ _ away
  · intro k _ hi
    apply DisjointRead.read_field
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := i.isLt
    omega

local macro "writeFlags " mapped:ident live:ident saved:ident
    write:ident aligned:ident ex:ident : tactic =>
  `(tactic|
    (have stack := And.left $live
     have clean : Written _ _ _ _ _ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, $saved⟩
     rv_block $mapped
     rw [stack]
     apply mark $write $aligned $ex (by decide) (by decide) $mapped clean
     intro next first
     rv_block next
     rw [stack]
     apply mark $write $aligned $ex (by decide) (by decide) next first
     intro current second
     rv_block current))

/-- After the first return the verifier requests the second field
and retains the address of the first vector in s10. -/
theorem secondFill (mapped : Text.Mapped base part m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (headers : Stacks sp m) (saved : Saved m sp canary r)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 168, regs, m⟩ (fun t =>
      Fill base sp guard r 198 258 t ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧
      Preserved sp (r 15) m t.mem ∧ Saved t.mem sp canary r) := by
  writeFlags mapped live saved write aligned ex
  rename_i current done
  rw [live.1]
  refine ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, ?_, headers.after done.2.1⟩, rfl, rfl,
    ?_, done.1, done.2.2⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]

/-- The verifier requests the final zero fill while preserving
the current contents of both stack headers. -/
theorem fourthFillKeeping (mapped : Text.Mapped base part m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (saved : Saved m sp canary r)
    (pointer : regs 26 = sp + 56)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 276, regs, m⟩ (fun t =>
      FillArgs base sp guard r 302 386 t ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧
      Preserved sp (r 15) m t.mem ∧ Keeps sp 56 104 m t.mem ∧
      Saved t.mem sp canary r) := by
  writeFlags mapped live saved write aligned ex
  rename_i current done
  refine ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, pointer, rfl,
    ?_, done⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]

/-- After the third return the verifier requests the final zero fill
and keeps the address of the first vector. -/
theorem fourthFill (mapped : Text.Mapped base part m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (headers : Stacks sp m) (saved : Saved m sp canary r)
    (pointer : regs 26 = sp + 56)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 276, regs, m⟩ (fun t =>
      Fill base sp guard r 302 386 t ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧
      Preserved sp (r 15) m t.mem ∧ Saved t.mem sp canary r) := by
  obtain ⟨t, path, ⟨pc, ret, dst, zero, count, args⟩, ptr, chosen, bit, kept, words, saves⟩ :=
    fourthFillKeeping mapped write aligned live saved pointer ex
  exact ⟨t, path, ⟨pc, ret, dst, zero, count, args, headers.after words⟩, ptr, chosen,
    bit, kept, saves⟩

/-- All seven arguments and the link of a base-version evaluation. -/
def EvalCall (base sp guard : Word) (r : Nat → Word)
    (link script data : Word) (s : State) : Prop :=
  s.pc = base + (-0x4f42) ∧ s.regs 1 = base + link ∧
  s.regs 10 = sp + 56 ∧ s.regs 11 = script ∧ s.regs 12 = r 13 ∧
  s.regs 13 = r 14 ∧ s.regs 14 = 0 ∧ s.regs 15 = sp + data ∧ s.regs 16 = r 15 ∧
  s.regs 26 = sp + 56 ∧ Live r sp guard s.regs

/-- Both relative calls select the loaded interpreter at the verifier's bias. -/
theorem eval_location (bias : Word) :
    bias + SpendImages.coreRV64VerifyScriptBase + (-0x4f42) =
      bias + EvalImages.coreRV64EvalScriptBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The verifier passes the input script to EvalScript
with the empty first stack and a pointer to its own execution data. -/
theorem firstEval (mapped : Text.Mapped base part m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (headers : Stacks sp m) (saved : Saved m sp canary r)
    (pointer : regs 26 = sp + 56)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 198, regs, m⟩ (fun t =>
      EvalCall base sp guard r 224 (r 10) 216 t ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧ Intact r sp canary m t.mem) := by
  writeFlags mapped live saved write aligned ex
  rename_i current done
  refine ⟨_, .refl, ?_, rfl, ?_, done.1, headers.after done.2.1, done.2.2⟩
  · obtain ⟨top, gp, tp, err, flags, sig, checker, pk, canaryPtr⟩ := live
    exact ⟨rfl, rfl, pointer, sig, flags, checker, rfl, rfl, err, pointer,
      top, gp, tp, err, flags, sig, checker, pk, canaryPtr⟩
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]

/-- The verifier passes the spent output script to EvalScript
with the original main stack and a pointer to its own execution data. -/
theorem secondEvalKeeping (mapped : Text.Mapped base part m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (saved : Saved m sp canary r)
    (pointer : regs 26 = sp + 56)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 302, regs, m⟩ (fun t =>
      EvalCall base sp guard r 328 (r 11) 344 t ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧ Written r sp canary m t.mem) := by
  writeFlags mapped live saved write aligned ex
  rename_i current done
  refine ⟨_, .refl, ?_, rfl, ?_, done⟩
  · obtain ⟨top, gp, tp, err, flags, sig, checker, pk, canaryPtr⟩ := live
    exact ⟨rfl, rfl, pointer, pk, flags, checker, rfl, rfl, err, pointer,
      top, gp, tp, err, flags, sig, checker, pk, canaryPtr⟩
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]

/-- The verifier passes the spent output script to EvalScript
with the empty first stack and a pointer to its own execution data. -/
theorem secondEval (mapped : Text.Mapped base part m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (headers : Stacks sp m) (saved : Saved m sp canary r)
    (pointer : regs 26 = sp + 56)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 302, regs, m⟩ (fun t =>
      EvalCall base sp guard r 328 (r 11) 344 t ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧ Intact r sp canary m t.mem) := by
  obtain ⟨t, path, args, chosen, bit, kept, words, saves⟩ :=
    secondEvalKeeping mapped write aligned live saved pointer ex
  exact ⟨t, path, args, chosen, bit, kept, headers.after words, saves⟩

end BtcLean.Impl.ISA.RV64.Verify
