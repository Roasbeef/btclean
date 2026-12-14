import BtcLean.Impl.ISA.RV64.ExecutePushFinish

/-!
  # Copying the temporary tokenizer into the RV64 engine

  Checked claims:
  * Step loads and stores each of the eleven words before its nonterminal return.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- These words are copied from the temporary beginning at offset 120. -/
def copyWords (offsets : List Word) (m : Memory) (sp vm : Word) : Memory :=
  offsets.foldl (fun mem off =>
    storeLE 8 mem (vm + (176 + off)) (readLE m (sp + (120 + off)) 8)) m

private theorem nextWord {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Framed m heap vm 440)
    (run : Mapped btcdRV64EngineStepBase btcdRV64EngineStep heap →
      Framed m heap vm 440 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

private theorem readTemp {off : Word} (stores : Framed m heap vm 440)
    (sep : DisjointRead vm 440 sp 296) (fits : off.toNat + 8 ≤ 296) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 :=
  stores _ _ (by simpa using sep.field off.toNat 8 fits)

/-- The temporary is copied at the linked continuation. -/
theorem installFirst (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 248) 8 = vm + 176)
    (src : r 12 = sp + 120) (sep : DisjointRead vm 440 sp 296) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 1074, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1116 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = vm + 176 ∧ t.regs 12 = sp + 120 ∧
      t.mem = copyWords [0, 8, 16, 24, 32] m sp vm) := by
  rv_block mapped
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  simp only [top, src, saved, store64]
  iterate 2 refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 4
    refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
    apply nextWord mapped safe
    · exact Framed.write (by decide) (by assumption)
    intro image written
    rv_block image
    simp only [src, store64, BitVec.add_assoc]
    refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
    rw [readTemp written sep (by decide)]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, rfl, src, by simp [copyWords]⟩

/-- Step copies the last six words of the temporary. -/
theorem installLast (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (dst : r 6 = vm + 176)
    (src : r 12 = sp + 120) (sep : DisjointRead vm 440 sp 296) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 1116, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1164 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = copyWords [40, 48, 56, 64, 72, 80] m sp vm) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  rv_block mapped
  simp only [src, dst, store64, BitVec.add_assoc]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 5
    refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
    apply nextWord mapped safe
    · exact Framed.write (by decide) (by assumption)
    intro image written
    rv_block image
    simp only [src, dst, store64, BitVec.add_assoc]
    refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
    rw [readTemp written sep (by decide)]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, by simp [copyWords]⟩

end BtcLean.Impl.ISA.RV64.Execute
