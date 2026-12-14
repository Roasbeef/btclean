import BtcLean.Impl.ISA.X86.ExecutePushPath
import BtcLean.Impl.ISA.X86.ExecuteReadFirst

/-!
  # The first x86-64 payload after construction

  The initialized engine has a 1003-entry empty main stack. Its
  allocation contract protects the engine, script and opcode tables.
  The call to Step preserves the header and initial context.

  Checked claims:
  * The main allocation and represented script provide the layout
    needed for a data push at depth zero.
  * The linked Execute wrapper and loop retain all code, caller
    state and engine fields used by the first payload dispatch.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

/-- The constructor's main allocation supplies the first free item.
The allocation must also be outside Execute's frame. -/
theorem PushSpace.ofReturned
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (outside : DisjointRead main (24 * 1003) (child old) 440) :
    PushSpace p (child old) vm main data bytes.length 0 1003 := by
  have engine := (returnedFrame h).engine
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have fresh {a : Word} {n : Nat} (span : RV64.Span live a n) :
      DisjointRead main (24 * 1003) a n :=
    items.apart (span.mono fun _ ha => Or.inl (Or.inl ha))
  exact ⟨by decide, engine.2.1, items.2.1, outside,
    items.apart (engine.protectedSpan.mono fun _ ha => Or.inl ha),
    ⟨fresh ctx.backing, fresh image.pointer, fresh image.records, fresh image.hits⟩,
    ⟨engine.apart ctx.backing, engine.apart image.pointer, engine.apart image.records,
      engine.apart image.hits⟩,
    engine.apart env.protectedFlag, fresh env.protectedFlag⟩

/-- At Step entry the two checks and the jump table are present,
the main stack has depth zero, the conditional stack is empty, and
both MINIMALDATA and the Taproot context are absent. -/
theorem AtStep.pushSetup (entry : AtStep (incoming s.mem (child old) ra)
      (child old) fs vm (r 5) (r 14) t)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (image : ParserImage p live m old (r 14))
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) :
    PushImages p t.mem (child old) vm ∧
    SliceAt t.mem (vm + 288) main (word 0) (word 1003) ∧
    DisjointRead (vm + 176) 88 (t.regs 14 + 16) 8 ∧
    (readLE t.mem (t.regs 14 + 16) 8).toNat < (child old).toNat ∧
    readLE t.mem (vm + 424) 8 = 0 ∧ readLE t.mem (vm + 360) 8 = 0 ∧
    readLE t.mem (vm + 312) 1 = 0 := by
  obtain ⟨_, _, _, _, thread, _, _, _, mem⟩ := entry
  have obj := returnedFrame h
  have frame : Framed s.mem t.mem (child old) 440 := by
    rw [mem]
    exact beforeStep_framed _ _ _ _ _
  have keep : Preserved live old 296 m t.mem := fun a n alive away =>
    (frame _ _ (separate (free a n alive away))).trans (obj.kept a n alive away)
  have fields (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE t.mem (vm + off) n = readLE s.mem (vm + off) n :=
    frame _ _ (by simpa using (separate clear).field off.toNat n fits)
  rw [thread, keep _ _ image.guard image.apart]
  refine ⟨⟨(code.execute.after keep).1, code.execute.2.1, (code.dispatch.after keep).1,
    code.dispatch.2.1, (code.targets.after keep).1, code.targets.2.1,
    separate (free _ _ code.targets.2.2.1 code.targets.2.2.2),
    (obj.engine.apart code.targets.2.2.1).storeField 176 88 (by decide), code.table⟩,
    ?_, (obj.engine.apart image.guard).storeField 176 88 (by decide), image.room, ?_⟩
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, fields]
    simpa only [SliceAt, BitVec.add_assoc, show word 0 = 0 from rfl,
      show word 1003 = 1003 from rfl] using h.headers.2.2.1
  have initial := dispatchContext h clear ra 0
  have original (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (away : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :=
    checkMemory_read clear fits (DisjointRead.atOffsets vm away) s.mem (r 5) ra 0
  simp (disch := decide) only [fields]
  simpa (disch := decide) only [original] using initial

end BtcLean.Impl.ISA.X86.Execute
