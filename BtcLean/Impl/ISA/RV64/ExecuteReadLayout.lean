import BtcLean.Impl.ISA.RV64.ExecuteReadStep
import BtcLean.Impl.ISA.RV64.ExecuteSaved
import BtcLean.Impl.ISA.RV64.EngineParseInput

/-!
  # Reusing the RV64 constructor's frame for a general token read

  The first Step invocation reuses space from the two calls to
  checkScriptParses. The extra receiver spill for pushes lies
  inside the Step frame and misses the saved caller words.

  Checked claims:
  * The complete parser's inputs give the layout for any token.
  * The tokenizer preserves all five saved caller words and
    all the original live ranges outside the constructor frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {heap : Memory}
  {old pair script len capacity main alt ra : Word}
  {respond : State → Option State}

/-- The stack and table layout used by the parser also suffices
to run Step on the same bytes after the constructor returns. -/
theorem ReadLayout.ofParser (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old g) (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) : ReadLayout p (base old) vm g data bytes := by
  have layout := ctx.access.layout
  have guard := separate (free _ _ image.guard image.apart)
  have next := separate (free _ _ image.next.2.2.1 image.next.2.2.2)
  have flag := separate (free _ _ env.protectedFlag env.separate)
  have script := separate (free _ _ ctx.backing ctx.outside.1)
  have pointer := separate (free _ _ image.pointer ctx.outside.2.1)
  have records := separate (free _ _ image.records ctx.outside.2.2.1)
  have hits := separate (free _ _ image.hits ctx.outside.2.2.2)
  have obj := separate clear
  have tables : OutsideTables vm 440 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    ⟨engine.apart ctx.backing, engine.apart image.pointer,
      engine.apart image.records, engine.apart image.hits⟩
  refine ⟨images.method.2.1, layout.next, (reuse free images.method).2.2.2, next.1,
    region layout.read env.read, region layout.write env.write,
    Execute.aligned layout.write layout.aligned,
    engine.1.2.1, engine.2.1.field 176 88 (by decide), engine.2.2.1, obj.1,
    ctx.access.guard, guard.1, ?_, ?_, next.2,
    (engine.apart image.next.2.2.1).storeField 176 88 (by decide), env.flag, flag.1,
    (engine.apart env.protectedFlag).storeField 176 88 (by decide),
    ⟨script.1, pointer.1, records.1, hits.1⟩, tables.field 176 88 (by decide),
    obj.2, ⟨script.2, pointer.2, records.2, hits.2⟩, flag.2, ctx.access.lookup⟩
  · rw [nextSlot]
    exact Spend.rvSlot layout.write layout.aligned (by decide) (by decide) (by decide)
  rw [nextSlot]
  exact Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide)

/-- The nested spills and tokenizer stores preserve the links and
receiver pointers written by Execute, its loop and Step. -/
theorem ReadEffects.savedCalls (h : ReadEffects (saved m sp vm ra) out sp vm)
    (apart : DisjointRead sp 296 vm 440) :
    SavedCalls out sp vm ra := by
  have tok := (apart.field 176 88 (by decide)).flip
  have keep (off : Nat) (fits : off + 8 ≤ 296)
      (safe : Apart (sp + 8) (sp + word off) 8) :
      readLE out (sp + word off) 8 =
        readLE (stepStores (saved m sp vm ra) sp vm) (sp + word off) 8 :=
    h _ _ (tok.field off 8 fits) ((below sp).field off 8 fits) safe
  obtain ⟨caller, wrapper, engine, _, _, _⟩ := step_slots m sp vm ra
  exact ⟨(h.slots apart).1,
    (keep 256 (by decide) (DisjointRead.atOffsets _ (by decide))).trans wrapper,
    (h.slots apart).2.1,
    (keep 280 (by decide) (DisjointRead.atOffsets _ (by decide))).trans caller,
    (keep 288 (by decide) (DisjointRead.atOffsets _ (by decide))).trans engine⟩

/-- The call into executeOpcode preserves every live read outside
the original constructor frame. -/
theorem ReadEffects.preserved (h : ReadEffects (saved heap (base old) vm ra) out (base old) vm)
    (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) :
    Preserved live old 296 m out := by
  intro a n alive outside
  obtain ⟨frame, link⟩ := separate (free a n alive outside)
  have tok := (engine.apart alive).storeField 176 88 (by decide)
  exact (h _ _ tok link (frame.storeField 8 8 (by decide))).trans
    (prefix_kept free keep vm ra a n alive outside)

end BtcLean.Impl.ISA.RV64.Execute
