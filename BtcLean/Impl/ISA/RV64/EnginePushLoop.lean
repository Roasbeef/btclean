import BtcLean.Impl.ISA.RV64.EnginePushPair
import BtcLean.Impl.ISA.RV64.EngineParsed

/-!
  # The marked RV64 engine through allocation and parsing

  The pair allocator must preserve the entire engine, including
  the marker. The script headers occupy a separate allocation,
  and both parser frames miss the two objects.

  Checked claims:
  * The pair allocation and header stores retain the marked model.
  * Each parser call preserves that same model and both headers.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (Keeps word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {sp vm pair script len cap : Word} {s : State} {sig pk : List UInt8}
  {respond : State → Option State}

/-- Preserving all reads inside a marked engine preserves its
complete byte model, including the marker. -/
theorem Marked.after (init : Marked m vm r)
    (keep : ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
      readLE heap (vm + off) n = readLE m (vm + off) n) :
    Marked heap vm r := by
  obtain ⟨before, original, same⟩ := init
  exact ⟨before, original, fun off n fits => (keep off n fits).trans (same off n fits)⟩

private theorem headers (init : Marked m vm r) (engine : Allocated p live sp vm 440)
    (array : Allocated p (withObject live vm 440) sp pair 48)
    (keep : Keeps (withObject live vm 440) m heap) :
    Marked (writeHeaders heap sp pair script len cap r) vm r := by
  apply init.after
  intro off n fits
  refine Eq.trans ?_ (keep.read (by simpa using engine.protectedSpan.field off.toNat n fits))
  apply read_writeHeaders
  · simpa using (engine.2.2.2.flip.storeField 184 8 (by decide)).field off.toNat n fits
  · simpa using (array.apart engine.protectedSpan).field off.toNat n fits

/-- A successful response to the script-pair request reaches
the loop test with the marked engine and the two slice headers. -/
theorem AtMarkedPair.toLoop (env : Setup p live sp m)
    (atCall : AtMarkedPair p live sp vm m r script len cap s)
    (runtime : ObjectRuntime p (withObject live vm 440) respond s sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48) :
    ∃ pair t, ViaObject p (withObject live vm 440) respond sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48
        pair s t ∧ AtLoopWith (fun heap => Marked heap vm r)
          p live sp vm pair m r script len cap t := by
  obtain ⟨call, engine, init, slot, saved, prior⟩ := atCall
  exact call.toLoopWith env engine slot saved prior (headers init engine) runtime

/-- Two complete, bounded slices reach assignment while retaining
the marked engine, the original script headers and caller spills. -/
theorem AtLoopWith.parseMarked (env : Setup p live sp m) (free : StackClear live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (image : ParserImage p live m sp (r 27))
    (first : ParseInput p live m sp (r 27) script cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoopWith (fun heap => Marked heap vm r)
      p live sp vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s (ParsedWith (fun heap => Marked heap vm r)
      p live sp vm pair m r script (word sig.length) cap) := by
  refine start.parsePair env free ?_ array (first.step image env) (second.step image env)
    size sigOk pkOk
  intro cursor i heap out after init
  exact init.after (fun _ _ fits => after.read (engine.field fits))

end BtcLean.Impl.ISA.RV64.NewEngine
