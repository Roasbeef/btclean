import BtcLean.Impl.ISA.RV64.ExecutePushFirst
import BtcLean.Impl.ISA.RV64.ExecuteNopContext

/-!
  # RV64 state shared by consecutive data pushes

  A push appends an item and advances the tokenizer. It leaves
  the selected script, branch status, alternate stack and charge
  unchanged. The first script may be the unlocking script or the
  locking script, according to the unlocking script's length.

  Checked claims:
  * The first Step sees these engine fields from NewEngine.
  * A subsequent successful Next call preserves those fields,
    the three saved caller slots and the protected input memory.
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

/-- The engine remains on the selected script with an empty
alternate stack and no conditional, Taproot or minimal-push checks. -/
def PushFields (m : Memory) (vm index : Word) : Prop :=
  readLE m (vm + 152) 8 = index ∧ readLE m (vm + 136) 8 = scriptCount index ∧
  readLE m (vm + 424) 8 = 0 ∧ readLE m (vm + 360) 8 = 0 ∧
  readLE m (vm + 312) 1 = 0 ∧ readLE m (vm + 328) 8 = 0

/-- Step starts on the script selected by the returned constructor,
with the alternate stack empty and ordinary data pushes enabled. -/
theorem AtStep.pushFields
    (entry : AtStep s.mem (base old) vm ra g step)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (clear : Clear old vm 440) :
    PushFields step.mem vm (if len = 0 then 1 else 0) := by
  have separate := (separate clear).1
  obtain ⟨_, tap, depth, minimal⟩ := entry.pushContext success separate
  have stored : Framed s.mem step.mem (base old) 296 := by
    rw [entry.2.2.2.2.2]
    exact saved_framed _ _ _ _
  obtain ⟨scripts, idx, _, alternate⟩ := success.headers
  have keep (off : Word) (fits : off.toNat + 8 ≤ 440) :
      readLE step.mem (vm + off) 8 = readLE s.mem (vm + off) 8 :=
    stored _ _ (by simpa using separate.field off.toNat 8 fits)
  have two : readLE s.mem (vm + 136) 8 = 2 := by simpa [BitVec.add_assoc] using scripts.2.1
  exact ⟨(keep 152 (by decide)).trans idx,
    (keep 136 (by decide)).trans (two.trans (scriptCount_first (by split <;> simp)).symm),
    tap, depth, minimal,
    (keep 328 (by decide)).trans (by simpa [BitVec.add_assoc] using alternate.2.1)⟩

/-- The Step spills and linked tokenizer writes miss the selected
script index, execution checks and alternate depth. -/
theorem ReadEffects.pushFields
    (effects : ReadEffects heap t.mem (base old) vm)
    (fields : PushFields heap vm index) (clear : Clear old vm 440) :
    PushFields t.mem vm index := by
  have keep (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (safe : ∀ i : Fin k, 88 ≤ (off + word i.val - 176).toNat) :
      readLE t.mem (vm + off) k = readLE heap (vm + off) k := by
    obtain ⟨stack, link⟩ := separate (clear.field fits)
    exact effects.keep stack link (DisjointRead.atOffsets vm safe)
  simp (disch := decide) only [PushFields, keep]
  exact fields

/-- Another invocation of Step refreshes its own link and receiver
and preserves the three older loop and wrapper slots. -/
theorem ReadEffects.refreshCalls (effects : ReadEffects heap t.mem sp vm)
    (calls : LoopCalls heap sp vm ra) (apart : DisjointRead sp 296 vm 440) :
    SavedCalls t.mem sp vm ra := by
  have tok := (apart.field 176 88 (by decide)).flip
  have keep (off : Nat) (fits : off + 8 ≤ 296)
      (safe : Apart (sp + 8) (sp + word off) 8) :
      readLE t.mem (sp + word off) 8 = readLE (stepStores heap sp vm) (sp + word off) 8 :=
    effects _ _ (tok.field off 8 fits) ((below sp).field off 8 fits) safe
  have saved := calls.refreshed
  exact ⟨(effects.slots apart).1,
    (keep 256 (by decide) (DisjointRead.atOffsets _ (by decide))).trans saved.2.1,
    (effects.slots apart).2.1,
    (keep 280 (by decide) (DisjointRead.atOffsets _ (by decide))).trans saved.2.2.2.1,
    (keep 288 (by decide) (DisjointRead.atOffsets _ (by decide))).trans saved.2.2.2.2⟩

/-- A repeated successful read cannot disturb any protected range
outside the original constructor frame. -/
theorem ReadEffects.refreshLive (effects : ReadEffects heap t.mem (base old) vm)
    (kept : Preserved live old 296 m heap) (free : StackClear live old)
    (engine : Allocated p live old vm 440) :
    Preserved live old 296 m t.mem := by
  intro a k alive away
  obtain ⟨frame, link⟩ := separate (free a k alive away)
  exact (effects.keep frame link ((engine.apart alive).storeField 176 88 (by decide))).trans
    (kept _ _ alive away)

end BtcLean.Impl.ISA.RV64.Execute
