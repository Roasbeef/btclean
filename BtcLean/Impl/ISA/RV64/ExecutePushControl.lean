import BtcLean.Impl.ISA.RV64.ExecutePushItem

/-!
  # Script control fields preserved by RV64 data pushes.

  The terminal Step and CheckErrorCondition use the original
  flags, P2SH marker and witness-program pointer. The engine
  stores during the push loop miss these fields.

  Checked claims:
  * The initial call to Step preserves all three fields.
  * Tokenization, dispatch and the next index store preserve them.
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

/-- The flags, P2SH marker and witness program retain their
values from the constructor throughout the data push loop. -/
def PushControl (vm : Word) (m out : Memory) : Prop :=
  readLE out (vm + 0) 4 = readLE m (vm + 0) 4 ∧
  readLE out (vm + 82) 1 = readLE m (vm + 82) 1 ∧
  readLE out (vm + 392) 8 = readLE m (vm + 392) 8

/-- Preserving the engine fields composes across any two steps. -/
theorem PushControl.trans {out : Memory} (x : PushControl vm m heap)
    (y : PushControl vm heap out) : PushControl vm m out :=
  ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩

/-- The ordinal update leaves the engine control fields intact. -/
theorem PushControl.ordinalStore (vm next : Word) (m : Memory) :
    PushControl vm m (storeLE 8 m (vm + 160) next) := by
  simp (disch := decide) only [PushControl, DisjointRead.read_field, and_self]

/-- Execute's first call to Step retains the constructor's flags,
P2SH marker and witness-program pointer. -/
theorem AtStep.control (entry : AtStep s.mem (base old) vm ra g step)
    (clear : Clear old vm 440) : PushControl vm s.mem step.mem := by
  have stored : Framed s.mem step.mem (base old) 296 := by
    rw [entry.2.2.2.2.2]
    exact saved_framed _ _ _ _
  have same (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440) :
      readLE step.mem (vm + off) k = readLE s.mem (vm + off) k :=
    stored _ _ (by simpa using (separate clear).1.field off.toNat k fits)
  simp (disch := decide) only [PushControl, same, and_self]

/-- The Step stores, tokenizer, opcode calls and depth increment
leave all three control fields at their incoming values. -/
theorem AfterPush.control {out : Memory}
    (done : AfterPush heap (dispatchBase old) vm main g data d 1003 pos n token t)
    (effects : ReadEffects out heap (base old) vm)
    (h : PushStack p (dispatchBase old) vm main d 1003) (clear : Clear old vm 440) :
    PushControl vm out t.mem := by
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (depth : ∀ j : Fin k, 8 ≤ (off + word j.val - 296).toNat)
      (token : ∀ j : Fin k, 88 ≤ (off + word j.val - 176).toNat) :
      readLE t.mem (vm + off) k = readLE out (vm + off) k := by
    obtain ⟨stack, link⟩ := separate (clear.field fits)
    rw [mem]
    exact (afterPayload_read (by simpa using h.clear.field off.toNat k fits)
      (DisjointRead.atOffsets vm depth) (by simpa using h.slot.2.2.2.1.field off.toNat k fits)
      _ _ _ _).trans (effects.keep stack link (DisjointRead.atOffsets vm token))
  simp (disch := decide) only [PushControl, field, and_self]

end BtcLean.Impl.ISA.RV64.Execute
