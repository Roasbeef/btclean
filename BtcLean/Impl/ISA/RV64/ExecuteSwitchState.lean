import BtcLean.Impl.ISA.RV64.ExecuteSwitchStep

/-!
  # Memory at the first locking opcode

  Checked claims:
  * Only the tokenizer and four scalar fields within the engine change.
  * All caller slots and existing stack slices survive the tokenizer switch.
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

/-- Every read outside the engine and the 88-byte temporary is unchanged. -/
theorem switched_read {a : Word} {k : Nat}
    (stack : DisjointRead (sp + 120) 88 a k) (engine : DisjointRead vm 440 a k)
    (m : Memory) (data len cap : Word) :
    readLE (switched m sp vm data len cap) a k = readLE m a k :=
  (installed_framed _ _ _ _ _ engine).trans ((readyTemporary_framed _ _ _ _ _ _ _ stack).trans
    (switchedFields_framed _ _ _ _ engine))

/-- The checked stores preserve the saved calls, main header, ordinary push
conditions and protected reads, and reset both counters on script one. -/
theorem switched_state
    (kept : Preserved live old 296 m heap)
    (fields : PushFields heap vm 0) (calls : SavedCalls heap (base old) vm ra)
    (header : SliceAt heap (vm + 288) main (word d) 1003)
    (control : PushControl vm out heap)
    (clear : Clear old vm 440) (free : StackClear live old)
    (engine : Allocated p live old vm 440)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) (bound : d ≤ 1003)
    (data len cap : Word) :
    let after := switched heap (base old) vm data len cap
    Preserved live old 296 m after ∧ PushFields after vm 1 ∧ SavedCalls after (base old) vm ra ∧
      SliceAt after (vm + 288) main (word d) 1003 ∧ PushControl vm out after ∧
      readLE after (vm + 160) 8 = 0 ∧ readLE after (vm + 376) 8 = 0 ∧
      readLE after (vm + 168) 8 = 0 ∧ PriorSlots main d heap after := by
  let after := switched heap (base old) vm data len cap
  have frame := (separate clear).1
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (tok : ∀ j : Fin k, 88 ≤ (off + word j.val - 176).toNat) :
      readLE after (vm + off) k = readLE (switchedFields heap vm) (vm + off) k :=
    (installed_only _ _ _ _ _ (DisjointRead.atOffsets _ tok)).trans
      (readyTemporary_framed _ _ _ _ _ _ _
        (by simpa using (frame.storeField 120 88 (by decide)).field off.toNat k fits))
  have saved (off : Word) (fits : off.toNat + 8 ≤ 296)
      (gap : ∀ i : Fin 8, 88 ≤ (off + word i.val - 120).toNat) :
      readLE after (base old + off) 8 = readLE heap (base old + off) 8 :=
    switched_read (DisjointRead.atOffsets _ gap)
      (by simpa using frame.flip.field off.toNat 8 fits) heap data len cap
  change Preserved live old 296 m after ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a k alive outside
    exact (switched_read ((separate (free a k alive outside)).1.storeField 120 88 (by decide))
      (engine.apart alive) heap data len cap).trans (kept _ _ alive outside)
  · change PushFields after vm 1
    simp (disch := decide) only [PushFields, field, switchedFields, resetCounters,
      DisjointRead.read_field, Scan.read_eight]
    exact ⟨trivial, fields.2⟩
  · change SavedCalls after (base old) vm ra
    simp (disch := decide) only [SavedCalls, saved]
    exact calls
  · change SliceAt after (vm + 288) main (word d) 1003
    simp (disch := decide) only [SliceAt, BitVec.add_assoc, field, switchedFields, resetCounters,
      DisjointRead.read_field]
    simpa only [SliceAt, BitVec.add_assoc] using header
  · change PushControl vm out after
    simp (disch := decide) only [PushControl, field, switchedFields, resetCounters,
      DisjointRead.read_field]
    exact control
  · exact (field 160 8 (by decide) (by decide)).trans (by
      simp (disch := decide) only [switchedFields, resetCounters, DisjointRead.read_field,
        Scan.read_eight])
  · exact (field 376 8 (by decide) (by decide)).trans (by
      simp (disch := decide) only [switchedFields, resetCounters, DisjointRead.read_field,
        Scan.read_eight])
  · exact (field 168 8 (by decide) (by decide)).trans (Scan.read_eight ..)
  intro i hi off fits
  have stack : DisjointRead (base old + 120) 88 main (24 * 1003) := by
    rw [← pushTop, BitVec.add_assoc]
    exact array.storeField 296 88 (by decide)
  apply switched_read
  · simpa [StackPush.slot, word] using
      (stack.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  simpa [StackPush.slot, word] using
    (apart.field (24 * i) 24 (by omega)).field off.toNat 8 fits

end BtcLean.Impl.ISA.RV64.Execute
