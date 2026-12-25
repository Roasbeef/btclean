import BtcLean.Impl.ISA.X86.ExecutePushFirst

/-!
  # The selected script and dispatch context across x86-64 pushes

  A push changes the tokenizer and the main stack. The script
  selection, alternate stack, conditional depth and dispatch flags
  must still be available when the execution loop calls Step again.

  Checked claims:
  * Both constructor choices provide the initial push context.
  * A checked data push at any available slot preserves that context.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (ScriptIndex scriptCount scriptCount_first)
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

variable {bp index : Word} {w : State} {d slots : Nat}

/-- The engine has selected one of its scripts, has empty
alternate and conditional stacks, and has neither a Taproot
context nor a minimal-data requirement. -/
def PushContext (m : Memory) (vm index : Word) : Prop :=
  readLE m (vm + 152) 8 = index ∧ readLE m (vm + 136) 8 = scriptCount index ∧
    ScriptIndex index ∧ readLE m (vm + 328) 8 = 0 ∧
    readLE m (vm + 424) 8 = 0 ∧ readLE m (vm + 360) 8 = 0 ∧ readLE m (vm + 312) 1 = 0

/-- The first Step call on either selected script has the initial
context for a sequence of data pushes. -/
theorem AtStep.pushContext (entry : AtStep (incoming s.mem (child old) ra)
      (child old) fs vm (r 5) (r 14) t)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (image : ParserImage p live m old (r 14))
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) :
    PushContext t.mem vm (if len = 0 then 1 else 0) := by
  obtain ⟨_, _, _, _, tap, cond, minimal⟩ := entry.pushSetup h image code free clear
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := entry
  have frame : Framed s.mem t.mem (child old) 440 := by
    rw [mem]
    exact beforeStep_framed _ _ _ _ _
  obtain ⟨pair, script, _, alt⟩ := h.headers
  have gap := separate clear
  refine ⟨(frame _ _ (gap.field 152 8 (by decide))).trans script, ?_, ?_, ?_, tap, cond, minimal⟩
  · refine ((frame _ _ (gap.field 136 8 (by decide))).trans ?_).trans
      (scriptCount_first (by split <;> simp)).symm
    simpa [BitVec.add_assoc] using pair.2.1
  · exact .first (by split <;> simp)
  refine (frame _ _ (gap.field 328 8 (by decide))).trans ?_
  simpa [BitVec.add_assoc] using alt.2.1

/-- The original flag word, P2SH marker and witness program
field retain their values in the new engine memory. -/
def PushControl (vm : Word) (m out : Memory) : Prop :=
  readLE out (vm + 0) 4 = readLE m (vm + 0) 4 ∧
  readLE out (vm + 82) 1 = readLE m (vm + 82) 1 ∧
  readLE out (vm + 392) 8 = readLE m (vm + 392) 8

/-- Two successive paths preserving the three fields preserve
them from the original memory. -/
theorem PushControl.trans {heap : Memory} (first : PushControl vm m heap)
    (second : PushControl vm heap out) : PushControl vm m out :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

/-- A push preserves both the dispatch context and the engine
fields needed after the last opcode. -/
theorem PushedSlice.fields
    (done : PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t)
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (away : DisjointRead (StackPush.slot main d) 24 vm 440)
    (apart : DisjointRead sp 440 vm 440) (initial : PushContext s.mem vm index) :
    PushContext t.mem vm index ∧ PushControl vm s.mem t.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := done.back
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (tok : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE t.mem (vm + off) n = readLE s.mem (vm + off) n := by
    have frame : DisjointRead sp 440 (vm + off) n := by
      simpa using apart.field off.toNat n fits
    have slot : DisjointRead (StackPush.slot main d) 24 (vm + off) n := by
      simpa using away.field off.toNat n fits
    rw [mem]
    exact (pushMemory_read (fun i hi => le_trans (by decide) (frame i hi))
      (DisjointRead.atOffsets vm depth) slot _ _ _ _).trans
      (path.kept frame (DisjointRead.atOffsets vm tok))
  simp (disch := decide) only [PushContext, PushControl, same, and_true]
  exact initial

/-- The tokenizer, opcode and dispatch writes leave the push
context unchanged at every depth below the stack capacity. -/
theorem PushedSlice.context
    (done : PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t)
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (apart : DisjointRead sp 440 vm 440) (initial : PushContext s.mem vm index) :
    PushContext t.mem vm index := by
  exact (done.fields path (space.away.storeField (24 * d) 24 space.fits) apart initial).1

end BtcLean.Impl.ISA.X86.Execute
