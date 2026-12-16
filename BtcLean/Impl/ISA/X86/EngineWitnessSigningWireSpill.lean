import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireVariable

/-!
  # The nested script length call on x86-64

  Checked claims:
  * The guard and real argument saves preserve the script, writer and caller link.
  * The measured script length and original buffer reach the nested call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

variable {src cap : Word}

/-- The actual CompactSize request is below the saved script arguments. -/
structure VariableRequest (link src cap : Word) (n : Nat) (prior : List UInt8)
    (s u : State) : Prop where
  /-- The variable writer follows the guarded prologue and reaches the nested call. -/
  path : CheckedTrace permissions s u
  /-- The count request has the original script length and correct return link. -/
  count : CompactEntry lengthSP (btcdAMD64WriteVarBytesBufBase + 61) n u
  /-- The saved BP and TLS still identify the same caller. -/
  caller : u.regs 5 = variableSP + 56 ∧ u.fsBase = s.fsBase
  /-- The original script and return link are saved. -/
  slots : VariableSlots u.mem link src cap n
  /-- The outer writer still has its saved BP and return link. -/
  frame : WireFrame s.mem u.mem (wireInputSP + 72).toNat
  /-- No payload has been fed into the SHA state by these steps. -/
  ready : WireWriter u.mem prior

/-- After saving the actual slice and caller link the variable writer
passes that same length and the original buffer to the count writer. -/
theorem VariableEntry.spill (entry : VariableEntry link src cap n s)
    (live : WireWriter s.mem prior) (small : n < 2 ^ 32) :
    ∃ u, VariableRequest link src cap n prior s u := by
  have img := SigningSerial.variableMethod live.linked
  obtain ⟨top, _, gor, low, high⟩ := entry.caller
  obtain ⟨_, t, start, pc, regs, tls, mem⟩ :=
    wireVariableStart (p := permissions) (sp := variableSP) (r := s.regs)
      (f := s.flags) (fs := s.fsBase) img.1 img.2.1 (writable (by decide) (by decide))
      (by rw [gor]; exact readable (by decide)) (by rw [gor, live.guard]; decide) top
  rw [← entry.pc] at start
  have frame : Framed s.mem t.mem variableSP 128 := mem.symm ▸ sliceSaved_frame _ _ _
  have held := live.stack frame (by decide) (by decide)
  have slots : VariableSlots t.mem link src cap n := mem.symm ▸ entry.slots
  have dst := SigningSerial.variableMethod held.linked
  have sp : t.regs 4 = variableSP := by rw [regs]; rfl
  obtain ⟨_, u, call, loc, stack, bp, g, seg, lo, hi, tab, obj, value, addr, len, room, store⟩ :=
    variableLength (p := permissions) (r := t.regs) (f := t.flags)
      (fs := t.fsBase) dst.1 dst.2.1 (by rw [sp]; exact writable (by decide) (by decide))
  rw [← pc] at call
  rw [sp] at stack store
  have push : Framed t.mem u.mem (variableSP - 8) 8 := by
    rw [store]
    exact fun _ _ gap => gap.read_store _ _
  have below := WireFrame.stack push (by decide) (by decide)
  refine ⟨u, start.trans call, ⟨loc, ⟨?_, by decide⟩, ⟨stack, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, small⟩, ?_, by decide⟩, ⟨?_, seg.trans tls⟩,
    slots.keep below (by decide), ?_, held.stack push (by decide) (by decide)⟩
  · rw [stack, store, readLE_store64]
  · rw [regs] at g; exact g.trans gor
  · rw [regs] at lo; exact lo.trans low
  · rw [regs] at hi; exact hi.trans high
  · rw [regs] at tab; exact tab.trans entry.writer.1
  · rw [regs] at obj; exact obj.trans entry.writer.2.1
  · rw [regs] at value; exact value.trans entry.script.2.1
  · rw [regs] at addr len room
    exact ⟨addr.trans entry.bufferArgs.1, len.trans entry.bufferArgs.2.1,
      room.trans entry.bufferArgs.2.2⟩
  · rw [regs] at bp; exact bp
  exact ((WireFrame.stack frame (by decide) (by decide)).restrict (by decide)).trans
    (below.restrict (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
