import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePermit

/-!
  # Returning from the x86-64 script writer

  Checked claims:
  * After the payload the variable helper uses its measured link.
  * The receiver retains the count and the caller-supplied bytes.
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

/-- The SHA reply preserves the saved return word and BP. The helper
uses those actual values while forwarding the two zero error words. -/
theorem PayloadWritten.exit (space : TxCopy.Buffers permissions body)
    (done : PayloadWritten space.outputs.grant src cap prior payload scratch s v)
    (saved : VariableSlots s.mem link src cap payload.length)
    (canonical : link.toNat < 2 ^ 47) :
    ∃ z, Returns (hashAccess space.outputs.grant) v (· = z) ∧ z.pc = link ∧
      z.regs 4 = wireInputSP ∧ z.regs 5 = wireInputSP + 72 ∧ z.regs 14 = 0x6000 ∧
      z.fsBase = s.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0 ∧ z.mem = v.mem ∧
      z.regs 0 = 0 ∧ z.regs 3 = 0 := by
  obtain ⟨top, gor, seg, low, high⟩ := done.caller
  have image := SigningSerial.variableMethod done.ready.linked
  have prev := CloneOutput.prior space
  have kept := saved.keep done.frame le_rfl
  obtain ⟨before, z, path, fetch, step, pc, back, bp, thread, fs, lo, hi, mem, tag, obj⟩ :=
    variableReturn (p := hashAccess space.outputs.grant) (f := v.flags) (fs := v.fsBase)
      link image.1 (image.2.1.mono (fun a h => ⟨h.1, .inl (prev.1 a h.2)⟩))
      (cloneRead (p := space.outputs.grant) prev (by decide)) top kept.2.1 canonical
  rw [← done.pc] at path
  exact ⟨z, ⟨before, z, path, fetch, step, rfl⟩, pc, back, bp.trans kept.1, thread.trans gor,
    fs.trans seg, lo.trans low, hi.trans high, mem, tag.trans done.result.1,
    obj.trans done.result.2⟩

/-- The script payload call and checked caller return follow its count
on the same trace and live SHA receiver. -/
structure VariableUpdate (p : Permissions) (link src cap fs : Word)
    (prior payload : List UInt8) (scratch : Memory) (s z : State) : Prop where
  /-- The entered variable writer and its measured payload reply lead to the RET. -/
  path : VariableCounted link src cap payload.length prior fs s ∧
    ∃ v, PayloadWritten p src cap (prior ++ CompactSize.encode (UInt64.ofNat payload.length))
      payload scratch s v ∧ Returns (hashAccess p) v (· = z)
  /-- The upper words and all transaction fields survive. -/
  frame : WireFrame s.mem z.mem (variableSP + 56).toNat
  /-- The receiver contains the previous stream followed by the counted script. -/
  ready : WireWriter z.mem (prior ++ CompactSize.encode (UInt64.ofNat payload.length) ++ payload)
  /-- The script writer returned to its actual caller. -/
  pc : z.pc = link
  /-- The caller stack, thread and zero vector are restored. -/
  caller : z.regs 4 = wireInputSP ∧ z.regs 5 = wireInputSP + 72 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = fs ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- Both words of the caller error are nil. -/
  result : z.regs 0 = 0 ∧ z.regs 3 = 0

/-- Once the actual count has been transmitted the saved slice supplies
the next write and the checked variable helper returns through its outer link. -/
theorem VariableCounted.transmit {fs : Word}
    (state : VariableCounted link src cap payload.length prior fs s)
    (space : TxCopy.Buffers permissions body) (slice : PayloadSlice s.mem src cap payload)
    (canonical : link.toNat < 2 ^ 47)
    (fits : (prior ++ CompactSize.encode (UInt64.ofNat payload.length)).length +
      payload.length < 2 ^ 64) (scratch : Memory) :
    ∃ z, VariableUpdate space.outputs.grant link src cap fs prior payload scratch s z := by
  obtain ⟨u, call⟩ := state.send space
  obtain ⟨v, done⟩ := call.write space state.ready slice fits scratch
  obtain ⟨z, ret, pc, top, bp, g, tls, low, high, mem, ok⟩ :=
    done.exit space state.slots canonical
  exact ⟨z, ⟨state, v, done, ret⟩, mem.symm ▸ done.frame, mem.symm ▸ done.ready, pc,
    ⟨top, bp, g, tls.trans state.caller.2.2.2.1, low, high⟩, ok⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
