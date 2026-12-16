import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSlice

/-!
  # The x86-64 payload submission

  Checked claims:
  * The checked count continuation forwards the exact saved script slice to SHA.
  * The pushed link preserves the script, including a zero-length nil slice.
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

/-- The variable writer calls the actual SHA method with the saved
slice, registering a distinct return address from the count. -/
structure PayloadCall (p : Permissions) (src cap : Word) (n : Nat) (s u : State) : Prop where
  /-- The count return leads to this call. -/
  trace : CheckedTrace (hashAccess p) s u
  /-- The real method slot selects SHA Write. -/
  pc : u.pc = btcdAMD64ShaWriteBase ∧ u.regs 2 = btcdAMD64ShaWriteBase
  /-- The return word is below the variable writer. -/
  caller : u.regs 4 = variableSP - 8 ∧ u.regs 14 = 0x6000 ∧
    u.fsBase = s.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The payload is the saved source, length and actual capacity. -/
  args : u.regs 0 = hashPtr ∧ u.regs 3 = src ∧ u.regs 1 = word n ∧ u.regs 7 = cap
  /-- Only the nested link is written. -/
  mem : u.mem = storeLE 8 s.mem (variableSP - 8) (btcdAMD64WriteVarBytesBufBase + 106)

/-- The reached nil result permits the actual method call with the saved slice. -/
theorem VariableCounted.send {fs : Word}
    (state : VariableCounted link src cap n prior fs s)
    (space : TxCopy.Buffers permissions body) :
    ∃ u, PayloadCall space.outputs.grant src cap n s u := by
  have img := SigningSerial.variableMethod state.ready.linked
  obtain ⟨top, _, gor, _, low, high⟩ := state.caller
  obtain ⟨_, _, tab, obj, data, len, bound⟩ := state.slots
  have prev := CloneOutput.prior space
  obtain ⟨_, u, path, pc, target, stack, _, g, seg, lo, hi, ax, bx, cx, di, mem⟩ :=
    variablePayload (p := space.outputs.grant) (r := s.regs) (f := s.flags) (fs := s.fsBase)
      img.1 img.2.1 (cloneRead prev (by decide)) (cloneRead prev (by decide))
      state.ready.table (wireWritable prev (by decide) (by decide)) top state.result.1 tab
  rw [← state.pc] at path
  exact ⟨u, hashAccess_trace path, ⟨pc, target⟩,
    ⟨stack, g.trans gor, seg, lo.trans low, hi.trans high⟩,
    ⟨ax.trans obj, bx.trans data, cx.trans len, di.trans bound⟩, mem⟩

/-- The caller's push is confined to the measured link word. -/
theorem PayloadCall.push (call : PayloadCall p src cap n s u) :
    Framed s.mem u.mem (variableSP - 8) 8 := by
  rw [call.mem]
  exact fun _ _ gap => gap.read_store _ _

/-- The real link does not alter the submitted bytes, even when a nil
argument is supplied for an empty payload. -/
theorem PayloadCall.bytes (call : PayloadCall p src cap payload.length s u)
    (slice : PayloadSlice s.mem src cap payload) :
    ShaReply.argument u.mem (u.regs 3) (u.regs 1) = payload := by
  have clear : DisjointRead (variableSP - 8) 8 src (word payload.length).toNat := by
    rw [slice.len]
    rcases slice.above with empty | above
    · exact fun _ h => by omega
    exact separate (by decide) (slice.below.trans hashPtr.isLt.le)
      (.inl (le_trans (by decide) above))
  rw [call.args.2.1, call.args.2.2.1]
  refine Eq.trans ?_ slice.bytes
  unfold ShaReply.argument
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (call.push.byte clear j.isLt)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
