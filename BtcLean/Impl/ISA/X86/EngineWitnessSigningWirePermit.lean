import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePayload

/-!
  # The x86-64 script SHA request

  Checked claims:
  * Each permitted slice supplies all required bounds, including the nil case.
  * The payload measured at the caller is the one submitted to SHA.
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

/-- The submitted slice is disjoint from the receiver and the
private stack. Its actual length and every byte come from the caller. -/
theorem PayloadCall.request (space : TxCopy.Buffers permissions body)
    (call : PayloadCall space.outputs.grant src cap payload.length s u)
    (ready : WireWriter s.mem prior) (slice : PayloadSlice s.mem src cap payload)
    (fits : prior.length + payload.length < 2 ^ 64) :
    ShaWriteRequest (hashAccess space.outputs.grant) (btcdAMD64WriteVarBytesBufBase + 106)
      prior payload u := by
  obtain ⟨obj, addr, len, capacity⟩ := call.args
  have live := ready.stack call.push (by decide) (by decide)
  refine live.request space call.pc.1 ?_ call.caller.1 call.caller.2.1 (by decide) (by decide)
    obj ?_ ?_ ?_ ?_ ?_ (call.bytes slice) fits
  · rw [call.caller.1, call.mem, readLE_store64]
  · rw [addr, len, slice.len]
    exact cloneRead (CloneOutput.prior space) (slice.below.trans (by decide))
  · rw [len, slice.len, capacity]; exact slice.size
  · rw [addr, len, slice.len]; exact slice.above
  · rw [addr, len, slice.len]; exact slice.below.trans (by decide)
  rw [addr, len, slice.len]
  exact separate (by decide) (slice.below.trans hashPtr.isLt.le) (.inr slice.below)

/-- A successful payload return reaches the actual continuation and
preserves the saved variable writer words. -/
structure PayloadWritten (p : Permissions) (src cap : Word) (prior payload : List UInt8)
    (scratch : Memory) (s v : State) : Prop where
  /-- The checked call, request and response agree at the method. -/
  path : ∃ u, PayloadCall p src cap payload.length s u ∧
    ShaWriteRequest (hashAccess p) (btcdAMD64WriteVarBytesBufBase + 106) prior payload u ∧
    ShaWriteGrant scratch (btcdAMD64WriteVarBytesBufBase + 106) prior payload u v
  /-- SHA now contains the submitted bytes following the whole preceding prefix. -/
  ready : WireWriter v.mem (prior ++ payload)
  /-- Both caller words and the input or output record survive. -/
  frame : WireFrame s.mem v.mem (variableSP + 56).toNat
  /-- The entered method returns to the actual continuation. -/
  pc : v.pc = btcdAMD64WriteVarBytesBufBase + 106
  /-- The restored top and thread state come from this call. -/
  caller : v.regs 4 = variableSP ∧ v.regs 14 = 0x6000 ∧ v.fsBase = s.fsBase ∧
    v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- Both error words are nil. -/
  result : v.regs 3 = 0 ∧ v.regs 1 = 0

/-- Every private stack choice admits the measured reply. Neither the
pushed link nor the SHA spills touch the outer saved words. -/
theorem PayloadCall.write (space : TxCopy.Buffers permissions body)
    (call : PayloadCall space.outputs.grant src cap payload.length s u)
    (ready : WireWriter s.mem prior) (slice : PayloadSlice s.mem src cap payload)
    (fits : prior.length + payload.length < 2 ^ 64) (scratch : Memory) :
    ∃ v, PayloadWritten space.outputs.grant src cap prior payload scratch s v := by
  have ask := call.request space ready slice fits
  obtain ⟨v, reply⟩ := ask.grant scratch
  obtain ⟨top, gor, seg, low, high⟩ := call.caller
  obtain ⟨sp, _, g, fs, lo, hi⟩ := reply.caller
  have frame := WireFrame.stack call.push (by decide) (by decide)
  have live := ready.stack call.push (by decide) (by decide)
  rw [top, BitVec.sub_add_cancel] at sp
  exact ⟨v, ⟨u, call, ask, reply⟩, live.append reply top call.args.1 (by decide) (by decide),
    (frame.restrict (by decide)).trans
      (wireKept (reply.effect top call.args.1) (by decide) (by decide) (by decide)),
    reply.pc, ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩, reply.result.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
