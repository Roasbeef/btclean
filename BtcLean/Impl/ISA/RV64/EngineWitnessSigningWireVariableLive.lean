import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSpill

/-!
  # Live slots around the script prefix

  Checked claims:
  * The original input and counted-byte slots name the effective row.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The two helpers keep the active input, actual script words and stream. -/
structure VariableLive (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (m : Memory) : Prop where
  /-- The original signing input remains current. -/
  held : InputHeld baseMem tx i h sig method ptr n m
  /-- The prior stream and table are available. -/
  ready : WireWriter m prior
  /-- The earlier caller retains its original input. -/
  input : WireInputSlots m (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The counted-byte helper has spilled all three slice words. -/
  slots : VariableSlots m (wireScriptAddress i n method ptr)
    (word held.item.scriptSig.code.val.length) (wireScriptCapacity i n method)

/-- A successful script call sets up the measured count and saves the
payload, preserving the effective input and its complete prior prefix. -/
theorem ScriptInvocation.prefixCall (call : ScriptInvocation baseMem tx i h sig method ptr
    n prior s) :
    ∃ u, CheckedTrace permissions s u ∧
      VariableLive baseMem tx i h sig method ptr n prior u.mem ∧
      CompactEntry wireLengthSP (btcdRV64WriteVarBytesBufBase + 86)
        call.held.item.scriptSig.code.val.length u := by
  have img := SigningSerial.variableMethod call.ready.linked
  have top : s.regs 2 = wireVariableSP + 64 := call.caller.1
  obtain ⟨t, run, pc, stack, g, tab, obj, proto, len, buf, size, room, mem⟩ :=
    variableStart img.1 img.2.1 (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [call.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [call.caller.2, call.ready.guard, top]; decide)
  rw [← call.pc] at run
  obtain ⟨held, ready, input, saved⟩ := call.spill mem
  have code := SigningSerial.variableMethod ready.linked
  obtain ⟨u, step, loc, ret, sp, gor, a, b, c, d, e, f, hcap, same⟩ :=
    variableLength (r := t.regs) code.1 code.2.1
  rw [← pc] at step
  have live : VariableLive baseMem tx i h sig method ptr n prior t.mem := ⟨held, ready, input,
    saved⟩
  exact ⟨u, run.trans step, same.symm ▸ live, loc, ⟨ret, by decide⟩,
    ⟨sp.trans stack, gor.trans (g.trans call.caller.2)⟩,
    ⟨a.trans (tab.trans call.writer.1), b.trans (obj.trans call.writer.2.1)⟩,
    ⟨c.trans (proto.trans call.writer.2.2), d.trans (len.trans call.script.2.1),
      lt_of_le_of_lt call.held.scriptBound (by decide)⟩,
    ⟨e.trans (buf.trans call.bytes.1), f.trans (size.trans call.bytes.2.1),
      hcap.trans (room.trans call.bytes.2.2)⟩, by decide⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
