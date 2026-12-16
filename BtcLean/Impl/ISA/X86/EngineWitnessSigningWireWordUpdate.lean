import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordRequest

/-!
  # Appending an x86-64 index or sequence word

  Checked claims:
  * Every private stack choice leads to the same measured four-byte extension.
  * The field write and the SHA helper preserve both live caller words.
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

variable {seq : Bool} {field : UInt32}

/-- A measured SHA call and reply with the caller's saved stack and
the receiver's full incoming prefix retained. -/
structure WireWordWritten (p : Permissions) (seq : Bool) (field : UInt32)
    (prior : List UInt8) (scratch : Memory) (s v : State) : Prop where
  /-- The two checked fragments and the service have one common request. -/
  path : ∃ u, WireWordSend p seq field s u ∧
    ShaWriteRequest (hashAccess p) (wireWordLink seq) prior (Codec.encode field) u ∧
    ShaWriteGrant scratch (wireWordLink seq) prior (Codec.encode field) u v
  /-- The stream now contains exactly the extra four bytes. -/
  ready : WireWriter v.mem (prior ++ Codec.encode field)
  /-- The caller from its saved BP through its upper arguments is protected. -/
  frame : WireFrame s.mem v.mem (wireLimit seq)
  /-- The response reached the actual call's continuation. -/
  pc : v.pc = wireWordLink seq
  /-- The callee popped the link and preserved thread and vector state. -/
  caller : v.regs 4 = wireWordSP seq ∧ v.regs 14 = 0x6000 ∧
    v.fsBase = s.fsBase ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- Both error words are nil. -/
  result : v.regs 3 = 0 ∧ v.regs 1 = 0

/-- The actual transmission of either scratch word appends its encoding
and restores the corresponding caller for every private SHA stack. -/
theorem WireWordPort.transmit {row : Word} (port : WireWordPort body seq field prior row s)
    (room : prior.length + 4 < 2 ^ 64) (scratch : Memory) :
    ∃ v, WireWordWritten port.space.outputs.grant seq field prior scratch s v := by
  obtain ⟨u, send⟩ := port.send
  have request := send.request port room
  obtain ⟨v, reply⟩ := request.grant scratch
  obtain ⟨top, gor, seg, low, high⟩ := send.caller
  obtain ⟨sp, _, g, fs, lo, hi⟩ := reply.caller
  have lower : 0x7000 ≤ (wireWordSP seq - 8).toNat := by cases seq <;> decide
  have upper : (wireWordSP seq - 8).toNat + 40 ≤ serializerSP.toNat := by cases seq <;> decide
  have frame := wireKept (reply.effect top send.args.1) lower upper
    (by cases seq <;> decide : (wireWordSP seq - 8).toNat + 40 ≤ wireLimit seq)
  rw [top, BitVec.sub_add_cancel] at sp
  exact ⟨v, ⟨u, send, request, reply⟩,
    (send.writer port.ready).append reply top send.args.1 lower upper,
    send.kept.trans frame, reply.pc,
    ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩, reply.result.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
