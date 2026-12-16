import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountValue

/-!
  # The RV64 serializer selects the non-witness count method

  Checked claims:
  * The body skips witness detection and sends the measured input count.
  * The sole store resets the witness flag and preserves every argument.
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

/-- The original register arguments and the effect on memory at the count call. -/
structure InputCountCall (n : Nat) (u v : State) : Prop where
  /-- The caller executes the base branch and the actual call. -/
  trace : CheckedTrace permissions u v
  /-- The callee is the CompactSize writer. -/
  pc : v.pc = btcdRV64WriteVarIntBufBase
  /-- The return address follows the call. -/
  link : v.regs 1 = btcdRV64TxEncodeBodyBase + 258
  /-- The frame belongs to the transaction body. -/
  caller : v.regs 2 = bodySP ∧ v.regs 27 = 0x6000
  /-- The original method table and SHA receiver are live. -/
  writer : v.regs 10 = writerPtr ∧ v.regs 11 = hashPtr
  /-- The protocol version and selected input count came from memory. -/
  args : v.regs 12 = 0 ∧ v.regs 13 = word n
  /-- The same eight-byte scratch buffer is available. -/
  slice : v.regs 14 = buffer ∧ v.regs 15 = 8 ∧ v.regs 16 = 8
  /-- Only the witness decision was saved. -/
  mem : v.mem = storeLE 8 u.mem (bodySP + 96) 0

/-- The nil response and saved base encoding lead to a zero witness flag.
The linked call carries all seven reloaded arguments. -/
theorem VersionWritten.countCall {script : Script}
    (state : VersionWritten baseMem method body.version t u)
    (data : SerializerData body i method ptr script u.mem) :
    ∃ v, InputCountCall (inputCount body method) u v := by
  have img := SigningSerial.bodyMethod state.linked
  have mode := state.saved.2.2.2.2.2.1
  have read : Span permissions.readable bodySP 176 := readable (by decide)
  have safe : DisjointRead (bodySP + 96) 8 btcdRV64TxEncodeBodyBase
      btcdRV64TxEncodeBody.size := separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨a, step, pc, top, g, mem⟩ :=
    serializerBase img.1 img.2.1 read (by decide) state.caller.1 safe
      (writable (by decide) (by decide)) state.result.2.1 mode
  rw [← state.pc] at step
  have slots : BodySlots a.mem := by
    rw [mem]
    unfold BodySlots
    simp (disch := decide) only [DisjointRead.read_field]
    exact state.saved
  obtain ⟨_, hdr, tag, obj, p, _, buf, width, space⟩ := slots
  have loaded := img.1.afterStore 8 0 safe
  rw [← mem] at loaded
  obtain ⟨v, jump, target, link, sp, thread, t1, t2, proto, count, addr, n, capacity, same⟩ :=
    serializerInputCount loaded img.2.1 read (by decide) top
      (by rw [hdr]; exact ⟨by decide, readable (by decide)⟩)
  rw [← pc] at jump
  rw [hdr, mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    data.count] at count
  rw [serializerWord a.mem (bodySP + 144), p] at proto
  exact ⟨v, step.trans jump, target, link, ⟨sp, thread.trans (g.trans state.caller.2)⟩,
    ⟨t1.trans tag, t2.trans obj⟩, ⟨proto, count⟩, ⟨addr.trans buf, n.trans width,
      capacity.trans space⟩, same.trans mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
