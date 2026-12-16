import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagRestored

/-!
  # The x86-64 serializer writes the method last

  Checked claims:
  * The interface call receives exactly the four bytes from PutUint32 under the original grant.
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

variable {sp : Word} {origin : Memory}

/-- The actual SHA-256 writer receives the last four bytes of the preimage. -/
structure TagWriter (origin : Memory) (p : Permissions) (method : UInt8) (prior : List UInt8)
    (t : State) : Prop where
  /-- The previous transaction bytes still occupy the measured stream. -/
  held : TagHeld origin p method prior t.mem
  /-- The selected target is the writer method. -/
  pc : t.pc = btcdAMD64ShaWriteBase
  /-- The caller has pushed its actual +215 link. -/
  link : readLE t.mem (tagSP - 8) 8 = btcdAMD64BinaryWriteBase + 215
  /-- The stack and thread registers still select the active writer. -/
  caller : t.regs 4 = tagSP - 8 ∧ t.regs 5 = tagSP + 200 ∧
    t.regs 14 = 0x6000 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The slice covers precisely the newly allocated word. -/
  args : t.regs 0 = hashPtr ∧ t.regs 3 = tagPtr ∧ t.regs 1 = 4 ∧ t.regs 7 = 4
  /-- The measured bytes encode the original uint32 method. -/
  bytes : ShaReply.argument t.mem (t.regs 3) (t.regs 1) = Codec.encode method.toUInt32

/-- The checked store, two returns and linked writer call present the
original method bytes to the receiver holding the complete transaction. -/
theorem TagMethod.write (space : TxCopy.Buffers permissions body)
    (entry : TagMethod origin (hashAccess space.outputs.grant) method prior k) :
    let access := hashAccess space.outputs.grant
    ∃ s u v t, CheckedTrace access k s ∧ Returns access s (· = u) ∧
      Returns access u (· = v) ∧ CheckedTrace access v t ∧
      TagWriter origin access method prior t ∧ t.fsBase = k.fsBase := by
  obtain ⟨s, u, v, run, ret, back, held, pc, top, base, gor, segment, lo, hi, val⟩ :=
    entry.restore space
  have prev := wirePrior space
  have img := wireLoaded space held.data.pool.binaryWrite
  obtain ⟨_, _, tab, recv, _⟩ := held.slots
  obtain ⟨_, t, send, pos, sp, bp, thread, fs, low, high, obj, ptr, len, cap, mem⟩ :=
    wireTagSend (p := hashAccess space.outputs.grant) (r := v.regs) (sp := tagSP)
      (f := v.flags) (fs := v.fsBase) img.1 img.2.1 (cloneRead prev (by decide))
      (by rw [tab]; exact cloneRead prev (by decide))
      (wireWritable prev (by decide) (by decide)) top
      (by rw [tab]; exact held.data.ready.table)
  rw [← pc] at send
  have push : Framed v.mem t.mem (tagSP - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have dst := ptr.trans held.ptr
  have size := len.trans held.count
  refine ⟨s, u, v, t, run, ret, back, send, ⟨held.stack push (by decide) (by decide),
    pos, ?_, ⟨sp, bp.trans base, thread.trans gor, low.trans lo, high.trans hi⟩,
    ⟨obj.trans recv, dst, size, cap.trans held.count⟩, ?_⟩, fs.trans segment⟩
  · rw [mem, readLE_store64]
  rw [dst, size]
  apply SerializerWord.read32
  rw [push _ _ (separate (by decide) (by decide) (by decide))]
  exact val

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
