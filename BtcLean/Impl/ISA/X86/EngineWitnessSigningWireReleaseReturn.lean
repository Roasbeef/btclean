import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireReleaseBack

/-!
  # The outer x86-64 transaction encoder return

  Checked claims:
  * The two nil result words come from the actual disarmed frame.
  * The signed method, complete stream and paired writer reach the linked callback.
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

/-- The reached callback has both nil error words, the whole body
in its running SHA state and the saved method and writer. -/
structure EncoderReturned (origin : Memory) (method : UInt8)
    (prior : List UInt8) (v : State) : Prop where
  /-- The live service code and receiver still represent the transmitted bytes. -/
  data : ReleaseData origin v.mem prior
  /-- The actual transaction encoder link leads to the callback continuation. -/
  pc : v.pc = btcdAMD64CalcSignatureHashFuncBase + 60
  /-- Both error words from transaction encoding are nil. -/
  result : v.regs 0 = 0 ∧ v.regs 3 = 0
  /-- The caller has its original frame and thread. -/
  caller : v.regs 4 = encodeSP + 8 ∧ v.regs 5 = encodeSP + 64 ∧
    v.regs 14 = 0x6000 ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- The method word in the original callback is unchanged. -/
  tag : (readLE v.mem (encodeSP + 56) 4).truncate 32 = method.toUInt32.toBitVec
  /-- The earlier interface pair and both driver links are intact. -/
  upper : CallbackSlots v.mem

/-- The measured return actually reloads both errors and restores
the signing callback with its tag and live interface. -/
theorem Released.finish (state : Released origin method prior u) (prev : permissions.Within p) :
    ∃ v, Returns p u (· = v) ∧ EncoderReturned origin method prior v ∧ v.fsBase = u.fsBase := by
  have img := SigningSerial.encoder state.data.ready.linked
  obtain ⟨sp, _, gor, low, high⟩ := state.caller
  obtain ⟨slots, _, nil, err⟩ := state.slots
  obtain ⟨before, v, path, fetch, step, pc, top, bp, thread, fs, lo, hi, mem, ax, bx⟩ :=
    wireDeferReturn (p := p) (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (btcdAMD64CalcSignatureHashFuncBase + 60) img.1
      (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (cloneRead prev (by decide)) sp slots.link (by decide)
  rw [← state.pc] at path
  exact ⟨v, ⟨before, v, path, fetch, step, rfl⟩, ⟨mem.symm ▸ state.data, pc,
    ⟨ax.trans nil, bx.trans err⟩, ⟨top, bp.trans slots.saved, thread.trans gor,
      lo.trans low, hi.trans high⟩, mem.symm ▸ slots.tag, mem.symm ▸ slots.upper⟩, fs⟩

/-- Every private send response has both checked returns on its actual
incoming frames, with the same permission set and segment base. -/
theorem ReleaseRequest.finish (req : ReleaseRequest origin method prior k)
    (space : TxCopy.Buffers permissions body) (scratch : Memory) :
    let access := hashAccess space.outputs.grant
    ∃ t u v, Sent access scratch k t ∧ Returns access t (· = u) ∧
      Returns access u (· = v) ∧ EncoderReturned origin method prior v ∧ v.fsBase = k.fsBase := by
  have prev := wirePrior space
  obtain ⟨t, sent⟩ := req.answer space scratch
  obtain ⟨u, back, released, seg⟩ := req.back prev sent
  obtain ⟨v, ret, state, fs⟩ := released.finish prev
  exact ⟨t, u, v, sent, back, ret, state, fs.trans seg⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
