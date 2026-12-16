import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLiveSum

/-!
  # The measured x86-64 Sum request after transaction serialization

  Checked claims:
  * The incoming pointer is the actual stream and the prefix is nil at the +182 call.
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

/-- The driver submits its current SHA-256 receiver with an empty prefix. -/
structure WireSumRequest (p : Permissions) (bytes : List UInt8) (s : State) : Prop where
  /-- All three saved words and the driver text are live. -/
  held : DriverHeld s.mem
  /-- The stream is read at the measured receiver. -/
  stream : ShaStream.At s.mem (s.regs 0) bytes
  /-- The driver reached the loaded method. -/
  pc : s.pc = btcdAMD64ShaSumBase
  /-- The code is executable in the same post-allocation permissions. -/
  code : Loaded live old s.mem btcdAMD64ShaSumBase btcdAMD64ShaSum
    (UserSpan p.executable btcdAMD64ShaSumBase btcdAMD64ShaSum.size)
  /-- The current register stack holds the checked +182 link. -/
  link : readLE s.mem (s.regs 4) 8 = btcdAMD64DoubleHashRawBase + 182
  /-- The active registers still name the original driver. -/
  caller : s.regs 4 = driverSP ∧ s.regs 5 = driverSP + 104 ∧
    s.regs 14 = 0x6000 ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The original saved pointer supplied this receiver. -/
  ptr : s.regs 0 = hashPtr
  /-- The prefix and both its bounds are zero. -/
  empty : s.regs 3 = 0 ∧ s.regs 1 = 0 ∧ s.regs 7 = 0
  /-- The 120-byte receiver and both service control words are readable. -/
  input : UserSpan p.readable (s.regs 0) 120 ∧ UserSpan p.readable (s.regs 4) 8 ∧
    UserSpan p.readable (s.regs 14 + 16) 8
  /-- The measured guard selects the ordinary 224-byte frame. -/
  room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (s.regs 4 - 96).toNat ∧
    0x7000 + 224 ≤ (s.regs 4).toNat
  /-- The callee may use private bytes below the link and four caller words. -/
  write : UserSpan p.writable 0x7000 (shaScratch (s.regs 4)) ∧
    UserSpan p.writable (s.regs 4 + 8) 32

/-- The actual +165 driver continuation reloads the SHA receiver and
calls Sum with a nil prefix. The RET link does not alias the driver slots. -/
theorem MessageReady.sum (space : TxCopy.Buffers permissions body)
    (state : MessageReady origin prior v) :
    let access := hashAccess space.outputs.grant
    ∃ s, CheckedTrace access v s ∧ WireSumRequest access prior s ∧
      s.fsBase = v.fsBase ∧ Framed v.mem s.mem driverSP 8 := by
  have prev := wirePrior space
  obtain ⟨top, base, gor, lo, hi⟩ := state.caller
  have img := state.held.code
  obtain ⟨_, s, run, pc, sp, bp, thread, fs, low, high, ptr, obj, len, cap, mem⟩ :=
    wireSum (p := hashAccess space.outputs.grant) (r := v.regs)
      (f := v.flags) (fs := v.fsBase) img.1
      (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (by rw [top]; exact cloneRead prev (by decide))
      (by rw [top]; exact wireWritable prev (by decide) (by decide))
  rw [← state.pc] at run
  rw [top, BitVec.add_sub_cancel] at sp mem
  have push : Framed v.mem s.mem driverSP 8 := by
    rw [mem]; exact fun _ _ gap => gap.read_store _ _
  have kept : Core.Heap.Preserved live old 296 v.mem s.mem :=
    fun _ _ held gap => push _ _ (outside (by decide) (by decide) held gap)
  have saved := state.held.after kept (push _ _ (separate (by decide) (by decide) (by decide)))
    fun a start finish => push _ _ (separate (by decide) (finish.trans (by decide))
      (.inl (le_trans (by decide) start)))
  rw [top] at ptr
  have receiver := ptr.trans state.upper.2.2.2.2.1
  have g := thread.trans gor
  refine ⟨s, run, ⟨saved, ?_, pc, wireLoaded space
    (state.data.ready.methods.shaSum.after kept), ?_, ⟨sp, bp.trans base, g, low.trans lo,
      high.trans hi⟩, receiver, ⟨obj, len, cap⟩, ?_, ?_, ?_⟩, fs, push⟩
  · rw [receiver]
    exact state.data.ready.stream.after push (separate (by decide) (by decide) (by decide))
  · rw [sp, mem, readLE_store64]
  · rw [receiver, sp, g]
    exact ⟨cloneRead prev (by decide), cloneRead prev (by decide), cloneRead prev (by decide)⟩
  · rw [g, saved.guard, sp]; decide
  rw [sp]
  exact ⟨wireWritable prev (by decide) (by decide), wireWritable prev (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
