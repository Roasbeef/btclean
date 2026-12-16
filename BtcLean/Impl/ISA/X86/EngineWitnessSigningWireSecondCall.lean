import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSumFrame

/-!
  # The actual x86-64 second SHA-256 arguments

  Checked claims:
  * The earlier checked image receives the unmodified first digest at +187.
  * Hashing that measured slice gives the independent signature hash.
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

open BtcLean.Script.Sighash

/-- The second SHA primitive receives the first digest from the same driver. -/
structure SecondCall (p : Permissions) (prior : List UInt8) (u : State) : Prop where
  /-- The original signing and driver slots remain live. -/
  held : DriverHeld u.mem
  /-- The call targets the existing one-shot primitive. -/
  pc : u.pc = btcdAMD64Sha256Base
  /-- The original one-shot routine remains executable under the active grants. -/
  code : Loaded live old u.mem btcdAMD64Sha256Base btcdAMD64Sha256
    (UserSpan p.executable btcdAMD64Sha256Base btcdAMD64Sha256.size)
  /-- The measured return address points into the driver. -/
  link : readLE u.mem (u.regs 4) 8 = btcdAMD64DoubleHashRawBase + 187
  /-- The live caller stack and thread are unchanged. -/
  caller : u.regs 4 = driverSP ∧ u.regs 5 = driverSP + 104 ∧
    u.regs 14 = 0x6000 ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- Both bounds are the measured 32 bytes. -/
  slice : u.regs 0 = sumPtr ∧ u.regs 3 = 32 ∧ u.regs 1 = 32
  /-- The current input slice consists of the exact first digest. -/
  argument : ShaReply.argument u.mem (u.regs 0) (u.regs 3) = Sha256.sha256 prior
  /-- The source, return link and guard are readable. -/
  access : UserSpan p.readable (u.regs 0) (u.regs 3).toNat ∧
    UserSpan p.readable (u.regs 4) 8 ∧ UserSpan p.readable (u.regs 14 + 16) 8
  /-- The ordinary 192-byte frame fits the measured guard. -/
  room : (readLE u.mem (u.regs 14 + 16) 8).toNat < (u.regs 4 - 64).toNat ∧
    0x7000 + 192 ≤ (u.regs 4).toNat
  /-- The service can write private bytes, the output and three spill slots. -/
  write : UserSpan p.writable 0x7000 (shaScratch (u.regs 4)) ∧
    UserSpan p.writable (u.regs 4 + 8) 56
  /-- The actual input is outside the result and spill words. -/
  apart : DisjointRead (u.regs 4 + 8) 56 (u.regs 0) (u.regs 3).toNat

/-- The reached +182 call forwards the same fresh slice.
Its link changes neither the input nor either higher frame. -/
theorem WireSumGrant.submit (grant : WireSumGrant p scratch prior s t)
    (prev : permissions.Within p) :
    ∃ u, CheckedTrace p t u ∧ SecondCall p prior u ∧
      u.fsBase = t.fsBase ∧ Framed t.mem u.mem driverSP 8 := by
  obtain ⟨top, base, gor, lo, hi⟩ := grant.caller
  have img := grant.held.code
  obtain ⟨_, u, run, pc, sp, bp, thread, fs, low, high, ptr, len, cap, mem⟩ :=
    wireSecond (p := p) (r := t.regs) (f := t.flags) (fs := t.fsBase) img.1
      (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (by rw [top]; exact wireWritable prev (by decide) (by decide))
  rw [← grant.pc] at run
  rw [top, BitVec.add_sub_cancel] at sp mem
  have push : Framed t.mem u.mem driverSP 8 := by
    rw [mem]; exact fun _ _ gap => gap.read_store _ _
  have kept : Core.Heap.Preserved live old 296 t.mem u.mem :=
    fun _ _ held gap => push _ _ (outside (by decide) (by decide) held gap)
  have held := grant.held.after kept (push _ _ (separate (by decide) (by decide) (by decide)))
    fun a start finish => push _ _ (separate (by decide) (finish.trans (by decide))
      (.inl (le_trans (by decide) start)))
  have source := ptr.trans grant.slice.1
  have width := len.trans grant.slice.2.1
  have g := thread.trans gor
  refine ⟨u, run, ⟨held, pc, ?_, ?_, ⟨sp, bp.trans base, g, low.trans lo, high.trans hi⟩,
    ⟨source, width, cap.trans grant.slice.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩, fs, push⟩
  · obtain ⟨text, ex, span⟩ := held.sha256
    exact ⟨text, ex.mono (fun a h => ⟨h.1, prev.1 a h.2⟩), span⟩
  · rw [sp, mem, readLE_store64]
  · rw [ptr, len, ← grant.argument, grant.slice.1, grant.slice.2.1,
      ShaReply.argument, ShaReply.argument]
    have away : DisjointRead driverSP 8 sumPtr 32 := separate (by decide) (by decide) (by decide)
    apply congrArg List.ofFn
    funext j
    exact congrArg UInt8.ofBitVec (push.byte away j.isLt)
  · rw [source, width, sp, g]
    exact ⟨grant.fresh.1.2.1, cloneRead prev (by decide), cloneRead prev (by decide)⟩
  · rw [sp, g, held.guard]; decide
  · rw [sp]
    exact ⟨wireWritable prev (by decide) (by decide), wireWritable prev (by decide) (by decide)⟩
  rw [sp, source, width]
  exact separate (by decide) (by decide) (by decide)

/-- Applying SHA to the reached input bytes gives the independent signing digest. -/
theorem SecondCall.digest {tag : UInt32} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle tag ∧ tx.body.outputs.val.length ≤ i))
    (call : SecondCall p (legacyPreimage code tx.body i tag) u) :
    Sha256.sha256 (ShaReply.argument u.mem (u.regs 0) (u.regs 3)) =
      (legacy code tx i tag).val := by
  rw [call.argument, legacy_eq_digest _ _ valid
    (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
