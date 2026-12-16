import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagFast

/-!
  # The active x86-64 fast encoder

  Checked claims:
  * The original argument words, saved BP and +177 link survive both spill groups.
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

/-- Both nested caller frames can be restored from these words. -/
structure FastLive (origin : Memory) (p : Permissions) (method : UInt8)
    (prior : List UInt8) (m : Memory) : Prop where
  /-- The binary writer retains its own measured state. -/
  held : TagHeld origin p method prior m
  /-- The fast encoder saves the binary writer's actual frame pointer. -/
  bp : readLE m (fastSP + 192) 8 = tagSP + 200
  /-- The original pushed +177 link survives. -/
  link : readLE m (fastSP + 200) 8 = btcdAMD64BinaryWriteBase + 177

/-- The guard, initial saves and non-nil branch use the reached
frame and preserve the arguments that determine the uint32 switch. -/
theorem TagHeld.activate (space : TxCopy.Buffers permissions body)
    (held : TagHeld origin (hashAccess space.outputs.grant) method prior s.mem)
    (entry : s.pc = btcdAMD64BinaryFastBase)
    (link : readLE s.mem (tagSP - 8) 8 = btcdAMD64BinaryWriteBase + 177)
    (sp : s.regs 4 = tagSP - 8) (base : s.regs 5 = tagSP + 200) (gor : s.regs 14 = 0x6000)
    (low : s.regs 46 = 0) (high : s.regs 47 = 0) (args : FastArgs s.regs) :
    let access := hashAccess space.outputs.grant
    ∃ t, CheckedTrace access s t ∧ FastLive origin access method prior t.mem ∧
      t.pc = btcdAMD64BinaryFastBase + 115 ∧ t.regs 4 = fastSP ∧
      t.regs 5 = fastSP + 192 ∧ t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ FastArgs t.regs := by
  have prev := wirePrior space
  have img := wireLoaded space held.data.pool.binaryFast
  obtain ⟨_, a, start, addr, top, bp, thread, seg, lo, hi, ptr, len, cap, order, obj,
      typ, value, mem⟩ :=
    wireTagPrologue (p := hashAccess space.outputs.grant) (r := s.regs)
      (sp := fastSP) (f := s.flags) (fs := s.fsBase) img.1 img.2.1
      (wireWritable prev (by decide) (by decide)) (by rw [gor]; exact cloneRead prev (by decide))
      (by rw [gor, held.data.ready.guard]; decide) sp
  rw [← entry] at start
  have frame : Framed s.mem a.mem fastSP 264 := mem.symm ▸ fastSaved_frame _ _ _
  have live := held.stack frame (by decide) (by decide)
  obtain ⟨p, n, c, tab, recv, desc, arg⟩ := args
  obtain ⟨_, t, step, pc, regs, fs, out⟩ :=
    wireTagInspect (p := hashAccess space.outputs.grant) (r := a.regs)
      (f := a.flags) (fs := a.fsBase) live.data.pool.binaryFast.1 img.2.1
      (by rw [top]; exact wireWritable prev (by decide) (by decide)) (typ.trans desc)
  rw [← addr] at step
  rw [top] at out
  have last : Framed a.mem t.mem (fastSP + 208) 40 := out.symm ▸ fastSpills_frame _ _ _
  refine ⟨t, start.trans step, ⟨live.stack last (by decide) (by decide), ?_, ?_⟩,
    pc, ?_⟩
  · rw [last _ _ (separate (by decide) (by decide) (by decide)), mem, fastSaved]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, base]
  · rw [last _ _ (separate (by decide) (by decide) (by decide)), mem, fastSaved]
    simp (disch := decide) only [DisjointRead.read_field]
    exact link
  rw [regs]
  exact ⟨top, bp, thread.trans gor, fs.trans seg, lo.trans low, hi.trans high,
    ptr.trans p, len.trans n, cap.trans c, order.trans tab, obj.trans recv,
    typ.trans desc, value.trans arg⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
