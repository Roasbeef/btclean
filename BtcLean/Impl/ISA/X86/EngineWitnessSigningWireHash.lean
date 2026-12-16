import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireFrames

/-!
  # The measured x86-64 outpoint hash call

  Checked claims:
  * The checked first-byte read and live interface supply the actual 32-byte slice.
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

/-- The SHA call receives the first 32 bytes of the specific effective
row, with the input and outpoint caller links retained. -/
structure WireHashCall (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (u : State) : Prop where
  /-- The checked writer preserves the active cursor. -/
  held : InputHeld tx i hash sig method ptr q n u.mem
  /-- The previous hash stream and saved words remain available. -/
  state : PointLive tx i hash sig method ptr q n
    (SerializerInputs.bytes held.ctx.effective n) u.mem
  /-- The indirect target is the original SHA code. -/
  pc : u.pc = btcdAMD64ShaWriteBase ∧ u.regs 2 = btcdAMD64ShaWriteBase
  /-- The return word identifies the subsequent error test. -/
  link : readLE u.mem (u.regs 4) 8 = btcdAMD64WriteOutPointBufBase + 66
  /-- The SHA write is called from the live outpoint frame. -/
  caller : u.regs 4 = wireHashSP ∧ u.regs 5 = wirePointSP + 32 ∧ u.regs 14 = 0x6000 ∧
    u.fsBase = q.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The outpoint hash is passed in place with length and capacity 32. -/
  args : u.regs 0 = hashPtr ∧ u.regs 3 = TxCopy.row (TxCopy.position i n method.toUInt32) ∧
    u.regs 1 = 32 ∧ u.regs 7 = 32

/-- The checked method-slot load and indirect call use the actual row,
leave both frames intact and save the exact outpoint continuation. -/
theorem PointInvocation.hashCall (inv : PointInvocation tx i hash sig method ptr q n t) :
    ∃ u, CheckedTrace (hashAccess inv.held.ctx.space.outputs.grant) t u ∧
      WireHashCall tx i hash sig method ptr q n u := by
  have img := SigningSerial.pointMethod inv.ready.linked
  have prior := CloneOutput.prior inv.held.ctx.space
  obtain ⟨top, _, gor, tls, low, high⟩ := inv.caller
  obtain ⟨_, v, first, pc, regs, seg, mem⟩ :=
    wirePointStart (p := inv.held.ctx.space.outputs.grant) (sp := wirePointSP)
      (r := t.regs) (f := t.flags) (fs := t.fsBase) img.1 img.2.1
      (wireWritable prior (by decide) (by decide))
      (by rw [gor]; exact cloneRead prior (by decide))
      (by rw [gor, inv.ready.guard]; decide) top
  rw [← inv.pc] at first
  have live := inv.live mem
  have sp : v.regs 4 = wirePointSP := by rw [regs]; rfl
  have row : v.regs 6 = TxCopy.row (TxCopy.position i n method.toUInt32) := by
    rw [regs]; exact inv.record
  have tab : v.regs 0 = writerPtr := by rw [regs]; exact inv.writer.1
  have dst := SigningSerial.pointMethod live.ready.linked
  obtain ⟨_, u, go, target, dx, stack, bp, g, fs, lo, hi, ptr, src, len, cap, kept⟩ :=
    wireHash (p := inv.held.ctx.space.outputs.grant) (r := v.regs) (f := v.flags)
      (fs := v.fsBase) dst.1 dst.2.1 (by rw [row]; exact inv.held.firstByte)
      (by rw [tab]; exact cloneRead prior (by decide)) (by rw [tab]; exact live.ready.table)
      (by rw [sp]; exact wireWritable prior (by decide) (by decide))
  rw [← pc] at go
  rw [sp] at stack kept
  have push : Framed v.mem u.mem wireHashSP 8 := by
    rw [kept]
    exact fun _ _ gap => gap.read_store _ _
  have frame := WireFrame.stack push (by decide) (by decide)
  have held := live.held.after frame (by decide)
  refine ⟨u, hashAccess_trace (first.trans go), held,
    ⟨held, live.ready.stack push (by decide) (by decide),
      live.point.keep frame (by decide), live.input.keep frame (by decide)⟩,
    ⟨target, dx⟩, ?_, ?_, ?_, src.trans row, len, cap⟩
  · rw [stack, kept, readLE_store64]
  · rw [regs] at bp g lo hi
    exact ⟨stack, bp, g.trans gor, fs.trans (seg.trans tls), lo.trans low, hi.trans high⟩
  rw [regs] at ptr
  exact ptr.trans inv.writer.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
