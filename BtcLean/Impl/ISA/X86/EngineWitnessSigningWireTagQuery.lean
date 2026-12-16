import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagSlots

/-!
  # The measured x86-64 uint32 size request

  Checked claims:
  * The original type and method pointer reach the linked size helper under the four grants.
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

/-- The actual arguments and continuation at the size helper. -/
structure TagSize (origin : Memory) (method : UInt8) (prior : List UInt8) (a : State) : Prop where
  /-- The installed methods and live receiver persist. -/
  data : ReleaseData origin a.mem prior
  /-- The earlier caller links remain intact. -/
  upper : CallbackSlots a.mem
  /-- The outer binary writer has saved the actual arguments. -/
  slots : TagSlots method a.mem
  /-- The measured call enters the size helper. -/
  pc : a.pc = btcdAMD64BinaryDataSizeBase
  /-- The measured return continues at the size test. -/
  link : readLE a.mem (tagSP - 8) 8 = btcdAMD64BinaryWriteBase + 85
  /-- The live stack and goroutine retain their correct registers. -/
  caller : a.regs 4 = tagSP - 8 ∧ a.regs 5 = tagSP + 200 ∧
    a.regs 14 = 0x6000 ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- The size helper receives the uint32 descriptor and method pointer. -/
  args : a.regs 0 = btcdAMD64Uint32TypeBase ∧ a.regs 3 = encodeSP + 60

/-- The binary writer takes the checked guard and reaches its
measured size call with the actual type and method pointer. -/
theorem TagEntry.query (entry : TagEntry origin method prior s)
    (space : TxCopy.Buffers permissions body) :
    ∃ a, CheckedTrace (hashAccess space.outputs.grant) s a ∧
      TagSize origin method prior a ∧ a.fsBase = s.fsBase := by
  have prev := wirePrior space
  have img := wireLoaded space entry.data.pool.binaryWrite
  obtain ⟨sp, _, gor, low, high⟩ := entry.caller
  obtain ⟨_, t, start, addr, top, bp, thread, seg, lo, hi, typ, ptr, mem⟩ :=
    wireTagSave (p := hashAccess space.outputs.grant) (r := s.regs) (f := s.flags)
      (fs := s.fsBase) (sp := tagSP) img.1 img.2.1
      (wireWritable prev (by decide) (by decide)) (by rw [gor]; exact cloneRead prev (by decide))
      (by rw [gor, entry.data.ready.guard]; decide) sp
  rw [← entry.pc] at start
  have frame : Framed s.mem t.mem tagSP 264 := mem.symm ▸ tagSaved_frame _ _ _
  have data := entry.data.stack frame (by decide) (by decide)
  have upper := entry.upper.keep frame (by decide)
  have slots : TagSlots method t.mem := mem.symm ▸ entry.saved
  obtain ⟨_, a, call, pc, stack, base, g, fs, l, h, ax, bx, out⟩ :=
    wireTagSize (p := hashAccess space.outputs.grant) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) data.pool.binaryWrite.1 img.2.1
      (wireWritable prev (by decide) (by decide)) top
  rw [← addr] at call
  have push : Framed t.mem a.mem (tagSP - 8) 8 := by
    rw [out]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨a, start.trans call, ⟨data.stack push (by decide) (by decide),
    upper.keep push (by decide), slots.keep push (by decide), pc, ?_,
    ⟨stack, base.trans bp, g.trans (thread.trans gor),
      l.trans (lo.trans low), h.trans (hi.trans high)⟩,
    ⟨ax.trans (typ.trans entry.value.1), bx.trans (ptr.trans entry.value.2.1)⟩⟩,
    fs.trans seg⟩
  rw [out]
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
