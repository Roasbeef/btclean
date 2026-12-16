import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordFill

/-!
  # The x86-64 four-byte writer call

  Checked claims:
  * Each measured word passes through its linked store and indirect call under the input grant.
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

/-- The scratch word is written before the nested return word. -/
def wordPushed (m : Memory) (seq : Bool) (field : UInt32) : Memory :=
  storeLE 8 (storeLE 4 m buffer (field.toBitVec.zeroExtend 64))
    (wireWordSP seq - 8) (wireWordLink seq)

/-- The executable transfer into SHA Write for an input word. -/
structure WireWordSend (p : Permissions) (seq : Bool) (field : UInt32) (s u : State) : Prop where
  /-- The whole argument path is checked under these permissions. -/
  trace : CheckedTrace (hashAccess p) s u
  /-- The measured target register contains the reached writer. -/
  pc : u.pc = btcdAMD64ShaWriteBase ∧ u.regs 2 = btcdAMD64ShaWriteBase
  /-- The caller stack, thread and vector are current. -/
  caller : u.regs 4 = wireWordSP seq - 8 ∧ u.regs 14 = 0x6000 ∧
    u.fsBase = s.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The receiver consumes a four-byte slice with capacity eight. -/
  args : u.regs 0 = hashPtr ∧ u.regs 3 = buffer ∧ u.regs 1 = 4 ∧ u.regs 7 = 8
  /-- Only the new payload and link have been stored. -/
  mem : u.mem = wordPushed s.mem seq field

private theorem wordAbove {row : Word} (port : WireWordPort body seq field prior row s)
    (frame : Framed s.mem heap buffer 8) :
    readLE heap (wireWordSP seq + if seq then 88 else 48) 8 = writerPtr ∧
    readLE heap (wireWordSP seq + if seq then 96 else 56) 8 = hashPtr := by
  refine ⟨(frame _ _ ?_).trans port.saved.1, (frame _ _ ?_).trans port.saved.2.1⟩
  all_goals cases seq <;> exact separate (by decide) (by decide) (by decide)

/-- Both guarded payloads reach the exact dispatched SHA method.
The scratch write preserves the two earlier interface words. -/
theorem WireWordPort.send {row : Word} (port : WireWordPort body seq field prior row s) :
    ∃ u, WireWordSend port.space.outputs.grant seq field s u := by
  obtain ⟨t, first, loc, top, gor, seg, low, high, addr, room, mem⟩ := port.fill
  have before := CloneOutput.prior port.space
  have frame : Framed s.mem t.mem buffer 8 := mem.symm ▸ wireWord_frame _ _
  have ready := port.ready.fill frame
  have img := SigningSerial.wordMethod ready.linked seq
  obtain ⟨table, obj⟩ := wordAbove port frame
  obtain ⟨_, u, step, pc, target, sp, _, g, fs, lo, hi, ax, bx, cx, di, stored⟩ :=
    wireWordCall (p := port.space.outputs.grant) (r := t.regs) (f := t.flags)
      (fs := t.fsBase) seq img.1 img.2.1 (cloneRead before (by cases seq <;> decide))
      (cloneRead before (by decide)) ready.table
      (wireWritable before (by cases seq <;> decide) (by cases seq <;> decide)) top table
  rw [← loc] at step
  rw [mem] at stored
  exact ⟨u, hashAccess_trace (first.trans step), ⟨pc, target⟩,
    ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩,
    ⟨ax.trans obj, bx.trans addr, cx, di.trans room⟩, stored⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
