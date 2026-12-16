import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferClosure

/-!
  # Loading the x86-64 release arguments

  Checked claims:
  * The actual channel and bounds are reloaded from the entered closure.
  * The first element word and saved BP are outside the caller link.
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

/-- The active deferred routine has saved BP and copied the pointer
from the real captured slice before storing either bound. -/
structure ReleaseStart (origin : Memory) (method : UInt8)
    (prior : List UInt8) (a : State) : Prop where
  /-- The same writer and methods remain live. -/
  data : ReleaseData origin a.mem prior
  /-- The saved caller words are unchanged. -/
  slots : ReleaseSlots method a.mem
  /-- The next store writes the length. -/
  pc : a.pc = btcdAMD64TxEncodeDeferBase + 35
  /-- The release restores its caller through these two words. -/
  links : readLE a.mem (releaseSP + 40) 8 = serializerSP + 152 ∧
    readLE a.mem (releaseSP + 48) 8 = btcdAMD64TxEncodeBase + 348
  /-- The reached first store supplies the original buffer. -/
  head : readLE a.mem (releaseSP + 16) 8 = buffer
  /-- The live argument and the remaining stores use the captured fields. -/
  args : a.regs 0 = SerializerChannel.channel ∧ a.regs 6 = 8 ∧ a.regs 7 = 8
  /-- The release frame and thread are live. -/
  caller : a.regs 4 = releaseSP ∧ a.regs 5 = releaseSP + 40 ∧
    a.regs 14 = 0x6000 ∧ a.regs 46 = 0 ∧ a.regs 47 = 0

/-- The original guard admits the no-growth release. Its BP save
cannot change the submitted channel or any argument byte. -/
theorem ReleaseEntry.start (entry : ReleaseEntry origin method prior s)
    (prev : permissions.Within p) :
    ∃ a, CheckedTrace p s a ∧ ReleaseStart origin method prior a ∧ a.fsBase = s.fsBase := by
  have img := SigningSerial.release entry.data.ready.linked
  obtain ⟨sp, bp, gor, low, high⟩ := entry.caller
  obtain ⟨dx, channel, head, len, cap⟩ := entry.args
  have guard : UserSpan p.readable (s.regs 14 + 16) 8 := by
    rw [gor]
    exact cloneRead prev (by decide)
  have room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (releaseSP + 48).toNat := by
    rw [gor, entry.data.ready.guard]
    decide
  obtain ⟨_, a, path, pc, top, base, thread, fs, lo, hi, arg, si, di, mem⟩ :=
    wireDeferStart (f := s.flags) (fs := s.fsBase) img.1
      (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (wireWritable prev (by decide) (by decide)) (cloneRead prev (by decide)) guard room sp dx
  rw [← entry.pc] at path
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))] at arg si di mem
  rw [bp] at mem
  have frame : Framed s.mem a.mem releaseSP 48 := by
    rw [mem]
    apply Framed.write (by decide)
    apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  refine ⟨a, path, ⟨entry.data.stack frame (by decide) (by decide),
    entry.slots.keep frame (by decide), pc, ⟨?_, ?_⟩, ?_,
    ⟨arg.trans channel, si.trans len, di.trans cap⟩, top, base, thread.trans gor,
    lo.trans low, hi.trans high⟩, fs⟩
  · rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      readLE_store64]
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)), entry.link]
  rw [mem, Scan.read_eight]
  exact head

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
