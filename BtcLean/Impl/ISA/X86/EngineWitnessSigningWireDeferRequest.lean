import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferStart

/-!
  # The x86-64 buffer return request

  Checked claims:
  * Both slice bounds and the channel pointer come from the linked closure.
  * The guarded call supplies the original allocator result to the empty channel.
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

/-- The release passes the original 8/8 element to the nonblocking
send routine at its checked link and keeps both caller frames. -/
structure ReleaseRequest (origin : Memory) (method : UInt8)
    (prior : List UInt8) (k : State) : Prop where
  /-- The same hash, pool and allocation methods remain live. -/
  data : ReleaseData origin k.mem prior
  /-- The outer encoder still has both original errors and its caller. -/
  slots : ReleaseSlots method k.mem
  /-- The call reaches the linked nonblocking send. -/
  pc : k.pc = btcdAMD64SelectSendBase
  /-- The top word points back into the deferred routine. -/
  link : readLE k.mem (k.regs 4) 8 = btcdAMD64TxEncodeDeferBase + 55
  /-- The next return restores the outer BP and caller PC. -/
  saved : readLE k.mem (releaseSP + 40) 8 = serializerSP + 152 ∧
    readLE k.mem (releaseSP + 48) 8 = btcdAMD64TxEncodeBase + 348
  /-- The second argument is the address of the captured slice copy. -/
  element : k.regs 3 = releaseSP + 16
  /-- The reached arguments admit the private empty-pool send. -/
  put : SerializerChannel.Send k.mem btcdAMD64BinarySerializer
    (k.regs 3) (k.regs 0) none 1 (some buffer)
  /-- The stack, BP and thread reflect the linked call. -/
  caller : k.regs 4 = releaseSP - 8 ∧ k.regs 5 = releaseSP + 40 ∧
    k.regs 14 = 0x6000 ∧ k.regs 46 = 0 ∧ k.regs 47 = 0

/-- The two length stores and nested return link leave the first
word intact. All three readbacks justify the scoped send. -/
theorem ReleaseStart.request (entry : ReleaseStart origin method prior a)
    (prev : permissions.Within p) :
    ∃ k, CheckedTrace p a k ∧ ReleaseRequest origin method prior k ∧ k.fsBase = a.fsBase := by
  have img := SigningSerial.release entry.data.ready.linked
  obtain ⟨sp, bp, gor, low, high⟩ := entry.caller
  obtain ⟨ax, si, di⟩ := entry.args
  obtain ⟨_, k, path, pc, top, base, thread, fs, lo, hi, arg, bx, mem⟩ :=
    wireDeferSend (r := a.regs) (f := a.flags) (fs := a.fsBase) img.1
      (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (wireWritable prev (by decide) (by decide)) (wireWritable prev (by decide) (by decide)) sp
  rw [← entry.pc] at path
  rw [si, di] at mem
  have frame : Framed a.mem k.mem (releaseSP - 8) 48 := by
    intro addr width gap
    erw [mem, (gap.storeField 0 8 (by decide)).read_store,
      (gap.storeField 40 8 (by decide)).read_store, (gap.storeField 32 8 (by decide)).read_store]
  have data := entry.data.stack frame (by decide) (by decide)
  refine ⟨k, path, ⟨data, entry.slots.keep frame (by decide), pc, ?_, ?_, bx, ?_,
    top, base.trans bp, thread.trans gor, lo.trans low, hi.trans high⟩, fs⟩
  · rw [mem, top, Scan.read_eight]
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)),
      frame _ _ (separate (by decide) (by decide) (by decide))]
    exact entry.links
  apply SerializerChannel.put data.pool.channel (arg.trans ax)
  all_goals rw [bx, mem]
  · iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact entry.head
  · iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact Scan.read_eight _ _ _
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
