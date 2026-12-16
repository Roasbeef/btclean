import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionBuffer

/-!
  # The actual version write request

  Checked claims:
  * The linked method is reached with the actual digest, a
    four-byte slice and the original eight-byte capacity.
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
open BtcLean.Impl.Btcd.RiscV (readLE_store32)

variable {q r : State}


/-- The first dynamic writer call pushes the two-byte instruction's
actual continuation immediately below the body frame. -/
def versionPush (m : Memory) (v : UInt32) : Memory :=
  storeLE 8 (versionBuffer m v) versionSP (btcdAMD64TxEncodeBodyBase + 139)

/-- The body prologue, four-byte copy and writer dispatch are one
checked trace under the digest code permissions. -/
structure VersionCall (v : UInt32) (q d : State) : Prop where
  /-- The call starts at the actual transaction writer entry. -/
  trace : CheckedTrace (hashAccess permissions) q d
  /-- The measured RDX target is the linked SHA method. -/
  pc : d.pc = btcdAMD64ShaWriteBase
  /-- The caller's frame and goroutine are unchanged. -/
  caller : d.regs 4 = versionSP ∧ d.regs 5 = bodySP + 112 ∧ d.regs 14 = 0x6000 ∧
    d.fsBase = q.fsBase ∧ d.regs 46 = 0 ∧ d.regs 47 = 0
  /-- The interface dispatch resolves through the same method register. -/
  target : d.regs 2 = btcdAMD64ShaWriteBase
  /-- The receiver is the initialized object, with the actual four-byte slice. -/
  args : d.regs 0 = hashPtr ∧ d.regs 3 = buffer ∧ d.regs 1 = 4 ∧ d.regs 7 = 8
  /-- Memory is exactly the spill area, version store and new link. -/
  mem : d.mem = versionPush q.mem v

/-- The live method-table slot dispatches the checked version write
to the linked SHA implementation with the original receiver. -/
theorem SerializerAt.versionCall (state : SerializerAt tx i hash sig method ptr x r q) :
    ∃ d, VersionCall tx.body.version q d := by
  obtain ⟨z, prior, site, regs, fs, stored⟩ := state.writeVersion
  have code := versionBuffer_code state.linked tx.body.version
  rw [← stored] at code
  have table : z.regs 3 = writerPtr := by rw [regs]; exact state.call.writer.1
  have target : readLE z.mem (z.regs 3 + 24) 8 = btcdAMD64ShaWriteBase := by
    rw [table, stored, versionBuffer_target, ← state.call.writer.1]
    exact state.table
  obtain ⟨_, d, go, pc, sp, bp, thread, seg, lo, hi, receiver, addr, len, cap, dx, mem⟩ :=
    serializerVersionCall (sp := bodySP) (f := z.flags) (fs := z.fsBase)
      code (SigningSerial.bodyEncoder state.linked).2.1
      (by rw [table]; exact readable (by decide)) (writable (by decide) (by decide))
      (by rw [regs]; rfl) target
  rw [← site] at go
  rw [stored] at mem
  rw [regs] at bp thread lo hi receiver addr cap
  obtain ⟨_, _, gor, _, low, high⟩ := state.call.caller
  exact ⟨d, hashAccess_trace (prior.trans go), pc,
    ⟨sp, bp, thread.trans gor, seg.trans fs, lo.trans low, hi.trans high⟩, dx,
    ⟨receiver.trans state.call.writer.2, addr.trans state.call.slice.1,
      len, cap.trans state.call.slice.2.2⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
