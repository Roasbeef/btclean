import BtcLean.Impl.ISA.X86.EngineWitnessSigningAssertion
import BtcLean.Impl.ISA.WriterTable

/-!
  # The digest-to-writer assertion service

  Checked claims:
  * A guarded miss for this exact pointer and interface can return
    the linked Write slot, allowing both spills and private scratch.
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

/-- The dynamic writer table occupies a fresh 32 bytes after the digest. -/
def writerPtr : Word := window 6 + 1408

/-- The assertion routine spills both actual input words. Its
private scratch starts below the saved +140 link. -/
def writerSpills (scratch : Memory) (d : State) : Memory :=
  let m := storeLE 8 d.mem (d.regs 4 + 8) (d.regs 0)
  clobber (storeLE 8 m (d.regs 4 + 16) (d.regs 3)) scratch (d.regs 4)

/-- The runtime returns an interface table naming the target from
the assertion and the Write method from the existing hash table. -/
def writerMemory (scratch : Memory) (d : State) : Memory :=
  WriterTable.write (writerSpills scratch d) writerPtr
    (readLE d.mem (d.regs 0 + 8) 8) (d.regs 3) (readLE d.mem (btcdAMD64HashITabBase + 56) 8)

/-- Model one successful type assertion without cache publication.
The runtime's private metadata is opaque. This case only concerns
the linked digest pointer and writer interface, with the current
startup cache and the received link. No hash operation is supplied. -/
def writerReply (scratch : Memory) (d : State) : Option State :=
  if d.pc = btcdAMD64TypeAssertBase ∧
      d.regs 4 = driverSP ∧ readLE d.mem (d.regs 4) 8 = btcdAMD64DoubleHashRawBase + 140 ∧
      d.regs 14 = 0x6000 ∧ (readLE d.mem (d.regs 14 + 16) 8).toNat < driverSP.toNat ∧
      d.regs 0 = btcdAMD64WriterAssertBase ∧ d.regs 3 = btcdAMD64ShaDigestPointerTypeBase ∧
      readLE d.mem (d.regs 0) 8 = btcdAMD64EmptyAssertCache ∧
      readLE d.mem btcdAMD64EmptyAssertCache 8 = 0 ∧
      readLE d.mem (btcdAMD64EmptyAssertCache + 8) 8 = 0 ∧
      readLE d.mem (d.regs 0 + 8) 8 = btcdAMD64WriterTypeBase ∧
      readLE d.mem (d.regs 0 + 16) 1 = 1 ∧
      readLE d.mem (btcdAMD64HashITabBase + 8) 8 = d.regs 3 ∧
      readLE d.mem (btcdAMD64HashITabBase + 56) 8 = btcdAMD64ShaWriteBase then
    some (resume d writerPtr (writerMemory scratch d))
  else none

/-- The actual linked CALL preserves the expected service link. -/
theorem WriterRequest.link (req : WriterRequest z d) :
    readLE d.mem (d.regs 4) 8 = btcdAMD64DoubleHashRawBase + 140 := by
  rw [req.caller.1, req.mem, readLE_store64]

/-- Each reached request satisfies the service guards with any
contents of the private lower stack. -/
theorem WriterRequest.reply (req : WriterRequest z d) (scratch : Memory) :
    writerReply scratch d = some (resume d writerPtr (writerMemory scratch d)) := by
  have info := req.methods.writer
  obtain ⟨ax, bx⟩ := req.args
  obtain ⟨sp, _, thread, _⟩ := req.caller
  refine ite_eq_left ⟨req.pc, sp, req.link, thread, by rw [thread, req.guard]; decide, ax, bx,
    ?_, req.methods.cache.1, req.methods.cache.2.1, ?_, ?_, info.concrete.trans bx.symm,
    info.write⟩
  · rw [ax, info.cache]
  · rw [ax, info.target]
  rw [ax, info.canFail]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
