import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordUpdate

/-!
  # The two x86-64 four-byte writer returns

  Checked claims:
  * The actual link and saved BP return each writer with both error words nil.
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

/-- In either frame the sender restores the measured link and BP,
propagates both nil words and leaves the new stream unchanged. -/
theorem WireWordWritten.exit (space : TxCopy.Buffers permissions body)
    (sent : WireWordWritten space.outputs.grant seq field prior scratch s v)
    (ret : readLE v.mem (wireWordSP seq + if seq then 80 else 40) 8 = link)
    (canonical : link.toNat < 2 ^ 47) :
    ∃ z, Returns (hashAccess space.outputs.grant) v (· = z) ∧ z.pc = link ∧
      z.regs 4 = wireWordSP seq + (if seq then 88 else 48) ∧
      z.regs 5 = readLE v.mem (wireWordSP seq + if seq then 72 else 32) 8 ∧
      z.regs 14 = 0x6000 ∧ z.fsBase = s.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0 ∧
      z.mem = v.mem ∧ z.regs 0 = 0 ∧ z.regs 3 = 0 := by
  obtain ⟨top, gor, seg, low, high⟩ := sent.caller
  have image := SigningSerial.wordMethod sent.ready.linked seq
  have prev := CloneOutput.prior space
  obtain ⟨before, z, path, fetch, step, pc, back, saved, thread, fs, lo, hi, mem, tag, obj⟩ :=
    wireWordReturn (p := hashAccess space.outputs.grant) (f := v.flags) (fs := v.fsBase)
      seq link image.1 (image.2.1.mono (fun a h => ⟨h.1, .inl (prev.1 a h.2)⟩))
      (cloneRead (p := space.outputs.grant) prev (by cases seq <;> decide)) top ret canonical
  rw [← sent.pc] at path
  exact ⟨z, ⟨before, z, path, fetch, step, rfl⟩, pc, back, saved, thread.trans gor,
    fs.trans seg, lo.trans low, hi.trans high, mem, tag.trans sent.result.1,
    obj.trans sent.result.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
