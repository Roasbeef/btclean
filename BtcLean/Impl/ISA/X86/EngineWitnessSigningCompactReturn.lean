import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactLinks

/-!
  # The checked count epilogue

  Checked claims:
  * The writer response restores the two protected words at the measured return.
  * The caller resumes with the extended digest and nil error.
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

/-- Each reached count epilogue returns to its actual caller. -/
structure CompactExit (sp link : Word) (s u v : State) : Prop where
  /-- The checked suffix ends with the selected RET. -/
  run : Returns (hashAccess permissions) u (· = v)
  /-- The current continuation is the recovered return word. -/
  pc : v.pc = link
  /-- The callee pops its caller's link and restores BP, TLS, thread and vector. -/
  caller : v.regs 4 = sp + 8 + 48 ∧ v.regs 5 = s.regs 5 ∧ v.regs 14 = 0x6000 ∧
    v.fsBase = s.fsBase ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- Both words of the writer error are zero. -/
  result : v.regs 0 = 0 ∧ v.regs 3 = 0
  /-- The return block performs no stores. -/
  mem : v.mem = u.mem

/-- Both caller words, the actual reply, the current instruction image
and the earlier sender give the checked return and the resulting stream. -/
theorem CompactSend.finish (sent : CompactSend sp n s t)
    (entry : CompactEntry sp link n s) (ready : WireWriter t.mem prior)
    (reply : ShaWriteGrant scratch (compactLink (word n)) prior payload t u) :
    ∃ v, CompactExit sp link s u v ∧ WireWriter v.mem (prior ++ payload) := by
  obtain ⟨top, _, g, fs, lo, hi⟩ := sent.caller
  obtain ⟨stack, _, gor, tls, low, high⟩ := reply.caller
  have frame := reply.effect top sent.args.1
  obtain ⟨bp, ret⟩ := (sent.links entry).after entry frame
  have up := entry.room.2
  have down := entry.room.1
  have live := ready.append reply top sent.args.1 (by omega) (by omega)
  have image := SigningSerial.countEncoder live.linked
  rw [top] at stack
  have limit : serializerSP.toNat ≤ 0x9000 := by decide
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  obtain ⟨before, v, path, fetch, step, pc, back, saved, thread, seg, zl, zh, mem, tag, obj⟩ :=
    compactReturn (p := hashAccess permissions) (f := u.flags) (fs := u.fsBase) (word n) link
      image.1 (image.2.1.mono (fun _ h => ⟨h.1, .inl h.2⟩))
      (readable (by omega)) stack ret entry.saved.2
  rw [← reply.pc] at path
  exact ⟨v, ⟨⟨before, v, path, fetch, step, rfl⟩, pc,
    ⟨back, saved.trans bp, thread.trans (gor.trans g), seg.trans (tls.trans fs),
      zl.trans (low.trans lo), zh.trans (high.trans hi)⟩,
    ⟨tag.trans reply.result.2.1, obj.trans reply.result.2.2⟩, mem⟩, mem.symm ▸ live⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
