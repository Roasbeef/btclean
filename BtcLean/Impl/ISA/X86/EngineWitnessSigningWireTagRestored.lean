import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagStore

/-!
  # The x86-64 encoder returns with the four measured bytes

  Checked claims:
  * Both consecutive returns restore the saved BP and earlier uint32 writer.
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

/-- The two linked RETs restore the actual binary writer with both
the tag buffer and the complete transaction stream unchanged. -/
theorem TagMethod.restore (space : TxCopy.Buffers permissions body)
    (entry : TagMethod origin (hashAccess space.outputs.grant) method prior k) :
    let access := hashAccess space.outputs.grant
    ∃ s u v, CheckedTrace access k s ∧ Returns access s (· = u) ∧
      Returns access u (· = v) ∧ TagHeld origin access method prior v.mem ∧
      v.pc = btcdAMD64BinaryWriteBase + 177 ∧ v.regs 4 = tagSP ∧ v.regs 5 = tagSP + 200 ∧
      v.regs 14 = 0x6000 ∧ v.fsBase = k.fsBase ∧ v.regs 46 = 0 ∧ v.regs 47 = 0 ∧
      (readLE v.mem tagPtr 4).truncate 32 = method.toUInt32.toBitVec := by
  obtain ⟨s, run, now, pc, _, link, sp, gor, segment, lo, hi, actual⟩ := entry.store space
  have prev := wirePrior space
  have img := wireLoaded space now.held.data.pool.putUint32
  obtain ⟨a, u, back, fetch, step, pos, top, _, g, fs, l, h, mem⟩ :=
    wireTagBack (p := hashAccess space.outputs.grant) (r := s.regs)
      (f := s.flags) (fs := s.fsBase) (btcdAMD64BinaryFastBase + 1187)
      img.1 img.2.1 (cloneRead prev (by decide)) sp link (by decide)
  rw [← pc] at back
  have live : FastLive origin (hashAccess space.outputs.grant) method prior u.mem := mem.symm ▸ now
  have fast := wireLoaded space live.held.data.pool.binaryFast
  obtain ⟨d, v, ret, fetch', step', addr, top', bp, thread, seg, low, high, eq⟩ :=
    wireTagRestore (p := hashAccess space.outputs.grant) (sp := fastSP) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) (btcdAMD64BinaryWriteBase + 177)
      fast.1 fast.2.1 (cloneRead prev (by decide)) top live.link (by decide)
  rw [← pos] at ret
  exact ⟨s, u, v, run, ⟨a, u, back, fetch, step, rfl⟩,
    ⟨d, v, ret, fetch', step', rfl⟩, eq.symm ▸ live.held, addr, top', bp.trans live.bp,
    thread.trans (g.trans gor), seg.trans (fs.trans segment), low.trans (l.trans lo),
    high.trans (h.trans hi), by rw [eq, mem]; exact actual⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
