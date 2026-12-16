import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagPrologue

/-!
  # The x86-64 signing suffix in the measured buffer

  Checked claims:
  * The sole uint32 store preserves all three callers and supplies the four-byte readback.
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

/-- The allocated four-byte destination receives exactly the measured method.
The write conserves the three enclosing callers and the earlier SHA stream. -/
theorem TagMethod.store (space : TxCopy.Buffers permissions body)
    (entry : TagMethod origin (hashAccess space.outputs.grant) method prior k) :
    let access := hashAccess space.outputs.grant
    ∃ s, CheckedTrace access k s ∧ FastLive origin access method prior s.mem ∧
      s.pc = btcdAMD64PutUint32Base + 22 ∧
      readLE s.mem (putSP + 0) 8 = fastSP + 192 ∧
      readLE s.mem (putSP + 8) 8 = btcdAMD64BinaryFastBase + 1187 ∧
      s.regs 4 = putSP ∧ s.regs 14 = 0x6000 ∧ s.fsBase = k.fsBase ∧
      s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
      (readLE s.mem tagPtr 4).truncate 32 = method.toUInt32.toBitVec := by
  obtain ⟨t, start, now, pc, saved, link, sp, gor, segment, lo, hi, dst, actual⟩ :=
    entry.start space
  have img := wireLoaded space now.held.data.pool.putUint32
  obtain ⟨_, s, store, pos, regs, fs, mem⟩ :=
    wireTagBytes (p := hashAccess space.outputs.grant) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) img.1 img.2.1
      (by rw [dst]; exact now.held.fresh.2.1)
  rw [← pc] at store
  rw [dst] at mem
  have effect : Framed t.mem s.mem tagPtr 4 := by rw [mem]; exact fun _ _ h => h.read_store _ _
  obtain ⟨upper, slots⟩ := methodBytes_slots effect now.held.upper now.held.slots
  have keep {a : Word} (lo : a.toNat + 8 ≤ tagPtr.toNat) :
      readLE s.mem a 8 = readLE t.mem a 8 :=
    effect _ _ (separate (by decide) (lo.trans tagPtr.isLt.le) (.inr lo))
  refine ⟨s, start.trans store, ⟨⟨now.held.data.methodBytes effect, upper, now.held.fresh, slots,
    (keep (by decide)).trans now.held.count, (keep (by decide)).trans now.held.ptr⟩,
    (keep (by decide)).trans now.bp, (keep (by decide)).trans now.link⟩,
    pos, (keep (by decide)).trans saved, (keep (by decide)).trans link,
    regs ▸ sp, regs ▸ gor, fs.trans segment, regs ▸ lo, regs ▸ hi, ?_⟩
  rw [mem, Btcd.RiscV.readLE_store32]
  exact actual

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
