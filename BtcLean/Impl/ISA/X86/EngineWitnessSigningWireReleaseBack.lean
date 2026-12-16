import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireReleaseReply

/-!
  # Returning from the x86-64 deferred routine

  Checked claims:
  * The incoming send link selects +55 and the release returns to +348.
  * Both saved nil words and the original hash receiver survive that return.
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

/-- The release has restored the outer serializer's frame. -/
structure Released (origin : Memory) (method : UInt8) (prior : List UInt8) (u : State) : Prop where
  /-- The complete body, channel and allocator remain available. -/
  data : ReleaseData origin u.mem prior
  /-- The saved result and caller slots are unchanged. -/
  slots : ReleaseSlots method u.mem
  /-- The checked release RET reached the original +348 continuation. -/
  pc : u.pc = btcdAMD64TxEncodeBase + 348
  /-- The original serializer frame and thread are restored. -/
  caller : u.regs 4 = serializerSP ∧ u.regs 5 = serializerSP + 152 ∧
    u.regs 14 = 0x6000 ∧ u.regs 46 = 0 ∧ u.regs 47 = 0

/-- Every admitted send takes the measured link back to the
release epilogue, whose RET reaches the saved encoder frame. -/
theorem ReleaseRequest.back (req : ReleaseRequest origin method prior k)
    (prev : permissions.Within p)
    (sent : Sent p scratch k t) :
    ∃ u, Returns p t (· = u) ∧ Released origin method prior u ∧ u.fsBase = k.fsBase := by
  have frame := sent.frame
  have data := req.data.stack frame (by decide) (by decide)
  have slots := req.slots.keep frame (by decide)
  have img := SigningSerial.release data.ready.linked
  obtain ⟨sp, _, gor, low, high⟩ := req.caller
  have pc : t.pc = btcdAMD64TxEncodeDeferBase + 55 := by
    rw [sent.result]
    exact req.link
  have top : t.regs 4 = releaseSP := by
    rw [sent.result]
    change k.regs 4 + 8 = _
    rw [sp]
    decide
  have link := (frame _ _ (separate (by decide) (by decide) (by decide))).trans req.saved.2
  have saved := (frame _ _ (separate (by decide) (by decide) (by decide))).trans req.saved.1
  obtain ⟨before, u, path, fetch, step, pos, ret, bp, thread, fs, lo, hi, mem⟩ :=
    wireDeferBack (p := p) (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (btcdAMD64TxEncodeBase + 348) img.1
      (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (cloneRead prev (by decide)) top link (by decide)
  rw [← pc] at path
  rw [sent.result] at thread lo hi fs
  exact ⟨u, ⟨before, u, path, fetch, step, rfl⟩, ⟨mem.symm ▸ data, mem.symm ▸ slots, pos,
    ret, bp.trans saved, thread.trans gor, lo.trans low, hi.trans high⟩, fs⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
