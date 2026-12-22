import BtcLean.Impl.ISA.RV64.EngineWitnessProofFresh

/-!
  # RV64 publishes the returned Boolean byte

  Checked claims:
  * The actual array receives one with its original link and engine preserved.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The earlier engine and both scripts lie before the fresh object and
outside the allocator's private stack. -/
theorem TrueGrant.retained (grant : TrueGrant scratch u v) : SigRetained u.mem v.mem := by
  intro x n held gap
  apply grant.caller.2.2.2.read
  exact ⟨held.1, fun i hi => ⟨(held.2 i hi).trans_le
    (by decide : (window 2).toNat ≤ acceptedPtr.toNat), le_trans (by decide) (gap i hi)⟩⟩

/-- The handler has stored one and recovered its original receiver. -/
structure TrueReady (a v t : State) (bits : Word := 0) : Prop where
  /-- The actual byte store and argument loads are checked. -/
  trace : CheckedTrace permissions v t
  /-- The next instruction checks room in the main stack. -/
  pc : t.pc = btcdRV64OpcodeCheckSigBase + 2196
  /-- Both stack and thread are unchanged. -/
  caller : t.regs 2 = checkSigSP ∧ t.regs 27 = 0x6000
  /-- The result pointer is the fresh array. -/
  ptr : t.regs 10 = acceptedPtr
  /-- Length and capacity are one. -/
  len : t.regs 5 = 1
  /-- The receiver was reloaded from the original spill. -/
  vm : t.regs 16 = window 0
  /-- Just the byte was written. -/
  mem : t.mem = storeLE 1 v.mem acceptedPtr 1
  /-- The resulting byte reads back as one. -/
  one : t.mem acceptedPtr = 1
  /-- The original handler link remains present. -/
  link : readLE t.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- The outer Engine and saved arguments remain live. -/
  outer : SigOrigin a t bits

/-- The guarded allocator response permits the real write and reload
under the original CHECKSIG code and receiver. -/
theorem TrueGrant.readyWith {bits : Word}
    (grant : TrueGrant scratch u v)
    (request : TrueRequest signature y u) (entered : ProofHandler a y signature true bits)
    (code : CheckSigCode a.mem) : ∃ t, TrueReady a v t bits := by
  have prior : SigRetained y.mem v.mem := request.mem ▸ grant.retained
  have text := code.handler.after (entered.outer.kept.trans prior.kept)
  have top := grant.caller.2.1.trans request.call.2.2.1
  have target := grant.caller.1.trans request.call.2.1
  have vm : readLE v.mem (checkSigSP + 1096) 8 = window 0 :=
    (grant.caller.2.2.2.read (bufferCaller (by decide) (by decide) (by decide))).trans
      (by rw [request.mem]; exact entered.saved.1)
  obtain ⟨t, path, pc, sp, thread, ptr, len, recv, mem⟩ :=
    proofByte (r := v.regs) text.1 text.2.1
      (by rw [grant.ptr]; exact separate (by decide) (by decide +kernel) (by decide))
      (by rw [grant.ptr]; exact ⟨by decide, grant.fresh.2.1⟩)
      (by rw [top]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [top, grant.ptr]; exact separate (by decide) (by decide) (by decide))
  rw [← target] at path
  rw [top, vm] at recv
  rw [grant.ptr] at mem
  refine ⟨t, path, pc, ⟨sp.trans top,
    thread.trans (grant.caller.2.2.1.trans request.call.2.2.2.1)⟩, ptr.trans grant.ptr,
    len, recv, mem, ?_, ?_, entered.outer.afterProofWith (prior.trans ?_)⟩
  · rw [mem]
    rfl
  · have link : readLE v.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 :=
      (grant.caller.2.2.2.read (bufferCaller (by decide) (by decide) (by decide))).trans
        (by rw [request.mem]; exact entered.link)
    rw [mem, DisjointRead.read_store, link]
    exact separate (by decide) (by decide) (by decide)
  intro x n held gap
  rw [mem, DisjointRead.read_store]
  exact grant.fresh.apart ⟨held.1, fun i hi => ⟨(held.2 i hi).trans_le
    (by decide : (window 2).toNat ≤ acceptedPtr.toNat), le_trans (by decide) (gap i hi)⟩⟩

/-- With clear flags the checked store preserves the original receiver. -/
theorem TrueGrant.ready (grant : TrueGrant scratch u v)
    (request : TrueRequest signature y u) (entered : ProofHandler a y signature true)
    (code : CheckSigCode a.mem) : ∃ t, TrueReady a v t :=
  grant.readyWith request entered code

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
